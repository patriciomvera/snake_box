import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s32859 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 6715398548333900709904) (lf 1098987171064889370) (lf 2113540)) (node (lf 3288719377) (lf 8043618184630142189620) (lf 3288719377) (lf 3288719377)) (node (lf 185823505580115) (lf 945849385739436065) (lf 185823505580115) (lf 185823505580115)) (node (lf 16712114361) (lf 8781541968785162420236) (lf 16712114361) (lf 16712114361))) (node (node (lf 13892837519) (lf 7896107267041817853976) (lf 8781415882289246978086) (lf 13892837519)) (node (lf 1531963) (lf 1157502079175065608) (lf 1531963) (lf 1531963)) (node (lf 67626206978131) (lf 1157562559160598638) (lf 67626206978131) (lf 67626206978131)) (node (lf 3318163) (lf 9224119712466432475150) (lf 3318163) (lf 3318163))) (node (node (lf 15944730714125) (lf 8855392004271011168284) (lf 945866977925742642) (lf 15944730714125)) (node (lf 1056825) (lf 1157536164438687758) (lf 1056825) (lf 1056825)) (node (lf 17114587355) (lf 891802895300214792) (lf 17114587355) (lf 17114587355)) (node (lf 3309875) (lf 93461844148244) (lf 3309875) (lf 3309875))) (node (node (lf 101716168319113) (lf 8855256902879259574312) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436448781) (lf 84671052791834) (lf 5436448781) (lf 5436448781)) (node (lf 16175161517) (lf 693631310173995020) (lf 16175161517) (lf 16175161517)) (node (lf 3408241) (lf 7748398205363540017174) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1630375) (lf 7600959357463881646096) (lf 91270471368742) (lf 1630375)) (node (lf 32439284441139) (lf 8855392018564662329398) (lf 32439284441139) (lf 32439284441139)) (node (lf 5973385237) (lf 108860308766770) (lf 5973385237) (lf 5973385237)) (node (lf 138005018534075) (lf 1125976880844816396) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 7674638256168252833928) (lf 7822131141761518780444) (lf 9224263840848648126502) (lf 7674638256168252833928)) (node (lf 138001528610987) (lf 945844441561317384) (lf 138001528610987) (lf 138001528610987)) (node (lf 121510733373595) (lf 7305541231908302716936) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293455) (lf 8781541969884674048014) (lf 3293455) (lf 3293455))) (node (node (lf 52228882882575) (lf 8855193846986918133790) (lf 8781560015069509140550) (lf 52228882882575)) (node (lf 2105521) (lf 10804936724) (lf 2105521) (lf 2105521)) (node (lf 1827033) (lf 765686706799460360) (lf 1827033) (lf 1827033)) (node (lf 3162439) (lf 1071965570347876372) (lf 3162439) (lf 3162439))) (node (node (lf 1417261) (lf 9371900844932887904296) (lf 1417261) (lf 1417261)) (node (lf 52232104534087) (lf 141298385584166) (lf 52232104534087) (lf 52232104534087)) (node (lf 1648386740367253582) (lf 8781325796003048243212) (lf 1648386740367253582) (lf 1648386740367253582)) (node (lf 3187075) (lf 1098989369819742230) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13490069641) (lf 9298239956233342550032) (lf 108862657577010) (lf 13490069641)) (node (lf 31339772796967) (lf 8043708259921224646714) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426780905495) (lf 909835987185123398) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445872513900345000124) (lf 7453160223793056235534) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1252047977422454807) (lf 9297933718055750565916) (lf 891806189405749290) (lf 1252047977422454807)) (node (lf 8389107757) (lf 765688905285771276) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956382669815962) (lf 1098956383530893320) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195163) (lf 1125977980356444174) (lf 3195163) (lf 3195163))) (node (node (lf 270353) (lf 7527109338470707314718) (lf 1071967769908330570) (lf 270353)) (node (lf 179226167328839) (lf 747686058896179222) (lf 179226167328839) (lf 179226167328839)) (node (lf 1990891) (lf 7748524298456525225992) (lf 1990891) (lf 1990891)) (node (lf 3457359) (lf 16375529492) (lf 3457359) (lf 3457359))) (node (node (lf 12684992677) (lf 9150404811357684154414) (lf 12684992677) (lf 12684992677)) (node (lf 122609439694991) (lf 16375906433) (lf 122609439694991) (lf 122609439694991)) (node (lf 13577380161132323012656) (lf 909817294078165004) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3441023) (lf 909817295017689114) (lf 3441023) (lf 3441023)))) (node (node (node (lf 112161729937549) (lf 9297915701458217795608) (lf 111061681225802) (lf 112161729937549)) (node (lf 104465886920854) (lf 8855401038958056620110) (lf 104465886920854) (lf 104465886920854)) (node (lf 5973385289) (lf 134153975898186) (lf 5973385289) (lf 5973385289)) (node (lf 1056895) (lf 90169483345934) (lf 1056895) (lf 1056895))) (node (node (lf 32437673631771) (lf 9371765730346996776988) (lf 909820591136653354) (lf 32437673631771)) (node (lf 8523341879) (lf 141296773791758) (lf 8523341879) (lf 8523341879)) (node (lf 14832803997) (lf 7305586267904576503816) (lf 14832803997) (lf 14832803997)) (node (lf 3326247) (lf 108862657576980) (lf 3326247) (lf 3326247))) (node (node (lf 11745435815) (lf 8043744273325080887326) (lf 11745435815) (lf 11745435815)) (node (lf 972891882211819656) (lf 134151224344598) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 136355549855944) (lf 134149546360840) (lf 136355549855944) (lf 136355549855944)) (node (lf 3391835) (lf 1071946881334886422) (lf 3391835) (lf 3391835))) (node (node (lf 105015105904807) (lf 9298086850338686091310) (lf 105015105904807) (lf 105015105904807)) (node (lf 7583965261) (lf 1157555957258895398) (lf 7583965261) (lf 7583965261)) (node (lf 1135043461982863540) (lf 7305676342096147333132) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 8043483056850111528976) (lf 7305676349792728727578) (lf 8043483056850111528976) (lf 8043483056850111528976))))) (node (node (node (node (lf 1409392645) (lf 8855220860888101011472) (lf 8781559990880253329434) (lf 1409392645)) (node (lf 7583703085) (lf 8043618185729653817398) (lf 7583703085) (lf 7583703085)) (node (lf 133605361361107) (lf 1157555957527330858) (lf 133605361361107) (lf 133605361361107)) (node (lf 69827377979451) (lf 7748542315054057996300) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1187857) (lf 9298086838244058185752) (lf 891803990382493734) (lf 1187857)) (node (lf 34638576115755) (lf 141296371138568) (lf 34638576115755) (lf 34638576115755)) (node (lf 67626341195859) (lf 17248977014) (lf 67626341195859) (lf 67626341195859)) (node (lf 3449251) (lf 7748398200965493506062) (lf 3449251) (lf 3449251))) (node (node (lf 51129237020685) (lf 9150566931048665137180) (lf 1126010965704917042) (lf 51129237020685)) (node (lf 1564861) (lf 1157555955648282638) (lf 1564861) (lf 1564861)) (node (lf 14967038111) (lf 134151425556488) (lf 14967038111) (lf 14967038111)) (node (lf 3506491) (lf 1071950177184858132) (lf 3506491) (lf 3506491))) (node (node (lf 1400875) (lf 7600959370658021179432) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 909815645750247450) (lf 114912724082829) (lf 114912724082829)) (node (lf 16174915757) (lf 76969169551372) (lf 16174915757) (lf 16174915757)) (node (lf 3506545) (lf 9224137731262988501014) (lf 3506545) (lf 3506545)))) (node (node (node (lf 22541129293829) (lf 9298059812248247402512) (lf 1071947981786038310) (lf 22541129293829)) (node (lf 168229171806259) (lf 9150548930943806783542) (lf 168229171806259) (lf 168229171806259)) (node (lf 134705007206611) (lf 115459526115378) (lf 134705007206611) (lf 134705007206611)) (node (lf 9372081034554964132026) (lf 78068681179150) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 46732801155093) (lf 9150296715071022415900) (lf 909818392113397798) (lf 46732801155093)) (node (lf 1126004373065261226) (lf 88519813808136) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 138003676356811) (lf 1098955284019249160) (lf 138003676356811) (lf 138003676356811)) (node (lf 3457297) (lf 7748542316153569624078) (lf 3457297) (lf 3457297))) (node (node (lf 87421577519247) (lf 8043555122140730982430) (lf 8781596043866528170054) (lf 87421577519247)) (node (lf 5167980549) (lf 115454224113684) (lf 5167980549) (lf 5167980549)) (node (lf 1810649) (lf 8781415865796572561416) (lf 1810649) (lf 1810649)) (node (lf 3293511) (lf 945866977925742612) (lf 3293511) (lf 3293511))) (node (node (lf 1351112876781576204) (lf 9298239969427482083368) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 61028197556239) (lf 11006910514) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203907735783) (lf 6272586616372495335436) (lf 140203907735783) (lf 140203907735783)) (node (lf 3309947) (lf 1098993767866318870) (lf 3309947) (lf 3309947)))) (node (node (node (lf 1155085) (lf 6862891440528599253016) (lf 16375906354) (lf 1155085)) (node (lf 65424633258023) (lf 9150566947541339553850) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441748119) (lf 1071965573770756166) (lf 119311441748119) (lf 119311441748119)) (node (lf 69827243728959) (lf 9224047654872394416142) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 14429659287) (lf 7822203199355556839452) (lf 134151827505194) (lf 14429659287)) (node (lf 12685107357) (lf 909815644810723340) (lf 12685107357) (lf 12685107357)) (node (lf 6241869853) (lf 90169080446984) (lf 6241869853) (lf 6241869853)) (node (lf 3326235) (lf 1071939182068416532) (lf 3326235) (lf 3326235))) (node (node (lf 1319057) (lf 9150422816960100646942) (lf 1126010965705277514) (lf 1319057)) (node (lf 14430101703) (lf 1157518572789252118) (lf 14430101703) (lf 14430101703)) (node (lf 1892519) (lf 9224263824355973709832) (lf 1892519) (lf 1892519)) (node (lf 3277139) (lf 6125012669280108625942) (lf 3277139) (lf 3277139))) (node (node (lf 1433647) (lf 8043618181331607306286) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297862) (lf 137449960644730) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846332147) (lf 90169349685260) (lf 16846332147) (lf 16846332147)) (node (lf 5829855753602429288464) (lf 90170289209370) (lf 5829855753602429288464) (lf 5829855753602429288464)))) (node (node (node (lf 1171471) (lf 9297942723055982067736) (lf 115459727736914) (lf 1171471)) (node (lf 3825639465) (lf 9372026966613175435342) (lf 3825639465) (lf 3825639465)) (node (lf 5973286937) (lf 1126010966175072330) (lf 5973286937) (lf 5973286937)) (node (lf 2105599) (lf 1071946880798015502) (lf 2105599) (lf 2105599))) (node (node (lf 1270046982769180699) (lf 8855274910680699322396) (lf 945849388155682858) (lf 1270046982769180699)) (node (lf 12819325111) (lf 1157509776159227918) (lf 12819325111) (lf 12819325111)) (node (lf 6376087639) (lf 9224047651573859532808) (lf 6376087639) (lf 6376087639)) (node (lf 3522857) (lf 16375906324) (lf 3522857) (lf 3522857))) (node (node (lf 31338833174537) (lf 9371927861033094037534) (lf 31338833174537) (lf 31338833174537)) (node (lf 181424653697099) (lf 141297311465494) (lf 181424653697099) (lf 181424653697099)) (node (lf 136355549610152) (lf 738668413609689100) (lf 136355549610152) (lf 136355549610152)) (node (lf 3408225) (lf 6272640665065582018582) (lf 3408225) (lf 3408225))) (node (node (lf 131403384971407) (lf 9371900848231422787630) (lf 131403384971407) (lf 131403384971407)) (node (lf 7583965201) (lf 141298385207334) (lf 7583965201) (lf 7583965201)) (node (lf 69827109511255) (lf 1098971776962347020) (lf 69827109511255) (lf 69827109511255)) (node (lf 6198817656675055681552) (lf 1098971777901871130) (lf 6198817656675055681552) (lf 6198817656675055681552))))) (node (node (node (node (lf 1237129) (lf 7379517363785671557136) (lf 1098993768134754330) (lf 1237129)) (node (lf 11879702701) (lf 7896107283534492270646) (lf 11879702701) (lf 11879702701)) (node (lf 133055269994707) (lf 93466407551009) (lf 133055269994707) (lf 133055269994707)) (node (lf 1702428837122097210) (lf 8781596011980690964492) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 44531361882121) (lf 9372026936926361485336) (lf 134151559069734) (lf 44531361882121)) (node (lf 67623924949035) (lf 90170759118856) (lf 67623924949035) (lf 67623924949035)) (node (lf 67626072694811) (lf 5239505895649074839560) (lf 67626072694811) (lf 67626072694811)) (node (lf 3178761) (lf 891790796242960398) (lf 3178761) (lf 3178761))) (node (node (lf 990895282853224602) (lf 9372026939125384740892) (lf 1126015363751493682) (lf 990895282853224602)) (node (lf 2105535) (lf 1125988427059118094) (lf 2105535) (lf 2105535)) (node (lf 778333) (lf 747672308289945608) (lf 778333) (lf 778333)) (node (lf 3440961) (lf 108856349179924) (lf 3440961) (lf 3440961))) (node (node (lf 163831125229611) (lf 7822347321140702724136) (lf 163831125229611) (lf 163831125229611)) (node (lf 14027432077) (lf 1157555956453589018) (lf 14027432077) (lf 14027432077)) (node (lf 131957100478636) (lf 1071933684510261260) (lf 131957100478636) (lf 131957100478636)) (node (lf 3277175) (lf 1071939182068645910) (lf 3277175) (lf 3277175)))) (node (node (node (lf 40133852274697) (lf 9371873810140984098832) (lf 93469494624298) (lf 40133852274697)) (node (lf 11363464596172608782356) (lf 9150666024534118629430) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1761367) (lf 16374972449) (lf 1761367) (lf 1761367)) (node (lf 1711438235534573660) (lf 134149948211214) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 10182981059645284720644) (lf 6862945485923151052828) (lf 945847189132427302) (lf 10182981059645284720644)) (node (lf 1126004372998013082) (lf 88520081440780) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 120410684874907) (lf 738668413341253640) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277077) (lf 9224281842053018107918) (lf 3277077) (lf 3277077))) (node (node (lf 7010483411371519295630) (lf 8855220868584682405918) (lf 1099009164250562630) (lf 7010483411371519295630)) (node (lf 5704884229) (lf 17248976916) (lf 5704884229) (lf 5704884229)) (node (lf 1777873) (lf 891787497708077064) (lf 1777873) (lf 1777873)) (node (lf 3162443) (lf 1126010965704917012) (lf 3162443) (lf 3162443))) (node (node (lf 95119232770189) (lf 9371765739143089799212) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929432590) (lf 141300533067846) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9372026984762366017742) (lf 8781343810401557757964) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3416479) (lf 9224443976037650251798) (lf 3416479) (lf 3416479)))) (node (node (node (lf 42334217805837) (lf 8855139800492854706200) (lf 945864784405479494) (lf 42334217805837)) (node (lf 93696104730989123407757334) (lf 8855392028460266979400) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 999917878962176198) (lf 108862456643654) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 115457138711701987074490430) (lf 693632411296284686) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 13745439023113) (lf 8043591149838238384156) (lf 7748524317148222898218) (lf 13745439023113)) (node (lf 16980091061) (lf 1157540562351046668) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 909801896485748744) (lf 8389369933) (lf 8389369933)) (node (lf 3473695) (lf 747682203089190932) (lf 3473695) (lf 3473695))) (node (node (lf 12080971941) (lf 7896107270340352737310) (lf 134154512416850) (lf 12080971941)) (node (lf 4899528713) (lf 1157533965952270358) (lf 4899528713) (lf 4899528713)) (node (lf 16712081639) (lf 9224281838754483224584) (lf 16712081639) (lf 16712081639)) (node (lf 3391829) (lf 693636813906198550) (lf 3391829) (lf 3391829))) (node (node (lf 25841409253391) (lf 9371783754641110941742) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092566125265038) (lf 91270270042150) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104933028083) (lf 7305658327697637818380) (lf 139104933028083) (lf 139104933028083)) (node (lf 7600743184681767469072) (lf 7305658335394219212826) (lf 7600743184681767469072) (lf 7600743184681767469072)))) (node (node (node (lf 43433863667727) (lf 8043600154838469885976) (lf 1126030759733182574) (lf 43433863667727)) (node (lf 8120639529) (lf 8855419057754612645974) (lf 8120639529) (lf 8120639529)) (node (lf 16711885015) (lf 134154512506962) (lf 16711885015) (lf 16711885015)) (node (lf 3162371) (lf 6272640660667535507470) (lf 3162371) (lf 3162371))) (node (node (lf 120409073885339) (lf 8855337961075482624028) (lf 134151828062250) (lf 120409073885339)) (node (lf 12819292319) (lf 765690004797399054) (lf 12819292319) (lf 12819292319)) (node (lf 6376054863) (lf 693629112761401352) (lf 6376054863) (lf 6376054863)) (node (lf 3309867) (lf 91262820859924) (lf 3309867) (lf 3309867))) (node (node (lf 97318121824421) (lf 6715398561528040243240) (lf 97318121824421) (lf 97318121824421)) (node (lf 1053962173398221003) (lf 141298251284506) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1925291) (lf 7305550241306580729868) (lf 1925291) (lf 1925291)) (node (lf 3514795) (lf 7748380190965030502422) (lf 3514795) (lf 3514795))) (node (node (lf 8781505959783715651750) (lf 8855419035764380090414) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027432137) (lf 93469293297706) (lf 14027432137) (lf 14027432137)) (node (lf 1684415537923154006) (lf 909804095509250060) (lf 1684415537923154006) (lf 1684415537923154006)) (node (lf 7526983229984559317008) (lf 945840589646479386) (lf 7526983229984559317008) (lf 7526983229984559317008))))) (node (node (node (node (lf 1368207) (lf 7822257235954015617040) (lf 9224443978236673507354) (lf 1368207)) (node (lf 11879686313) (lf 8043708257722201391158) (lf 11879686313) (lf 11879686313)) (node (lf 5973385299) (lf 1125993376136511530) (lf 5973385299) (lf 5973385299)) (node (lf 139105067032763) (lf 1099009160358248460) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 82209907429036952849055752) (lf 6641539521041959993372) (lf 7748524314949199642662) (lf 82209907429036952849055752)) (node (lf 103916399583387) (lf 88519813251080) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733439179) (lf 738667313829609480) (lf 121510733439179) (lf 121510733439179)) (node (lf 3244301) (lf 134149948456974) (lf 3244301) (lf 3244301))) (node (node (lf 17044242358287) (lf 7600815249972386922526) (lf 16375529522) (lf 17044242358287)) (node (lf 1515697) (lf 11007172628) (lf 1515697) (lf 1515697)) (node (lf 729169) (lf 8781397851398063046664) (lf 729169) (lf 729169)) (node (lf 3547567) (lf 16374972436) (lf 3547567) (lf 3547567))) (node (node (lf 1053944579064430763) (lf 9371873823335123632168) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 44535523139655) (lf 141297579900954) (lf 44535523139655) (lf 44535523139655)) (node (lf 69826572574799) (lf 6272568601973985820684) (lf 69826572574799) (lf 69826572574799)) (node (lf 3424633) (lf 8781541974282720559126) (lf 3424633) (lf 3424633)))) (node (node (node (lf 9740205143287027277828) (lf 9298122862643030704144) (lf 1071950180809293866) (lf 9740205143287027277828)) (node (lf 103366442524836) (lf 9372062982216054931510) (lf 103366442524836) (lf 103366442524836)) (node (lf 65426781003847) (lf 10805493810) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599029) (lf 738672811790483470) (lf 16980599029) (lf 16980599029))) (node (node (lf 47830836387863) (lf 9297915703657241051164) (lf 9224443984833743274022) (lf 47830836387863)) (node (lf 8389107771) (lf 725164211797442572) (lf 8389107771) (lf 8389107771)) (node (lf 8191345281055680184474) (lf 7305550239107557474312) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3326231) (lf 1099009160492466190) (lf 3326231) (lf 3326231))) (node (node (lf 1318945) (lf 7379517371482252951582) (lf 1126034060549767238) (lf 1318945)) (node (lf 1630279) (lf 137447611514900) (lf 1630279) (lf 1630279)) (node (lf 1712289) (lf 134149545803784) (lf 1712289) (lf 1712289)) (node (lf 3293515) (lf 1126015363751493652) (lf 3293515) (lf 3293515))) (node (node (lf 97318390243469) (lf 7379517380278345973806) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609439695047) (lf 130852890878062) (lf 122609439695047) (lf 122609439695047)) (node (lf 9372026984762097385646) (lf 747687707492532236) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3539325) (lf 747687708432056346) (lf 3539325) (lf 3539325)))) (node (node (node (lf 112711552868493) (lf 7600770210677578252312) (lf 1126008769500627014) (lf 112711552868493)) (node (lf 104465954168998) (lf 9372026963314640552008) (lf 104465954168998) (lf 104465954168998)) (node (lf 999917878962077846) (lf 1126008767151816774) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 1153061709118423230) (lf 693632415859687438) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 972878685320454294) (lf 7822239228152575868956) (lf 9224263843047671382058) (lf 972878685320454294)) (node (lf 4228341791) (lf 88520082243596) (lf 4228341791) (lf 4228341791)) (node (lf 16980353243) (lf 1125974681820758024) (lf 16980353243) (lf 16980353243)) (node (lf 3211559) (lf 1125984577425457172) (lf 3211559) (lf 3211559))) (node (node (lf 1324087980348211239) (lf 8043699237328807100446) (lf 1126030756914577518) (lf 1324087980348211239)) (node (lf 14564270279) (lf 1157540563022135318) (lf 14564270279) (lf 14564270279)) (node (lf 15503794345) (lf 9224317867551502254088) (lf 15503794345) (lf 15503794345)) (node (lf 3539285) (lf 90170020216854) (lf 3539285) (lf 3539285))) (node (node (lf 91277957943850287122169870) (lf 7822347324439237607470) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436465225) (lf 909818394999078950) (lf 5436465225) (lf 5436465225)) (node (lf 139104933028021) (lf 1098969577939058700) (lf 139104933028021) (lf 139104933028021)) (node (lf 6420169578360718196752) (lf 1098969578878582810) (lf 6420169578360718196752) (lf 6420169578360718196752)))) (node (node (node (lf 1216014783430770703) (lf 7822257240352062128152) (lf 765703199473877030) (lf 1216014783430770703)) (node (lf 12416622761) (lf 9372063014101892137072) (lf 12416622761) (lf 12416622761)) (node (lf 16711885001) (lf 1157562557281550418) (lf 16711885001) (lf 16711885001)) (node (lf 3252619) (lf 7748380186566983991310) (lf 3252619) (lf 3252619))) (node (node (lf 981886983952629915) (lf 7822347314543632957468) (lf 1071965570347876402) (lf 981886983952629915)) (node (lf 17114325151) (lf 141296774037518) (lf 17114325151) (lf 17114325151)) (node (lf 6375989279) (lf 9224065665972369047560) (lf 6375989279) (lf 6375989279)) (node (lf 3359023) (lf 1071947978161569812) (lf 3359023) (lf 3359023))) (node (node (lf 12416524455) (lf 9371729708147047514152) (lf 12416524455) (lf 12416524455)) (node (lf 128657491869899) (lf 765700457674129434) (lf 128657491869899) (lf 128657491869899)) (node (lf 16846250187) (lf 1098956383799328780) (lf 16846250187) (lf 16846250187)) (node (lf 3285391) (lf 9224119716864478986262) (lf 3285391) (lf 3285391))) (node (node (lf 8781505959233624260750) (lf 9298276001523035996206) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16174948497) (lf 1157533967294447658) (lf 16174948497) (lf 16174948497)) (node (lf 2039929) (lf 76973733199884) (lf 2039929) (lf 2039929)) (node (lf 8855193839290336739344) (lf 1125984577425653786) (lf 8855193839290336739344) (lf 8855193839290336739344)))))) (node (node (node (node (node (lf 872488965) (lf 7379481334988652527632) (lf 891797396534116378) (lf 872488965)) (node (lf 7583703087) (lf 7527109351664846848054) (lf 7583703087) (lf 7583703087)) (node (lf 185823505596499) (lf 945849391041364010) (lf 185823505596499) (lf 185823505596499)) (node (lf 1153058410180837560) (lf 1098987170125365260) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 13892968591) (lf 8855337958876459368472) (lf 1098971778707177510) (lf 13892968591)) (node (lf 33539064487979) (lf 725157614459142152) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398278171) (lf 16375529505) (lf 51133398278171) (lf 51133398278171)) (node (lf 3326211) (lf 765690005334343694) (lf 3326211) (lf 3326211))) (node (node (lf 51129237069845) (lf 9371900838335818137628) (lf 1071967769371164722) (lf 51129237069845)) (node (lf 401441) (lf 945844441963970574) (lf 401441) (lf 401441)) (node (lf 14967070879) (lf 909817293809729544) (lf 14967070879) (lf 14967070879)) (node (lf 3326259) (lf 891806189405683732) (lf 3326259) (lf 3326259))) (node (node (lf 12416524453) (lf 9297978760649094119464) (lf 12416524453) (lf 12416524453)) (node (lf 6241755149) (lf 141297579343898) (lf 6241755149) (lf 6241755149)) (node (lf 15772262573) (lf 90169348882444) (lf 15772262573) (lf 15772262573)) (node (lf 3441009) (lf 8781415873493153955862) (lf 3441009) (lf 3441009)))) (node (node (node (lf 891803995751956616) (lf 7822320286348798918672) (lf 891803996690890790) (lf 891803995751956616)) (node (lf 1378133375436881971) (lf 9298113876334496874550) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 6241820693) (lf 141300532297778) (lf 6241820693) (lf 6241820693)) (node (lf 138004481663163) (lf 90169483100174) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 15944596496389) (lf 7895918118056491204636) (lf 7748542329347709157414) (lf 15944596496389)) (node (lf 138001528610971) (lf 1071945231127920648) (lf 138001528610971) (lf 138001528610971)) (node (lf 138003542139035) (lf 7453115184498247565320) (lf 138003542139035) (lf 138003542139035)) (node (lf 3326223) (lf 1098987170259582990) (lf 3326223) (lf 3326223))) (node (node (lf 86441664369572614550798358) (lf 9297915704756752678942) (lf 1098989373040967750) (lf 86441664369572614550798358)) (node (lf 2105505) (lf 8657453076) (lf 2105505) (lf 2105505)) (node (lf 1827025) (lf 7305676339897124077576) (lf 1827025) (lf 1827025)) (node (lf 3211591) (lf 134153706717204) (lf 3211591) (lf 3211591))) (node (node (lf 26941055131661) (lf 8855401018067335692328) (lf 26941055131661) (lf 26941055131661)) (node (lf 61028197556295) (lf 93469495533610) (lf 61028197556295) (lf 61028197556295)) (node (lf 1648386740367253550) (lf 675616917838544908) (lf 1648386740367253550) (lf 1648386740367253550)) (node (lf 3219847) (lf 909809596020375574) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13490266249) (lf 9372026932528314974224) (lf 111061680865330) (lf 13490266249)) (node (lf 65424767508519) (lf 9371873833230728282170) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215151126) (lf 1157536168196784198) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2089087) (lf 8781325797102559870990) (lf 2089087) (lf 2089087))) (node (node (lf 1252047979033067543) (lf 9371720694350722990108) (lf 909820588183666730) (lf 1252047979033067543)) (node (lf 8389107741) (lf 765700456734605324) (lf 8389107741) (lf 8389107741)) (node (lf 6241869909) (lf 639585921796259848) (lf 6241869909) (lf 6241869909)) (node (lf 3244315) (lf 90170019987476) (lf 3244315) (lf 3244315))) (node (node (lf 1319071) (lf 7822257243650597011486) (lf 9224444004624952574026) (lf 1319071)) (node (lf 13893181639) (lf 1157516373765963798) (lf 13893181639) (lf 13893181639)) (node (lf 16242262246) (lf 8781541966586139164680) (lf 16242262246) (lf 16242262246)) (node (lf 3162451) (lf 137455329034260) (lf 3162451) (lf 3162451))) (node (node (lf 11611185293) (lf 9297978763947629002798) (lf 11611185293) (lf 11611185293)) (node (lf 131405532717199) (lf 17248977060) (lf 131405532717199) (lf 131405532717199)) (node (lf 1657395039200477232) (lf 945846091097194508) (lf 1657395039200477232) (lf 1657395039200477232)) (node (lf 3473791) (lf 945846092036718618) (lf 3473791) (lf 3473791)))) (node (node (node (lf 918828892453732493) (lf 6715398552731947221016) (lf 1126010968523882570) (lf 918828892453732493)) (node (lf 3825655849) (lf 9150548944137946316878) (lf 3825655849) (lf 3825655849)) (node (lf 8120901717) (lf 134153975636042) (lf 8120901717) (lf 8120901717)) (node (lf 1056893) (lf 891802895702867982) (lf 1056893) (lf 1056893))) (node (node (lf 50029859676187) (lf 7527109337371195686940) (lf 9224281857446180896810) (lf 50029859676187)) (node (lf 4228243487) (lf 725162012908371982) (lf 4228243487) (lf 4228243487)) (node (lf 16980353229) (lf 7453160220494521352200) (lf 16980353229) (lf 16980353229)) (node (lf 3375401) (lf 111061680865300) (lf 3375401) (lf 3375401))) (node (node (lf 1035927981531660455) (lf 8855419026968287068190) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1663051) (lf 134150485975062) (lf 1663051) (lf 1663051)) (node (lf 136355549855912) (lf 1126034056389017608) (lf 136355549855912) (lf 136355549855912)) (node (lf 3539291) (lf 134151425671190) (lf 3539291) (lf 3539291))) (node (node (lf 96218744414351) (lf 9371873826633658515502) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436448785) (lf 134151559979046) (lf 5436448785) (lf 5436448785)) (node (lf 1117027414004367540) (lf 7453250294686092181516) (lf 1117027414004367540) (lf 1117027414004367540)) (node (lf 8855139796094808195088) (lf 7453250302382673575962) (lf 8855139796094808195088) (lf 8855139796094808195088))))) (node (node (node (node (lf 106501) (lf 9297942718657935556624) (lf 1098989370088177690) (lf 106501)) (node (lf 3288670225) (lf 8855274924974350483510) (lf 3288670225) (lf 3288670225)) (node (lf 133605361377491) (lf 134151827439649) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727731871803) (lf 8781559983183671934988) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 9346855575561) (lf 9371873814539030609944) (lf 909818389160411174) (lf 9346855575561)) (node (lf 67624193450035) (lf 725162012505718792) (lf 67624193450035) (lf 67624193450035)) (node (lf 67626341195803) (lf 137455329353850) (lf 67626341195803) (lf 67626341195803)) (node (lf 3482023) (lf 8781415869095107444750) (lf 3482023) (lf 3482023))) (node (node (lf 85837127663781805736280084) (lf 9298140883638609985564) (lf 1071972167417741362) (lf 85837127663781805736280084)) (node (lf 1564857) (lf 134151224279054) (lf 1564857) (lf 1564857)) (node (lf 17114587343) (lf 90169081249800) (lf 17114587343) (lf 17114587343)) (node (lf 3350935) (lf 134151827439636) (lf 3350935) (lf 3350935))) (node (node (lf 1342104577880981547) (lf 7896107275837910876200) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 14832738507) (lf 945844442769276954) (lf 14832738507) (lf 14832738507)) (node (lf 16980222125) (lf 891789696731086860) (lf 16980222125) (lf 16980222125)) (node (lf 3539313) (lf 891795194289471510) (lf 3539313) (lf 3539313)))) (node (node (node (lf 40133315338245) (lf 7600977371862391160848) (lf 134151560003622) (lf 40133315338245)) (node (lf 1482805) (lf 9298122883533751631926) (lf 1482805) (lf 1482805)) (node (lf 1098999269854716114) (lf 115457378631730) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9298289549712696230074) (lf 891790796242714638) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 46732801187861) (lf 9297870667660967264284) (lf 9224281855247157641254) (lf 46732801187861)) (node (lf 1126004373065261210) (lf 1125988426656464904) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 122610245001371) (lf 630578722541502472) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490065) (lf 8781559984283183562766) (lf 3490065) (lf 3490065))) (node (node (lf 105014032031895) (lf 6715398556030482104350) (lf 1098993771087544390) (lf 105014032031895)) (node (lf 696393) (lf 115459526115348) (lf 696393) (lf 696393)) (node (lf 1810641) (lf 1098971776693911560) (lf 1810641) (lf 1810641)) (node (lf 3342663) (lf 1071967769371164692) (lf 3342663) (lf 3342663))) (node (node (lf 97318390292645) (lf 9372026945722454507560) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232104501263) (lf 108862657576993) (lf 52232104501263) (lf 52232104501263)) (node (lf 132507192058031) (lf 693631311784656908) (lf 132507192058031) (lf 132507192058031)) (node (lf 3342715) (lf 9224317875248083648534) (lf 3342715) (lf 3342715)))) (node (node (node (lf 24740957921293) (lf 7526974227183351070744) (lf 11006820402) (lf 24740957921293)) (node (lf 65424633258007) (lf 9298140900131284402234) (lf 65424633258007) (lf 65424633258007)) (node (lf 122609976631495) (lf 1157555959406379078) (lf 122609976631495) (lf 122609976631495)) (node (lf 69826975227999) (lf 738675010813771790) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 14429708439) (lf 8855220867485170778140) (lf 93466407616554) (lf 14429708439)) (node (lf 16980091067) (lf 945832893064945676) (lf 16980091067) (lf 16980091067)) (node (lf 6241820749) (lf 747672307484491784) (lf 6241820749) (lf 6241820749)) (node (lf 3375389) (lf 134150485098516) (lf 3375389) (lf 3375389))) (node (node (lf 99517413531813) (lf 9297996769550045495326) (lf 1099009165055869010) (lf 99517413531813)) (node (lf 1035945575865450695) (lf 88520752775190) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16040911047) (lf 7748542312855034740744) (lf 16040911047) (lf 16040911047)) (node (lf 3293523) (lf 6272586621870053474326) (lf 3293523) (lf 3293523))) (node (node (lf 26941189349415) (lf 8855274920576303972398) (lf 26941189349415) (lf 26941189349415)) (node (lf 8191291231262545068174) (lf 141304022728826) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16443662547) (lf 1125990076192342028) (lf 16443662547) (lf 16443662547)) (node (lf 6420151563962208682000) (lf 1125990077131866138) (lf 6420151563962208682000) (lf 6420151563962208682000)))) (node (node (node (lf 25840603766799) (lf 7379517368183718068248) (lf 1126015366570393682) (lf 25840603766799)) (node (lf 3825639449) (lf 9372062995410194464846) (lf 3825639449) (lf 3825639449)) (node (lf 8120901657) (lf 1157562556744679498) (lf 8120901657) (lf 8120901657)) (node (lf 2105597) (lf 134151425605646) (lf 2105597) (lf 2105597))) (node (node (lf 1270064574955225115) (lf 9150422815860589019164) (lf 9224317886243199926314) (lf 1270064574955225115)) (node (lf 12819325103) (lf 90170759168014) (lf 12819325103) (lf 12819325103)) (node (lf 6376087631) (lf 738675010411118600) (lf 6376087631) (lf 6376087631)) (node (lf 3195179) (lf 11006820372) (lf 3195179) (lf 3195179))) (node (node (lf 1333096279248805926) (lf 9298239963929923944478) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 181425459003467) (lf 1125988427595989014) (lf 181425459003467) (lf 181425459003467)) (node (lf 1958123) (lf 6124958620587021942796) (lf 1958123) (lf 1958123)) (node (lf 3440993) (lf 747680004871340054) (lf 3440993) (lf 3440993))) (node (node (lf 131404458746023) (lf 9150548926545760272430) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027448525) (lf 1125991177113255974) (lf 14027448525) (lf 14027448525)) (node (lf 69827109511223) (lf 765688910386118668) (lf 69827109511223) (lf 69827109511223)) (node (lf 6346391609265000529936) (lf 765696606967513114) (lf 6346391609265000529936) (lf 6346391609265000529936))))) (node (node (node (node (lf 1368201) (lf 7896026197850478526480) (lf 9224317877447106904090) (lf 1368201)) (node (lf 11879702697) (lf 9371846809433940754486) (lf 11879702697) (lf 11879702697)) (node (lf 133055538430163) (lf 93469293854762) (lf 133055538430163) (lf 133055538430163)) (node (lf 1702429936633724986) (lf 1098993767195230220) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 82208726765350394861289480) (lf 9372080980121890029592) (lf 91267384360998) (lf 82208726765350394861289480)) (node (lf 67623924949019) (lf 747686057956655112) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626072629275) (lf 630578715964833800) (lf 67626072629275) (lf 67626072629275)) (node (lf 3211529) (lf 909805195020877838) (lf 3211529) (lf 3211529))) (node (node (lf 8117414157133615939724) (lf 9372080982320913285148) (lf 134156391399474) (lf 8117414157133615939724)) (node (lf 1548465) (lf 1157562552718147598) (lf 1548465) (lf 1548465)) (node (lf 778329) (lf 7305658325498614562824) (lf 778329) (lf 778329)) (node (lf 3473729) (lf 111055640870932) (lf 3473729) (lf 3473729))) (node (node (lf 102816082665643) (lf 7896134297435675148328) (lf 102816082665643) (lf 102816082665643)) (node (lf 14832738445) (lf 134151224377370) (lf 14832738445) (lf 14832738445)) (node (lf 138554170245292) (lf 76973732954124) (lf 138554170245292) (lf 138554170245292)) (node (lf 3309943) (lf 134150485327894) (lf 3309943) (lf 3309943)))) (node (node (node (lf 40134926016521) (lf 8043735258429244735504) (lf 891806195714146346) (lf 40134926016521)) (node (lf 1387141674337476628) (lf 9298239977124063477814) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 48934106587207) (lf 16375881778) (lf 48934106587207) (lf 48934106587207)) (node (lf 1711438235534573628) (lf 78073244581902) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 10182981059645553156100) (lf 7600815248872875294748) (lf 9224317884044176670758) (lf 10182981059645553156100)) (node (lf 4094124085) (lf 141296639574028) (lf 4094124085) (lf 4094124085)) (node (lf 138003407855771) (lf 6124958618387998687240) (lf 138003407855771) (lf 138003407855771)) (node (lf 3211543) (lf 8781596013080202592270) (lf 3211543) (lf 3211543))) (node (node (lf 8191075032088930599054) (lf 6862999530218191224862) (lf 1071965570885075014) (lf 8191075032088930599054)) (node (lf 630789) (lf 10805493780) (lf 630789) (lf 630789)) (node (lf 2105561) (lf 909801896485994504) (lf 2105561) (lf 2105561)) (node (lf 3195211) (lf 1071972167417741332) (lf 3195211) (lf 3195211))) (node (node (lf 11611234469) (lf 8043618180232095678508) (lf 11611234469) (lf 11611234469)) (node (lf 114912858300615) (lf 111061681578058) (lf 114912858300615) (lf 114912858300615)) (node (lf 9372026984762366017710) (lf 1098962980869193740) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3441021) (lf 134150485884950) (lf 3441021) (lf 3441021)))) (node (node (node (lf 9887797112474236461060) (lf 6420178589958019465240) (lf 1071965573972082758) (lf 9887797112474236461060)) (node (lf 101717107859607) (lf 9298113886230101524552) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191327264458147414166) (lf 108860309160006) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204578693311) (lf 7305604285601620901902) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 84628054252200188107210772) (lf 6863008536317934354460) (lf 8781541985277836836906) (lf 84628054252200188107210772)) (node (lf 12684992669) (lf 1071945231396356108) (lf 12684992669) (lf 12684992669)) (node (lf 8389369885) (lf 945830694041583624) (lf 8389369885) (lf 8389369885)) (node (lf 3490079) (lf 84665750994964) (lf 3490079) (lf 3490079))) (node (node (lf 12081004709) (lf 8855337962174994251806) (lf 1126015363751788626) (lf 12081004709)) (node (lf 5436416009) (lf 909815645481811990) (lf 5436416009) (lf 5436416009)) (node (lf 16175128745) (lf 8781596009781667708936) (lf 16175128745) (lf 16175128745)) (node (lf 3424597) (lf 9224065673668950442006) (lf 3424597) (lf 3424597))) (node (node (lf 61026049810471) (lf 7600959373956556062766) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092016033906830) (lf 141298384650278) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905641320629) (lf 7453232280287582666764) (lf 136905641320629) (lf 136905641320629)) (node (lf 7822104113566684741648) (lf 7453232287984164061210) (lf 7822104113566684741648) (lf 7822104113566684741648)))) (node (node (node (lf 1215997190170869775) (lf 8855256894083166552088) (lf 16375906422) (lf 1215997190170869775)) (node (lf 8120639513) (lf 9150666042126304673878) (lf 8120639513) (lf 8120639513)) (node (lf 14564368585) (lf 141303620452434) (lf 14564368585) (lf 14564368585)) (node (lf 3195139) (lf 747675606824828942) (lf 3195139) (lf 3195139))) (node (node (lf 120409073901723) (lf 9298059818845317169180) (lf 1125993373519233066) (lf 120409073901723)) (node (lf 17114325175) (lf 765700456868823054) (lf 17114325175) (lf 17114325175)) (node (lf 8523604055) (lf 7453178234893030866952) (lf 8523604055) (lf 8523604055)) (node (lf 3326251) (lf 891803990382395412) (lf 3326251) (lf 3326251))) (node (node (lf 101716168335525) (lf 7379481348182792060968) (lf 101716168335525) (lf 101716168335525)) (node (lf 119860593524939) (lf 747686059164614682) (lf 119860593524939) (lf 119860593524939)) (node (lf 16846282987) (lf 7453124193896525578252) (lf 16846282987) (lf 16846282987)) (node (lf 3539297) (lf 8781397859094644441110) (lf 3539297) (lf 3539297))) (node (node (lf 8781442908838841073806) (lf 9371927869829187059758) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16174948557) (lf 141298653085738) (lf 16174948557) (lf 16174948557)) (node (lf 1684415537923153974) (lf 945832893065084940) (lf 1684415537923153974) (lf 1684415537923153974)) (node (lf 8043492064049366286352) (lf 1071941381091901466) (lf 8043492064049366286352) (lf 8043492064049366286352))))) (node (node (node (node (lf 1630351) (lf 8043618164838932889616) (lf 1126034057596977178) (lf 1630351)) (node (lf 11879686289) (lf 8855364996966898057270) (lf 11879686289) (lf 11879686289)) (node (lf 48933972369429) (lf 1157562554597195818) (lf 48933972369429) (lf 48933972369429)) (node (lf 140204578857179) (lf 1071933685047869452) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 79724190736521) (lf 6862900449926877265948) (lf 8781541983078813581350) (lf 79724190736521)) (node (lf 138001394393259) (lf 891801246032773128) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003542139091) (lf 6124949611188743929864) (lf 138003542139091) (lf 138003542139091)) (node (lf 3326221) (lf 78073244827662) (lf 3326221) (lf 3326221))) (node (node (lf 52228882915351) (lf 7822176178857304195102) (lf 137455329034290) (lf 52228882915351)) (node (lf 1515681) (lf 17248321556) (lf 1515681) (lf 1515681)) (node (lf 663585) (lf 1098969577670623240) (lf 663585) (lf 663585)) (node (lf 3178821) (lf 7919255572) (lf 3178821) (lf 3178821))) (node (node (lf 128654538801323) (lf 7896161319033439420456) (lf 128654538801323) (lf 128654538801323)) (node (lf 61028331806795) (lf 1125988427864424474) (lf 61028331806795) (lf 61028331806795)) (node (lf 69826572574767) (lf 675616913275142156) (lf 69826572574767) (lf 69826572574767)) (node (lf 3449251) (lf 1098987170796453910) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9740205152083120300036) (lf 9371909838938003128336) (lf 134151828439082) (lf 9740205152083120300036)) (node (lf 1098981675520925860) (lf 9372080996614564446262) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 47834326425623) (lf 17247944754) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980599005) (lf 6124994650483552600078) (lf 16980599005) (lf 16980599005))) (node (node (lf 47832447000599) (lf 9371702679952213475356) (lf 134151559626790) (lf 47832447000599)) (node (lf 4094074925) (lf 90170759151628) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956933029675162) (lf 7453124191697502322696) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3424537) (lf 1071934784559497230) (lf 3424537) (lf 3424537))) (node (node (lf 270367) (lf 7600878300367170224158) (lf 1126008766682021958) (lf 270367)) (node (lf 47834058006599) (lf 141304022384660) (lf 47834058006599) (lf 47834058006599)) (node (lf 9445732885817342951584) (lf 74774709944328) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3342667) (lf 134156391399444) (lf 3342667) (lf 3342667))) (node (node (lf 11879686309) (lf 7600878309163263246382) (lf 11879686309) (lf 11879686309)) (node (lf 131405532717255) (lf 141303217422446) (lf 131405532717255) (lf 131405532717255)) (node (lf 9372022478413690945710) (lf 765702106002046988) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3359103) (lf 765702106941571098) (lf 3359103) (lf 3359103)))) (node (node (node (lf 112711552966797) (lf 8043492068447412797464) (lf 945866983428735050) (lf 112711552966797)) (node (lf 104465954168982) (lf 9372081006510169096264) (lf 104465954168982) (lf 104465954168982)) (node (lf 999917328870719638) (lf 1157562556476244038) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9445881521099197104318) (lf 9224065669270903930894) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 7969822190145161576584) (lf 7896026204447548293148) (lf 7748542331546732412970) (lf 7969822190145161576584)) (node (lf 8523341883) (lf 1125988426924900364) (lf 8523341883) (lf 8523341883)) (node (lf 14832853149) (lf 738672811387830280) (lf 14832853149) (lf 14832853149)) (node (lf 3227943) (lf 91270471270420) (lf 3227943) (lf 3227943))) (node (node (lf 161631296618535) (lf 9150512888952648220702) (lf 137455329034358) (lf 161631296618535)) (node (lf 13490512009) (lf 1071945232067444758) (lf 13490512009) (lf 13490512009)) (node (lf 16712081609) (lf 1099009160089813000) (lf 16712081609) (lf 16712081609)) (node (lf 3359063) (lf 891802896239738902) (lf 3359063) (lf 3359063))) (node (node (lf 97318524510375) (lf 7896134300734210031662) (lf 97318524510375) (lf 97318524510375)) (node (lf 7583965263) (lf 1157536166049300518) (lf 7583965263) (lf 7583965263)) (node (lf 136905641074869) (lf 747674511876603916) (lf 136905641074869) (lf 136905641074869)) (node (lf 6862891436130552741904) (lf 747682208457998362) (lf 6862891436130552741904) (lf 6862891436130552741904)))) (node (node (node (lf 11745239183) (lf 7896044216647034552344) (lf 7305676356389798494246) (lf 11745239183)) (node (lf 16711622837) (lf 9372081028500401651824) (lf 16711622837) (lf 16711622837)) (node (lf 16711884953) (lf 134156391817326) (lf 16711884953) (lf 16711884953)) (node (lf 3260675) (lf 8781397854696597929998) (lf 3260675) (lf 3260675))) (node (node (lf 119859250954395) (lf 8855364982673246896156) (lf 134153706717234) (lf 119859250954395)) (node (lf 516129) (lf 891801246435426318) (lf 516129) (lf 516129)) (node (lf 8523603999) (lf 747687707224096776) (lf 8523603999) (lf 8523603999)) (node (lf 3195187) (lf 134151558971412) (lf 3195187) (lf 3195187))) (node (node (lf 11342766217) (lf 7379517376979811090472) (lf 11342766217) (lf 11342766217)) (node (lf 1679437) (lf 1157518573057687578) (lf 1679437) (lf 1679437)) (node (lf 16846250155) (lf 639588120819515404) (lf 16846250155) (lf 16846250155)) (node (lf 3309935) (lf 765694403380854806) (lf 3309935) (lf 3309935))) (node (node (lf 1450033) (lf 9372062977818008420398) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 909820588183601185) (lf 1728595) (lf 1728595)) (node (lf 13872528070710259286072) (lf 1125976880844259340) (lf 13872528070710259286072) (lf 13872528070710259286072)) (node (lf 6420241635954756255760) (lf 7453376403172240179226) (lf 6420241635954756255760) (lf 6420241635954756255760)))))) (node (node (node (node (node (lf 1409359877) (lf 7527055287578597376016) (lf 9224263834251578359834) (lf 1409359877)) (node (lf 3288703017) (lf 7600896327959819272246) (lf 3288703017) (lf 3288703017)) (node (lf 120410953392339) (lf 945849388893880362) (lf 120410953392339) (lf 120410953392339)) (node (lf 2056315) (lf 891789699952721932) (lf 2056315) (lf 2056315))) (node (node (lf 113811198828687) (lf 9298059816646293913624) (lf 765703204037279782) (lf 113811198828687)) (node (lf 67624059232299) (lf 1157503178686709768) (lf 67624059232299) (lf 67624059232299)) (node (lf 67626206978123) (lf 16375881846) (lf 67626206978123) (lf 67626206978123)) (node (lf 3350935) (lf 7305676343195658960910) (lf 3350935) (lf 3350935))) (node (node (lf 33537051025421) (lf 8855401011470265925660) (lf 134153975185458) (lf 33537051025421)) (node (lf 1056817) (lf 1157540562485264398) (lf 1056817) (lf 1056817)) (node (lf 14967038159) (lf 945846090828759048) (lf 14967038159) (lf 14967038159)) (node (lf 3391797) (lf 909820588183601172) (lf 3391797) (lf 3391797))) (node (node (lf 11342749833) (lf 9371765736944066543656) (lf 11342749833) (lf 11342749833)) (node (lf 12249052440094493458444) (lf 891801247240732698) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16980517069) (lf 747674506507747340) (lf 16980517069) (lf 16980517069)) (node (lf 3457393) (lf 1098971777633435670) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1122313) (lf 8043681215233716191248) (lf 909818395200405542) (lf 1122313)) (node (lf 168228903354419) (lf 9371900852629469298742) (lf 168228903354419) (lf 168228903354419)) (node (lf 12544200349672429731860) (lf 111061479538738) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 9372081034555501134042) (lf 747675606019375118) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 29139004497941) (lf 8043492070646436053020) (lf 8781559997477323096102) (lf 29139004497941)) (node (lf 138001260044443) (lf 1157555955245629448) (lf 138001260044443) (lf 138001260044443)) (node (lf 122610245066955) (lf 7748263089678137262088) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375377) (lf 891790799464349710) (lf 3375377) (lf 3375377))) (node (node (lf 86441664369572614550798350) (lf 6862963501421172195358) (lf 909835984299442246) (lf 86441664369572614550798350)) (node (lf 9445588753034933305504) (lf 108862456250388) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105567) (lf 7453250292487068925960) (lf 2105567) (lf 2105567)) (node (lf 3227975) (lf 108859570569236) (lf 3227975) (lf 3227975))) (node (node (lf 33538124898317) (lf 9298122875837170237480) (lf 33538124898317) (lf 33538124898317)) (node (lf 43435743043599) (lf 11006263329) (lf 43435743043599) (lf 43435743043599)) (node (lf 1648379043718479918) (lf 738675010679554060) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3244411) (lf 9224281846451064619030) (lf 3244411) (lf 3244411)))) (node (node (node (lf 110512261243017) (lf 9372080975723843518480) (lf 115459727441970) (lf 110512261243017)) (node (lf 34638307680295) (lf 8043735281518988918842) (lf 34638307680295) (lf 34638307680295)) (node (lf 103367511432038939215052822) (lf 945864784204152902) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69827243729007) (lf 1098960781980123150) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1252047979033116695) (lf 7527055294175667142684) (lf 945849385739501610) (lf 1252047979033116695)) (node (lf 12685107381) (lf 88520081686540) (lf 12685107381) (lf 12685107381)) (node (lf 6241869901) (lf 9224011622776840503304) (lf 6241869901) (lf 6241869901)) (node (lf 3277083) (lf 747680004065902612) (lf 3277083) (lf 3277083))) (node (node (lf 1319069) (lf 8043618172535514284062) (lf 134153975545930) (lf 1319069)) (node (lf 14430052551) (lf 765694402843910166) (lf 14430052551) (lf 14430052551)) (node (lf 1958119) (lf 1098987169856929800) (lf 1958119) (lf 1958119)) (node (lf 3195219) (lf 137447141720084) (lf 3195219) (lf 3195219))) (node (node (lf 12684992653) (lf 9371765740242601426990) (lf 12684992653) (lf 12684992653)) (node (lf 131406606491847) (lf 11007172726) (lf 131406606491847) (lf 131406606491847)) (node (lf 1974511) (lf 1071946880663797772) (lf 1974511) (lf 1974511)) (node (lf 3506559) (lf 1071946881603321882) (lf 3506559) (lf 3506559)))) (node (node (node (lf 112161730035853) (lf 7600842268271616311320) (lf 1071972171041849426) (lf 112161730035853)) (node (lf 3825655833) (lf 9371909873022863589454) (lf 3825655833) (lf 3825655833)) (node (lf 5973385241) (lf 111061479899210) (lf 5973385241) (lf 5973385241)) (node (lf 1056889) (lf 909817294212382734) (lf 1056889) (lf 1056889))) (node (node (lf 50031738724379) (lf 7822257242551085383708) (lf 8781596028473365381162) (lf 50031738724379)) (node (lf 8523341871) (lf 1157507577135939598) (lf 8523341871) (lf 8523341871)) (node (lf 14832738461) (lf 7748308125674411048968) (lf 14832738461) (lf 14832738461)) (node (lf 3424553) (lf 115459727441940) (lf 3424553) (lf 3424553))) (node (node (lf 1384489) (lf 9150566932148176764958) (lf 1384489) (lf 1384489)) (node (lf 50033081294923) (lf 141303619960854) (lf 50033081294923) (lf 50033081294923)) (node (lf 131956832010408) (lf 1125974681821560840) (lf 131956832010408) (lf 131956832010408)) (node (lf 3318163) (lf 90170020773910) (lf 3318163) (lf 3318163))) (node (node (lf 131403384971431) (lf 8855392014166615818286) (lf 131403384971431) (lf 131403384971431)) (node (lf 7583965257) (lf 141303620091942) (lf 7583965257) (lf 7583965257)) (node (lf 1135041812513849524) (lf 7748398199865981878284) (lf 1135041812513849524) (lf 1135041812513849524)) (node (lf 9297861653864642740240) (lf 7748398207562563272730) (lf 9297861653864642740240) (lf 9297861653864642740240))))) (node (node (node (node (lf 172037) (lf 6862999522521609830416) (lf 909811795043631130) (lf 172037)) (node (lf 7583703081) (lf 9297996782744185028662) (lf 7583703081) (lf 7583703081)) (node (lf 1089990970954121427) (lf 134151828414506) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 69827243499579) (lf 1098989369148653580) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 26939175854089) (lf 8855401009271242670104) (lf 945847186716246054) (lf 26939175854089)) (node (lf 67624193450027) (lf 1157507576733286408) (lf 67624193450027) (lf 67624193450027)) (node (lf 67626072694859) (lf 141304023384186) (lf 67626072694859) (lf 67626072694859)) (node (lf 3514795) (lf 765690009897746446) (lf 3514795) (lf 3514795))) (node (node (lf 85837127663781805736280076) (lf 9371927859933582409756) (lf 134154512121906) (lf 85837127663781805736280076)) (node (lf 1564849) (lf 141303619895310) (lf 1564849) (lf 1564849)) (node (lf 14966972575) (lf 1125990075923906568) (lf 14966972575) (lf 14966972575)) (node (lf 3375425) (lf 93466407550996) (lf 3375425) (lf 3375425))) (node (node (lf 163830319906859) (lf 8855337967672552390696) (lf 163830319906859) (lf 163830319906859)) (node (lf 121509793849485) (lf 1157540563290570778) (lf 121509793849485) (lf 121509793849485)) (node (lf 138554573144268) (lf 909804095509004300) (lf 138554573144268) (lf 138554573144268)) (node (lf 3211639) (lf 909809593067388950) (lf 3211639) (lf 3211639)))) (node (node (node (lf 22541666164741) (lf 9150512881256066826256) (lf 91270471925798) (lf 22541666164741)) (node (lf 31339638579221) (lf 9371909859828724056118) (lf 31339638579221) (lf 31339638579221)) (node (lf 120960776315090) (lf 141301337702450) (lf 120960776315090) (lf 120960776315090)) (node (lf 9372076526007534436538) (lf 909805195020632078) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 10182836931263069331460) (lf 9371657643955939688476) (lf 8781596026274342125606) (lf 10182836931263069331460)) (node (lf 9224227824150619963546) (lf 1157562552315494408) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138003676356763) (lf 9224002615577585745928) (lf 138003676356763) (lf 138003676356763)) (node (lf 3522833) (lf 1098989369282871310) (lf 3522833) (lf 3522833))) (node (node (lf 122606218076311) (lf 7379481342685233922078) (lf 945864781318471750) (lf 122606218076311)) (node (lf 598021) (lf 115457378631700) (lf 598021) (lf 598021)) (node (lf 2105565) (lf 765686711362863112) (lf 2105565) (lf 2105565)) (node (lf 3490121) (lf 134153975185428) (lf 3490121) (lf 3490121))) (node (node (lf 11879686315) (lf 9372080988917983051816) (lf 11879686315) (lf 11879686315)) (node (lf 61028197523471) (lf 108862658322502) (lf 61028197523471) (lf 61028197523471)) (node (lf 131407143362735) (lf 7305604284502109274124) (lf 131407143362735) (lf 131407143362735)) (node (lf 3375485) (lf 1099009161029337110) (lf 3375485) (lf 3375485)))) (node (node (node (lf 42333143965709) (lf 7895909108658213191704) (lf 137449960325170) (lf 42333143965709)) (node (lf 65425170161703) (lf 9371927876426256826426) (lf 65425170161703) (lf 65425170161703)) (node (lf 122609976631447) (lf 134153707462726) (lf 122609976631447) (lf 122609976631447)) (node (lf 115457138711704186634616894) (lf 6125012664882062114830) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 963870386419859607) (lf 9297942725255005323292) (lf 1125993373518676010) (lf 963870386419859607)) (node (lf 12685058221) (lf 945844441829752844) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 765686706262409224) (lf 8389369941) (lf 8389369941)) (node (lf 3490077) (lf 1125982378402168852) (lf 3490077) (lf 3490077))) (node (node (lf 98967590600869) (lf 9371783745845017919518) (lf 1071972167954841682) (lf 98967590600869)) (node (lf 1646665) (lf 141297310908438) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 1098989368880218120) (lf 16040911015) (lf 16040911015)) (node (lf 3342675) (lf 693636809342795798) (lf 3342675) (lf 3342675))) (node (node (lf 61026184060967) (lf 9150422825756193669166) (lf 61026184060967) (lf 61026184060967)) (node (lf 8781587041621250719886) (lf 765703206922960934) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16846315731) (lf 6272640659568023879692) (lf 16846315731) (lf 16846315731)) (node (lf 6715299469142098378768) (lf 6272640667264605274138) (lf 6715299469142098378768) (lf 6715299469142098378768)))) (node (node (node (lf 43432789811215) (lf 7600878297068635340824) (lf 134156391841902) (lf 43432789811215)) (node (lf 8120639541) (lf 9372081009808703979598) (lf 8120639541) (lf 8120639541)) (node (lf 14564384981) (lf 1157555960211685458) (lf 14564384981) (lf 14564384981)) (node (lf 2105593) (lf 90169483902990) (lf 2105593) (lf 2105593))) (node (node (lf 1270064576834273307) (lf 9297996768450533867548) (lf 1071950177722286122) (lf 1270064576834273307)) (node (lf 12819325087) (lf 747686058359308302) (lf 12819325087) (lf 12819325087)) (node (lf 8523604059) (lf 6125012661583527231496) (lf 8523604059) (lf 8523604059)) (node (lf 3244331) (lf 137449960325140) (lf 3244331) (lf 3244331))) (node (node (lf 10920724719606218145800) (lf 9372026940224896368670) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 181425459019851) (lf 1157562553255018518) (lf 181425459019851) (lf 181425459019851)) (node (lf 2056427) (lf 6272532573176966791180) (lf 2056427) (lf 2056427)) (node (lf 3473761) (lf 7305658333195195957270) (lf 3473761) (lf 3473761))) (node (node (lf 131403384938639) (lf 9298122879135705120814) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448521) (lf 1157562554328760358) (lf 14027448521) (lf 14027448521)) (node (lf 66528440148023) (lf 9224137725765430362124) (lf 66528440148023) (lf 66528440148023)) (node (lf 6862900443329807499280) (lf 891797393312727066) (lf 6862900443329807499280) (lf 6862900443329807499280))))) (node (node (node (node (lf 1630345) (lf 9297978747454954586128) (lf 1099009161297772570) (lf 1630345)) (node (lf 11879702673) (lf 9371864823832450269238) (lf 11879702673) (lf 11879702673)) (node (lf 133055538446547) (lf 141298653642794) (lf 133055538446547) (lf 133055538446547)) (node (lf 140204713140411) (lf 945832895481266188) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 82209907429036952849072140) (lf 6198817663272125448220) (lf 1125991174495420454) (lf 82209907429036952849072140)) (node (lf 67623924883483) (lf 765686706262515720) (lf 67623924883483) (lf 67623924883483)) (node (lf 104576584825608357357961242) (lf 5534653800828964536328) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326217) (lf 945833992576712718) (lf 3326217) (lf 3326217))) (node (node (lf 990895282853224588) (lf 6420223629252828135454) (lf 130849803452466) (lf 990895282853224588)) (node (lf 1548449) (lf 88520752545812) (lf 1548449) (lf 1548449)) (node (lf 778273) (lf 7453232278088559411208) (lf 778273) (lf 778273)) (node (lf 3506497) (lf 115454224252948) (lf 3506497) (lf 3506497))) (node (node (lf 129205167038635) (lf 8855364989270316662824) (lf 129205167038635) (lf 129205167038635)) (node (lf 990906280989769868) (lf 141303619993626) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 138554572898476) (lf 1125976880844013580) (lf 138554572898476) (lf 138554572898476)) (node (lf 3342711) (lf 82471291338774) (lf 3342711) (lf 3342711)))) (node (node (node (lf 40134926082057) (lf 8855391997673941401616) (lf 909820594223661098) (lf 40134926082057)) (node (lf 134702591025317) (lf 9372026953419035902006) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232641470535) (lf 16375619634) (lf 52232641470535) (lf 52232641470535)) (node (lf 14020102025499227422780) (lf 1125977980355641358) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1237015) (lf 7822176177757792567324) (lf 1099009162103078950) (lf 1237015)) (node (lf 4094124077) (lf 725162012774154252) (lf 4094124077) (lf 4094124077)) (node (lf 138003407790235) (lf 6272532570977943535624) (lf 138003407790235) (lf 138003407790235)) (node (lf 3277079) (lf 1098993767329447950) (lf 3277079) (lf 3277079))) (node (node (lf 8191210140627843104910) (lf 8043591150937750011934) (lf 9224444002425929318470) (lf 8191210140627843104910)) (node (lf 696325) (lf 137447141023764) (lf 696325) (lf 696325)) (node (lf 1777825) (lf 945830694041829384) (lf 1777825) (lf 1777825)) (node (lf 3244363) (lf 134154512121876) (lf 3244363) (lf 3244363))) (node (node (lf 12684992683) (lf 9371783753541599313964) (lf 12684992683) (lf 12684992683)) (node (lf 131405666967755) (lf 141300801503306) (lf 131405666967755) (lf 131405666967755)) (node (lf 8855513644349823500462) (lf 693631316348059660) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3473789) (lf 1126034057328541718) (lf 3473789) (lf 3473789)))) (node (node (node (lf 9887797121270329483268) (lf 6862900447727854010392) (lf 134153707487302) (lf 9887797121270329483268)) (node (lf 105015642742935) (lf 9371909869724328706120) (lf 105015642742935) (lf 105015642742935)) (node (lf 999917878962176150) (lf 141300532691014) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1153061709118554334) (lf 7453178238191565750286) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 84628054252200188107210760) (lf 7527091322972686172188) (lf 1098987172138631210) (lf 84628054252200188107210760)) (node (lf 1564735) (lf 134151224262668) (lf 1564735) (lf 1564735)) (node (lf 14832853205) (lf 134149545558024) (lf 14832853205) (lf 14832853205)) (node (lf 3522847) (lf 891797393312530452) (lf 3522847) (lf 3522847))) (node (node (lf 1368103) (lf 9298059819944828796958) (lf 134156391465070) (lf 1368103)) (node (lf 5973286921) (lf 1157536164975558678) (lf 5973286921) (lf 5973286921)) (node (lf 16711999689) (lf 1098993766926794760) (lf 16711999689) (lf 16711999689)) (node (lf 3473749) (lf 747687708163620886) (lf 3473749) (lf 3473749))) (node (node (lf 61026049810447) (lf 8855337970971087274030) (lf 61026049810447) (lf 61026049810447)) (node (lf 1712209) (lf 891803996489564198) (lf 1712209) (lf 1712209)) (node (lf 139104664576181) (lf 7748380185467472363532) (lf 139104664576181) (lf 139104664576181)) (node (lf 8043465042451602014224) (lf 7748380193164053757978) (lf 8043465042451602014224) (lf 8043465042451602014224)))) (node (node (node (lf 1216014782356914191) (lf 9371765728147973521432) (lf 137455329378426) (lf 1216014782356914191)) (node (lf 12416639157) (lf 9298239994716249522262) (lf 12416639157) (lf 12416639157)) (node (lf 16711885013) (lf 115459526410322) (lf 16711885013) (lf 16711885013)) (node (lf 3219847) (lf 7305658328797149446158) (lf 3219847) (lf 3219847))) (node (node (lf 102265185861787) (lf 7896125283639350624284) (lf 909835981346619442) (lf 102265185861787)) (node (lf 12819226783) (lf 1157518572252381198) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 8781343808202534502408) (lf 6376054815) (lf 6376054815)) (node (lf 3391789) (lf 909818389160312852) (lf 3391789) (lf 3391789))) (node (node (lf 11342766245) (lf 7822203205952626606120) (lf 11342766245) (lf 11342766245)) (node (lf 128656686547147) (lf 1157516374034399258) (lf 128656686547147) (lf 128656686547147)) (node (lf 16040943819) (lf 7748272099076415275020) (lf 16040943819) (lf 16040943819)) (node (lf 3211631) (lf 1098969578610147350) (lf 3211631) (lf 3211631))) (node (node (lf 8781505959783715651726) (lf 9298239972726016966702) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027432081) (lf 891806189405683745) (lf 14027432081) (lf 14027432081)) (node (lf 1684412239320891446) (lf 1071933684510507020) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 7379454313390888255504) (lf 134150753763354) (lf 7379454313390888255504) (lf 7379454313390888255504))))) (node (node (node (node (lf 1368215) (lf 9297996761853464100880) (lf 1125984577426210842) (lf 1368215)) (node (lf 11879653521) (lf 9150512902146787754038) (lf 11879653521) (lf 11879653521)) (node (lf 51132995624981) (lf 108856349179937) (lf 51132995624981) (lf 51132995624981)) (node (lf 140204578857147) (lf 134149814796300) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 7674638256168252850316) (lf 7526983236581629083676) (lf 1098987171870195750) (lf 7674638256168252850316)) (node (lf 138001394393243) (lf 1157533965012746248) (lf 138001394393243) (lf 138001394393243)) (node (lf 121510733439131) (lf 6272523563778688778248) (lf 121510733439131) (lf 121510733439131)) (node (lf 3211535) (lf 1125977980355887118) (lf 3211535) (lf 3211535))) (node (node (lf 52228882915343) (lf 7895963155152276619294) (lf 137447141720114) (lf 52228882915343)) (node (lf 2105529) (lf 93461307203604) (lf 2105529) (lf 2105529)) (node (lf 106390194915959185433296928) (lf 747672312853348360) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3293509) (lf 137447141163028) (lf 3293509) (lf 3293509))) (node (node (lf 128655344107691) (lf 8855392010868080934952) (lf 128655344107691) (lf 128655344107691)) (node (lf 61028331806791) (lf 1157562553523453978) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129856700463) (lf 7305586270103599759372) (lf 62129856700463) (lf 62129856700463)) (node (lf 3473785) (lf 891795197510860822) (lf 3473785) (lf 3473785)))) (node (node (node (lf 9740205152083657170948) (lf 9298140877041540218896) (lf 93469495181354) (lf 9740205152083657170948)) (node (lf 134153036562613) (lf 8043681238323460374586) (lf 134153036562613) (lf 134153036562613)) (node (lf 65426781003799) (lf 137449758998578) (lf 65426781003799) (lf 65426781003799)) (node (lf 16980549853) (lf 6272568603073497448462) (lf 16980549853) (lf 16980549853))) (node (node (lf 47832447049751) (lf 6862963500321660567580) (lf 1126034058402283558) (lf 47832447049751)) (node (lf 4094074909) (lf 141298251169804) (lf 4094074909) (lf 4094074909)) (node (lf 9224371956933029609626) (lf 7748272096877392019464) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3490073) (lf 9224443971639603740686) (lf 3490073) (lf 3490073))) (node (node (lf 270365) (lf 7896026205547059920926) (lf 8781596046065551425610) (lf 270365)) (node (lf 179225630408775) (lf 725164212468531222) (lf 179225630408775) (lf 179225630408775)) (node (lf 1925351) (lf 1125974681821003784) (lf 1925351) (lf 1925351)) (node (lf 3391821) (lf 130849803452436) (lf 3391821) (lf 3391821))) (node (node (lf 11879686285) (lf 7896026214343152943150) (lf 11879686285) (lf 11879686285)) (node (lf 113813078204559) (lf 16375906337) (lf 113813078204559) (lf 113813078204559)) (node (lf 1974385) (lf 90169349128204) (lf 1974385) (lf 1974385)) (node (lf 3383707) (lf 90170288652314) (lf 3383707) (lf 3383707)))) (node (node (node (lf 94568470151309) (lf 9297870665461944008728) (lf 1071967772995338314) (lf 94568470151309)) (node (lf 101167352037526) (lf 9372081008709192351820) (lf 101167352037526) (lf 101167352037526)) (node (lf 5973401685) (lf 1071967772794011722) (lf 5973401685) (lf 5973401685)) (node (lf 1153061708313116862) (lf 747687707626749966) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 972878685320454280) (lf 8855256896282189807644) (lf 8781559999676346351658) (lf 972878685320454280)) (node (lf 4228309039) (lf 1125976881314611212) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 6124994647185017716744) (lf 14832804045) (lf 14832804045)) (node (lf 3260711) (lf 93469494558740) (lf 3260711) (lf 3260711))) (node (node (lf 161631833489447) (lf 9371873817837565493278) (lf 161631833489447) (lf 161631833489447)) (node (lf 14027399305) (lf 1157555956185153558) (lf 14027399305) (lf 14027399305)) (node (lf 16712081577) (lf 1071931486024613896) (lf 16712081577) (lf 16712081577)) (node (lf 3424599) (lf 909817294749253654) (lf 3424599) (lf 3424599))) (node (node (lf 97318524510351) (lf 8043708253324154880046) (lf 97318524510351) (lf 97318524510351)) (node (lf 5436465169) (lf 1157540564095877158) (lf 5436465169) (lf 5436465169)) (node (lf 139104664330421) (lf 9224119711366920847372) (lf 139104664330421) (lf 139104664330421)) (node (lf 7600761199080276983824) (lf 9224119719063502241818) (lf 7600761199080276983824) (lf 7600761199080276983824)))) (node (node (node (lf 13892722831) (lf 8043618169236979400728) (lf 7453250308979743342630) (lf 13892722831)) (node (lf 12416524441) (lf 9372081032898448162936) (lf 12416524441) (lf 12416524441)) (node (lf 1794139) (lf 141303620681838) (lf 1794139) (lf 1794139)) (node (lf 3285391) (lf 1098969578073276430) (lf 3285391) (lf 3285391))) (node (node (lf 119859250970779) (lf 7896161312436369653788) (lf 108859570569266) (lf 119859250970779)) (node (lf 499761) (lf 1157533965415399438) (lf 499761) (lf 499761)) (node (lf 14967070935) (lf 765702105733611528) (lf 14967070935) (lf 14967070935)) (node (lf 3227955) (lf 91267384262676) (lf 3227955) (lf 3227955))) (node (node (lf 97318121808009) (lf 7822239234749645635624) (lf 97318121808009) (lf 97318121808009)) (node (lf 6241755211) (lf 84665751052314) (lf 6241755211) (lf 6241755211)) (node (lf 15772246187) (lf 9224011624975863758860) (lf 15772246187) (lf 15772246187)) (node (lf 3342703) (lf 7305676347593705472022) (lf 3342703) (lf 3342703))) (node (node (lf 3288719405) (lf 9372080992216517935150) (lf 3288719405) (lf 3288719405)) (node (lf 50033618231379) (lf 909820594022334506) (lf 50033618231379) (lf 50033618231379)) (node (lf 1693423836756377656) (lf 7453376395475658784780) (lf 1693423836756377656) (lf 1693423836756377656)) (node (lf 7600833256674315042832) (lf 7748524308352129875994) (lf 7600833256674315042832) (lf 7600833256674315042832)))))) (node (node (node (node (node (lf 73733) (lf 7600842263873569800208) (lf 7748542322750639390746) (lf 73733)) (node (lf 3288702993) (lf 7896044233139708969014) (lf 3288702993) (lf 3288702993)) (node (lf 133605092925651) (lf 1071950180607967274) (lf 133605092925651) (lf 133605092925651)) (node (lf 69827377979483) (lf 9224263826554996965388) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 927837191354318991) (lf 8855364980474223640600) (lf 9224137740059081523238) (lf 927837191354318991)) (node (lf 67624059232283) (lf 88519813005320) (lf 67624059232283) (lf 67624059232283)) (node (lf 67626206978075) (lf 16375619702) (lf 67626206978075) (lf 67626206978075)) (node (lf 3416479) (lf 7453250295785603809294) (lf 3416479) (lf 3416479))) (node (node (lf 51129237069837) (lf 8855419025868775440412) (lf 111058593857586) (lf 51129237069837)) (node (lf 96718788214909369626001440) (lf 1071945231530573838) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587351) (lf 1071946880395362312) (lf 17114587351) (lf 17114587351)) (node (lf 3522871) (lf 945849385739436052) (lf 3522871) (lf 3522871))) (node (node (lf 6789194545579406164104) (lf 8043618178033072422952) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027432139) (lf 1157533966220705818) (lf 14027432139) (lf 14027432139)) (node (lf 16980517037) (lf 765688905285664780) (lf 16980517037) (lf 16980517037)) (node (lf 3482023) (lf 765694407944257558) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13745036271621) (lf 8855337954478412857360) (lf 945847192219435046) (lf 13745036271621)) (node (lf 168229171789875) (lf 8855401025763917086774) (lf 168229171789875) (lf 168229171789875)) (node (lf 134704738771155) (lf 115454224252961) (lf 134704738771155) (lf 134704738771155)) (node (lf 9372081034555501134010) (lf 765690004797292558) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 46731190542357) (lf 8855148809891132719132) (lf 1098989370893484070) (lf 46731190542357)) (node (lf 855787295844155546) (lf 141303619846152) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 138003676356819) (lf 8781280757807751200776) (lf 138003676356819) (lf 138003676356819)) (node (lf 3440913) (lf 9224263827654508593166) (lf 3440913) (lf 3440913))) (node (node (lf 86441664369572614550765582) (lf 7527046288075924013086) (lf 9224281872839343685702) (lf 86441664369572614550765582)) (node (lf 630857) (lf 111061479538708) (lf 630857) (lf 630857)) (node (lf 1826977) (lf 7748398197666958622728) (lf 1826977) (lf 1826977)) (node (lf 3260743) (lf 1126008766681628692) (lf 3260743) (lf 3260743))) (node (node (lf 11068316686594672508940) (lf 9371909852132142661672) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 61029271330891) (lf 11007172658) (lf 61029271330891) (lf 61029271330891)) (node (lf 1648386740299874350) (lf 6125012663782550487052) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3277179) (lf 8781596017478249103382) (lf 3277179) (lf 3277179)))) (node (node (node (lf 900812294652559497) (lf 5829873772398985314328) (lf 130852890460210) (lf 900812294652559497)) (node (lf 30239992635415) (lf 8855419042361449857082) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748167) (lf 1157540566243360838) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827243728991) (lf 675618017350172686) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 118208171548823) (lf 7600842270470639566876) (lf 1071950177184923690) (lf 118208171548823)) (node (lf 12685107373) (lf 891801246301208588) (lf 12685107373) (lf 12685107373)) (node (lf 8389369947) (lf 675614712372822024) (lf 8389369947) (lf 8389369947)) (node (lf 3293467) (lf 765694402843820052) (lf 3293467) (lf 3293467))) (node (node (lf 1319065) (lf 8855274911780210950174) (lf 1126034060818202698) (lf 1319065)) (node (lf 15503794375) (lf 765700457405693974) (lf 15503794375) (lf 15503794375)) (node (lf 1892551) (lf 891787500929466376) (lf 1892551) (lf 1892551)) (node (lf 3227987) (lf 738675011350642710) (lf 3227987) (lf 3227987))) (node (node (lf 6936768500368374268044) (lf 7600896323561772761134) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405532684431) (lf 17248321654) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974481) (lf 134151425589260) (lf 1974481) (lf 1974481)) (node (lf 3539327) (lf 134151425703962) (lf 3539327) (lf 3539327)))) (node (node (node (lf 918828892453732493) (lf 8855220865286147522584) (lf 134154512793682) (lf 918828892453732493)) (node (lf 8120639543) (lf 9298239990318203011150) (lf 8120639543) (lf 8120639543)) (node (lf 8120901705) (lf 141300801126474) (lf 8120901705) (lf 8120901705)) (node (lf 1056881) (lf 945846091231412238) (lf 1056881) (lf 1056881))) (node (node (lf 50031738740763) (lf 8043618171436002656284) (lf 1098993769208496170) (lf 50031738740763)) (node (lf 8523341855) (lf 725164211931660302) (lf 8523341855) (lf 8523341855)) (node (lf 1826911) (lf 1098960781577469960) (lf 1826911) (lf 1826911)) (node (lf 3457321) (lf 130852890460180) (lf 3457321) (lf 3457321))) (node (node (lf 26940786663433) (lf 9298140884738121613342) (lf 26940786663433) (lf 26940786663433)) (node (lf 1486237360290627659) (lf 88520753332246) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 136354878521512) (lf 639588114242846732) (lf 136354878521512) (lf 136354878521512)) (node (lf 3375457) (lf 1125990076863430678) (lf 3375457) (lf 3375457))) (node (node (lf 105015105904783) (lf 9298113871936450363438) (lf 105015105904783) (lf 105015105904783)) (node (lf 5436416017) (lf 91270270599206) (lf 5436416017) (lf 5436416017)) (node (lf 1135043461982617780) (lf 8781415867995595816972) (lf 1135043461982617780) (lf 1135043461982617780)) (node (lf 9371648630159615164432) (lf 8781415875692177211418) (lf 9371648630159615164432) (lf 9371648630159615164432))))) (node (node (node (node (lf 1171593) (lf 8043591143241168617488) (lf 9224281848650087874586) (lf 1171593)) (node (lf 7583703057) (lf 9371783759039157452854) (lf 7583703057) (lf 7583703057)) (node (lf 119861130461395) (lf 141303620124714) (lf 119861130461395) (lf 119861130461395)) (node (lf 1702429936701104186) (lf 9224281840953506480140) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 44531361898505) (lf 9298239960631389061144) (lf 1071947978161668134) (lf 44531361898505)) (node (lf 32439015923739) (lf 725164211529007112) (lf 32439015923739) (lf 32439015923739)) (node (lf 50033349713947) (lf 141304022384758) (lf 50033349713947) (lf 50033349713947)) (node (lf 3547567) (lf 9224137726864941989902) (lf 3547567) (lf 3547567))) (node (node (lf 990879889489084556) (lf 9298239962830412316700) (lf 115456640434226) (lf 990879889489084556)) (node (lf 1564833) (lf 141296774594574) (lf 1564833) (lf 1564833)) (node (lf 17114587295) (lf 6272640657369000624136) (lf 17114587295) (lf 17114587295)) (node (lf 3408193) (lf 1125993373518610452) (lf 3408193) (lf 3408193))) (node (node (lf 163831125213227) (lf 9298059825442386935848) (lf 163831125213227) (lf 163831125213227)) (node (lf 13758980237) (lf 1071945232335880218) (lf 13758980237) (lf 13758980237)) (node (lf 138554573144236) (lf 945832893064839180) (lf 138554573144236) (lf 138554573144236)) (node (lf 3252619) (lf 945838390623223830) (lf 3252619) (lf 3252619)))) (node (node (node (lf 22541666230281) (lf 9298086833846011674640) (lf 1125991177314582566) (lf 22541666230281)) (node (lf 33538661834773) (lf 9298140897932261146678) (lf 33538661834773) (lf 33538661834773)) (node (lf 134155184308437) (lf 141303216980018) (lf 134155184308437) (lf 134155184308437)) (node (lf 2072701) (lf 1071934784021889038) (lf 2072701) (lf 2072701))) (node (node (lf 10182981046451145187332) (lf 6715371533333206204444) (lf 1098993768940060710) (lf 10182981046451145187332)) (node (lf 1126003273486385306) (lf 725157614727577612) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 138003407855819) (lf 5682236760618164142088) (lf 138003407855819) (lf 138003407855819)) (node (lf 3178773) (lf 909805197973864462) (lf 3178773) (lf 3178773))) (node (node (lf 105014032031887) (lf 7600842271570151194654) (lf 9224317901636362715206) (lf 105014032031887)) (node (lf 696397) (lf 16375881748) (lf 696397) (lf 696397)) (node (lf 1810593) (lf 9224137723566407106568) (lf 1810593) (lf 1810593)) (node (lf 3539273) (lf 111058593857556) (lf 3539273) (lf 3539273))) (node (node (lf 103915460059301) (lf 7527055302971760164908) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364644900102929465358) (lf 108862658060358) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773255855) (lf 7748326142271943819276) (lf 140203773255855) (lf 140203773255855)) (node (lf 3391869) (lf 1071939182606008342) (lf 3391869) (lf 3391869)))) (node (node (node (lf 42334217707533) (lf 8043483061248158040088) (lf 909835987386449990) (lf 42334217707533)) (node (lf 65424633159703) (lf 9298086864632337252424) (lf 65424633159703) (lf 65424633159703)) (node (lf 118211661586583) (lf 141303620354118) (lf 118211661586583) (lf 118211661586583)) (node (lf 115457138711704186097745982) (lf 6272586617472006963214) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1253401) (lf 6862999529118679597084) (lf 7453376411968333201450) (lf 1253401)) (node (lf 12685058205) (lf 945832896219463692) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 74770146295816) (lf 6241820701) (lf 6241820701)) (node (lf 3359007) (lf 90170288455700) (lf 3359007) (lf 3359007))) (node (node (lf 11544101029) (lf 7600959365160463040542) (lf 9224444009022999085138) (lf 11544101029)) (node (lf 5436416071) (lf 891801246972297238) (lf 5436416071) (lf 5436416071)) (node (lf 15503777959) (lf 909801899438981128) (lf 15503777959) (lf 15503777959)) (node (lf 3375445) (lf 7453178242589612261398) (lf 3375445) (lf 3375445))) (node (node (lf 34637770743847) (lf 9297996778346138517550) (lf 34637770743847) (lf 34637770743847)) (node (lf 8781650092566125297806) (lf 1157518573862993958) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 137455330025682) (lf 747674507313201164) (lf 137455330025682) (lf 137455330025682)) (node (lf 6862873421732043227152) (lf 747682203894595610) (lf 6862873421732043227152) (lf 6862873421732043227152)))) (node (node (node (lf 43433863553039) (lf 7896026202248525037592) (lf 130852890525806) (lf 43433863553039)) (node (lf 3825541145) (lf 9298239993616737894484) (lf 3825541145) (lf 3825541145)) (node (lf 14564384969) (lf 134154512121889) (lf 14564384969) (lf 14564384969)) (node (lf 2105585) (lf 1125990076326559758) (lf 2105585) (lf 2105585))) (node (node (lf 1270064576834289691) (lf 9371783744745506291740) (lf 9224443987032766529578) (lf 1270064576834289691)) (node (lf 17114325179) (lf 1157516373229092878) (lf 17114325179) (lf 17114325179)) (node (lf 6376087583) (lf 6272586614173472079880) (lf 6376087583) (lf 6376087583)) (node (lf 3260715) (lf 765703198936973332) (lf 3260715) (lf 3260715))) (node (node (lf 1333096279248805896) (lf 9372080983420424912926) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 120410416455883) (lf 90170759266330) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925323) (lf 639588116256112652) (lf 1925323) (lf 1925323)) (node (lf 3490145) (lf 7453232285785140805654) (lf 3490145) (lf 3490145))) (node (node (lf 7010555477762724118670) (lf 9371909855430677545006) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027448465) (lf 93461844148257) (lf 14027448465) (lf 14027448465)) (node (lf 69826975031351) (lf 891789696731332620) (lf 69826975031351) (lf 69826975031351)) (node (lf 7379409277394614468624) (lf 909811792090644506) (lf 7379409277394614468624) (lf 7379409277394614468624))))) (node (node (node (node (lf 1237135) (lf 9371765723749927010320) (lf 1071941381629263898) (lf 1237135)) (node (lf 16174686383) (lf 7896134305132256542774) (lf 16174686383) (lf 16174686383)) (node (lf 1744981) (lf 1125993373518610465) (lf 1744981) (lf 1744981)) (node (lf 139105067229371) (lf 9224317869750525509644) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 82209907429036952849072136) (lf 6346391615862070296604) (lf 7453376409769309945894) (lf 82209907429036952849072136)) (node (lf 94905178124558541550600218) (lf 765700456466169864) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608357357895706) (lf 5682227753418909384712) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178765) (lf 1071934784022134798) (lf 3178765) (lf 3178765))) (node (node (lf 1302559) (lf 7379454321087469649950) (lf 1126030756914511922) (lf 1302559)) (node (lf 2105533) (lf 88521021014036) (lf 2105533) (lf 2105533)) (node (lf 761937) (lf 7748380183268449107976) (lf 761937) (lf 761937)) (node (lf 3522881) (lf 130849266090004) (lf 3522881) (lf 3522881))) (node (node (lf 102266259734699) (lf 9298086847040151207976) (lf 102266259734699) (lf 102266259734699)) (node (lf 1695823) (lf 88521021767706) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 6124994649384040972300) (lf 1957999) (lf 1957999)) (node (lf 3408249) (lf 1125982378402398230) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9740061028098951421956) (lf 9298113855443775946768) (lf 945849391242690602) (lf 9740061028098951421956)) (node (lf 134702859460773) (lf 9298276005921082507318) (lf 134702859460773) (lf 134702859460773)) (node (lf 52232641470487) (lf 17248976946) (lf 52232641470487) (lf 52232641470487)) (node (lf 1711438235534327868) (lf 5682272792713718054926) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 30238650343447) (lf 8043537106642709839900) (lf 1071947978699030566) (lf 30238650343447)) (node (lf 4094124061) (lf 1157507577001721868) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956933029675210) (lf 639585917232857096) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293463) (lf 9224317870850037137422) (lf 3293463) (lf 3293463))) (node (node (lf 8191210140627843072142) (lf 6863008537417445982238) (lf 134153707110470) (lf 8191210140627843072142)) (node (lf 1459212463857270788) (lf 137449758998548) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 2105553) (lf 1071931485487251464) (lf 2105553) (lf 2105553)) (node (lf 3260747) (lf 115456640434196) (lf 3260747) (lf 3260747))) (node (node (lf 11611234445) (lf 6863008546213539004462) (lf 11611234445) (lf 11611234445)) (node (lf 114912858300559) (lf 115459728089170) (lf 114912858300559) (lf 114912858300559)) (node (lf 9372026984762365821102) (lf 9224065668171392303116) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 3506557) (lf 1125982378402955286) (lf 3506557) (lf 3506557)))) (node (node (node (lf 9887797121271134789636) (lf 7379409281792660979736) (lf 108862657970246) (lf 9887797121271134789636)) (node (lf 855785096552431766) (lf 9298239987019668127816) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 972895731106496662) (lf 1126008766681628705) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1153061709118554302) (lf 8781343811501069385742) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 84628054252200188107194376) (lf 7600878299267658596380) (lf 891806192627138602) (lf 84628054252200188107194376)) (node (lf 4228341815) (lf 141303619878924) (lf 4228341815) (lf 4228341815)) (node (lf 14832853197) (lf 74774709698568) (lf 14832853197) (lf 14832853197)) (node (lf 3162407) (lf 909811792090447892) (lf 3162407) (lf 3162407))) (node (node (lf 30239724216359) (lf 7600977379558972555294) (lf 1126034063234121838) (lf 30239724216359)) (node (lf 12101460473106039095304) (lf 945844442500841494) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16711999657) (lf 945830696458010632) (lf 16711999657) (lf 16711999657)) (node (lf 3490133) (lf 765702106673135638) (lf 3490133) (lf 3490133))) (node (node (lf 61026049777679) (lf 9298059828740921819182) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465229) (lf 1157533967026012198) (lf 5436465229) (lf 5436465229)) (node (lf 139104933028053) (lf 8781397853597086302220) (lf 139104933028053) (lf 139104933028053)) (node (lf 5829873768000938803216) (lf 8781397861293667696666) (lf 5829873768000938803216) (lf 5829873768000938803216)))) (node (node (node (lf 1216014783430656015) (lf 7527109335172172431384) (lf 137449960325238) (lf 1216014783430656015)) (node (lf 16711622839) (lf 9372026971011221946454) (lf 16711622839) (lf 16711622839)) (node (lf 14564368537) (lf 141301337997394) (lf 14564368537) (lf 14564368537)) (node (lf 3227907) (lf 7453232281387094294542) (lf 3227907) (lf 3227907))) (node (node (lf 119857371906203) (lf 8043699236229295472668) (lf 945864778902454322) (lf 119857371906203)) (node (lf 17114325167) (lf 88520215904270) (lf 17114325167) (lf 17114325167)) (node (lf 8523604047) (lf 693629117324804104) (lf 8523604047) (lf 8523604047)) (node (lf 3457325) (lf 945847186716147732) (lf 3457325) (lf 3457325))) (node (node (lf 11879653543) (lf 9297942731852075089960) (lf 11879653543) (lf 11879653543)) (node (lf 128657491853515) (lf 765696601867165722) (lf 128657491853515) (lf 128657491853515)) (node (lf 16040943787) (lf 8781289767206029213708) (lf 16040943787) (lf 16040943787)) (node (lf 3244399) (lf 747680009434742806) (lf 3244399) (lf 3244399))) (node (node (lf 8781505959783715618958) (lf 9372026949020989390894) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027399313) (lf 891806195512819754) (lf 14027399313) (lf 14027399313)) (node (lf 1684415537855774774) (lf 134149814239244) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 7600815242275805528080) (lf 84670314594330) (lf 7600815242275805528080) (lf 7600815242275805528080))))) (node (node (node (node (lf 1630359) (lf 9371783738148436525072) (lf 765703207124287526) (lf 1630359)) (node (lf 16174686353) (lf 9298086854736732602422) (lf 16174686353) (lf 16174686353)) (node (lf 5704933397) (lf 108862456250418) (lf 5704933397) (lf 5704933397)) (node (lf 140204578660539) (lf 1126034056657453068) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 7674638256168252850312) (lf 7600770212876601507868) (lf 891803993603883046) (lf 7674638256168252850312)) (node (lf 105015911211163) (lf 909815644542287880) (lf 105015911211163) (lf 105015911211163)) (node (lf 138003542139083) (lf 630578717978099720) (lf 138003542139083) (lf 138003542139083)) (node (lf 3244303) (lf 7453376396575170412558) (lf 3244303) (lf 3244303))) (node (node (lf 52231030431771) (lf 8043537107742221467678) (lf 7748542346939895201862) (lf 52231030431771)) (node (lf 1450145) (lf 3355713556) (lf 1450145) (lf 1450145)) (node (lf 1827037) (lf 9224119709167897591816) (lf 1827037) (lf 1827037)) (node (lf 3342661) (lf 909835981346619412) (lf 3342661) (lf 3342661))) (node (node (lf 128655344124075) (lf 9298113868637915480104) (lf 128655344124075) (lf 128655344124075)) (node (lf 44535523106831) (lf 91270472278054) (lf 44535523106831) (lf 44535523106831)) (node (lf 69826438094895) (lf 7748308127873434304524) (lf 69826438094895) (lf 69826438094895)) (node (lf 3506553) (lf 9224263832052555104278) (lf 3506553) (lf 3506553)))) (node (node (node (lf 11342585993) (lf 9371927853336512643088) (lf 1125993376337838122) (lf 11342585993)) (node (lf 1499191) (lf 8043699252721969889338) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 141304022384690) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980549821) (lf 675618012786769934) (lf 16980549821) (lf 16980549821))) (node (node (lf 1252030385236410391) (lf 8043555121041219354652) (lf 1125991174495977510) (lf 1252030385236410391)) (node (lf 4094009373) (lf 747686058225090572) (lf 4094009373) (lf 4094009373)) (node (lf 9224362949183415074970) (lf 8781289765007005958152) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522841) (lf 134149949014030) (lf 3522841) (lf 3522841))) (node (node (lf 270361) (lf 8855256897381701435422) (lf 1098993771355979850) (lf 270361)) (node (lf 179226167279687) (lf 90170759233558) (lf 179226167279687) (lf 179226167279687)) (node (lf 1990887) (lf 7453376393276635529224) (lf 1990887) (lf 1990887)) (node (lf 3359055) (lf 1126030756914511892) (lf 3359055) (lf 3359055))) (node (node (lf 103915460010125) (lf 8043600166933097791534) (lf 103915460010125) (lf 103915460010125)) (node (lf 131406606491851) (lf 16375906465) (lf 131406606491851) (lf 131406606491851)) (node (lf 1657395039200723024) (lf 891802895568650252) (lf 1657395039200723024) (lf 1657395039200723024)) (node (lf 3408255) (lf 891802896508174362) (lf 3408255) (lf 3408255)))) (node (node (node (lf 112160656195725) (lf 8855193843688383250456) (lf 134153975922762) (lf 112160656195725)) (node (lf 855785096552431766) (lf 8855392031758801862734) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 5973401673) (lf 1157555959674814538) (lf 5973401673) (lf 5973401673)) (node (lf 2105473) (lf 765702106136264718) (lf 2105473) (lf 2105473))) (node (node (lf 1269787) (lf 9297978754052024352796) (lf 1098989371161919530) (lf 1269787)) (node (lf 4228309023) (lf 88520215658510) (lf 4228309023) (lf 4228309023)) (node (lf 16980353237) (lf 6272568599774962565128) (lf 16980353237) (lf 16980353237)) (node (lf 3309863) (lf 11006263316) (lf 3309863) (lf 3309863))) (node (node (lf 161631833538599) (lf 8855392005370522796062) (lf 161631833538599) (lf 161631833538599)) (node (lf 14564270217) (lf 134150485188630) (lf 14564270217) (lf 14564270217)) (node (lf 16711753897) (lf 9224443968341068857352) (lf 16711753897) (lf 16711753897)) (node (lf 3473751) (lf 945846091768283158) (lf 3473751) (lf 3473751))) (node (node (lf 131403519221927) (lf 9150512897748741242926) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436448841) (lf 1071947981584711718) (lf 5436448841) (lf 5436448841)) (node (lf 1135043461982863572) (lf 765688905822715916) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 7822122127965194256400) (lf 765696602404110362) (lf 7822122127965194256400) (lf 7822122127965194256400)))) (node (node (node (lf 11745353871) (lf 7822320290746845429784) (lf 7748398214159633039398) (lf 11745353871)) (node (lf 16711622809) (lf 725156514947497992) (lf 16711622809) (lf 16711622809)) (node (lf 51133398278219) (lf 141303217045614) (lf 51133398278219) (lf 51133398278219)) (node (lf 3293443) (lf 747675611388231694) (lf 3293443) (lf 3293443))) (node (node (lf 1286173) (lf 8043735265026314502172) (lf 1126008766681628722) (lf 1286173)) (node (lf 466993) (lf 909815644944941070) (lf 466993) (lf 466993)) (node (lf 14967070927) (lf 90169080692744) (lf 14967070927) (lf 14967070927)) (node (lf 3277107) (lf 1125991174495322132) (lf 3277107) (lf 3277107))) (node (node (lf 11879653541) (lf 7896026211044618059816) (lf 11879653541) (lf 11879653541)) (node (lf 5167996941) (lf 88521021210650) (lf 5167996941) (lf 5167996941)) (node (lf 16175161549) (lf 675616911396077580) (lf 16175161549) (lf 16175161549)) (node (lf 3375473) (lf 7453250300183650320406) (lf 3375473) (lf 3375473))) (node (node (lf 3288719401) (lf 9371765743541136310324) (lf 3288719401) (lf 3288719401)) (node (lf 185823237144659) (lf 1157536166317735978) (lf 185823237144659) (lf 185823237144659)) (node (lf 16712114393) (lf 7748524300655548481548) (lf 16712114393) (lf 16712114393)) (node (lf 9371720687753653223440) (lf 8781541976481743814682) (lf 9371720687753653223440) (lf 9371720687753653223440)))))))
set_option maxRecDepth 524288 in
private def p32859 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19e6924866f0cd630242ca81a1031a1bb433c86fd2499493e2468400a49b19bc335858d0ada32042a08c7d0cda19ac2f0822b185e492e1488226a49319bc33585710b19491e334850b0a75086610c814b030d230692382b9056a2302923c8bd058223b2922c3f106c104460a28110929f253c25c485380de01b442952438b92150a920c723067d45de0e89176a47f14942938324a47b13741ca4b1b96362c64192523b90b201ac432470f8e1e0c1a91cc6f3189e0cf24e9c1d102b5253e20784110b9a12f2496c94f00de01b4496494f929e01ac4e95231a4620c1a91bc2910451468e34787728d67468c35952358d121e624b8c98505ca25c2919c7b10de9044e0a284e500b6044a3a8c7b10ea11dbe346876f0a3948c638687bb8f7a1eea917c36f097148b63d186b2a45741ac24790628e0b1ec4382522984660c1c38287b10e1d489e20080ef244b1d1c361c78f0d852af62b6859295772af455d8324a4470864166814b038d2f265e48bcb064948862bd85428477052c166823aa43f153c2a1521d97e62fc4192521b979a2f3c19252198a92150a90bc7790ddd48561bd836aa4270dec1b4518786d2461c0c752118a9a150a06dc14701b504c60a182ed026146fe8df86d8a41f46cc3a3520d8d8e482e3b287a8a41347fc3925207a2ce1cca902c54b0a85480e2be8542a40301e436d91ff8f1e1a7a8fec57d06f1194633084f30ca119d619e87230cea1ccc1b451fb8cc219428fcc3070f0a1e1c38951f78f621e028fac7470f4b1e3c3d251f3836201723adc7bd0eb547c63bf873f8f7a1cfa8f7d18706d545de8bb91dea3db0c1c38786870dea06a28f5c6dd0d6b1de435a51e983a6075c57a51e78922471a8f2c53706460c8402c809ca3c745bc19e51e18eca1ca2342c6e108061a143a651df83a206428eec00923b746b400091d9a31a1b0a8eac6850de51a06378867f80021a0433f51cb86da461c0c8519d8d0a1b82644c6e10682313e342872a8d83046407780790d821a763d1869c985b46740af4223844615cc3378669239630b411185730cde19ac3348c4f0c521894140853f0b9216cc0e48c89233709248cd867ca3a719bc33685610ac60d340b2833d02b645be39487650dbd313e1cb8c2d044619bc336847d23a612bc1dd8c4f22de31dc8ea86750e460cf41a691d78a8a15828eac66d0cd61d142008417191217242ef516f8ae619bc336866b0cd209248ea86750df608a414086270a7e16cc0e4815f0dbe1a04394916f06794756337866d0db21c8c0ae833d02ca0d342b44c4f844615cc337866d18aa0924627867d0df619d42a285630db246c2627c66b0cd20a0431385c9189d474e11185730a5a14948e784b8a3a30cf439186750e660db28dbd1c3068130b61118573236e30b48e7c5cd239315142a151b79876088c8e791b707f614b4292847d239212e28e7c573239b19bc33491cb8a8a16c28e4c3970776308c8e3c439238b0d0420191c38e4646fe3d18744a36f088c2b9866f0cd619a418b83110c521894153853f236e16ca8d9c78f0e69088e33586690ada088c31486250b920c5c18882a716ca2f0a33ec2490451088e33e82230ada150c2e48c368cfb088c33e8c3696cb19bc33591b28cfb19f429f866b0cda177c299852d08591abe3d086ae844719f423e856d0cd619a45b2853f0c4e0a048df91c118e6088c1248c76a35b040407642238a7e19ac33685e10456088c37d86750db21c8c8d64a1b8b3e166c50d51ad82aa0c7418882592359470629f866d0cd647042018401082e177c64484390a8e313a8e0c53f0cda19ac3a586810e0208a411382490456178464451bf8cda19ac6368c7d0bbe178420b822b237546f61248439235146ee11391a7080146e63b2874aa36f064c2c751b58ef21d228d9c1b30b1d46b6337866d0cd2151c623815d02be05942b4834d067a16742cf8a3496cb19f42b691ab0b922d946394b9586de1632518c66f0cda19a451c8a310b3228725b2c15506220c7412c852d0a4a12e423e866f0cd646b45ca8c8918fa16342c7836f23662d948d4828f178606cc60751b3991219bc33485330a4a11446278439144e28b42cc8a1696cb10f400f8b64a36305940ae51af83a606328d6c249191146ae2b68542a353100c11491a78e961d9438051a583ae057a8d1c7a30df5468663f83a318a946260808009016519f62b685cd095e19ac33486270cfa46228cfc15d233b1b6433a86fb045119f623e867ca337057c8b386faa333089437d86750db205725dac24716d119f6337866b0cfa163c0d98bb48cfb0a04337866b0cfa0dec2c651978cda19ac18e831716e308e42f0467d86d61cdc33e86c50cde19b4335831d062e163c0d981b7047217845b880ed1662040456b46978f421a5a8cac66f0cd616328c9c7790dfd46461b5918f80021cd48c6c78f0ced27ee2f789fa94d717b4535518ba30a0db28c4c31706220a9a8c3c6f1230b1d9439c5183874646061b6917f868245f68b987328e371e8438d517b851e08a28bcc1a1031945de37586750db2056a4f8c66f0cd227c44f9859906d945d63788190a2e71e8c39151718f1e1bb2227c541089e10528b7c34d0ac145b60e9915f22d7057c8b4c6eb22cf1e8c36c516587460d028b1cb5d03a62d228b0c66f0cd207942d9515f83a606428aec1d302bd) (ReplayFast.packedGroup 6 0x1e6c3b5813f0a4a0c445428a811512035408480b50a3a04dc090896e94f3024c107865f0cd619a43368a7d161a224c139846b0bfa1e643cd878307d217042cb86a7027e0c8c29b852506420c440128015002600440078097026e0f440fb896f14da01c44fe4a77864614dc19080a1001e02724fbc5cb232d26c60c3890c8f6f0d0c2b0410b89a60b0c31b810b0d9b1edc3b886cc929b30ec8d48c76921b19bc33689b0915b0c7418b89f68fff1ffc48688ef01ce22b23ffc7ff129a038c5264a698a8e150a52cc54f03ed25a64b48a5905260a545f94a5998360a3c61f468f8d1e1b524b4cb7b173a0a445c148c38cde19ac2b8858e84e309c4448d1f90b851ffe07280e112d11f9e14a818e8d0f1a1c3f380510ffd1a1e026804f1185024e33786690a5a0c8c18b80930d0e045448847af8ada18a2343c66f0cd2224434387af0cd629ec16184d30cbe18da448c6690cde19b453c865f0f2e2c34448846b04e617f235dc79b0d7527de11c871c9363151c2b1496d8ae22d92421c56b0b611d5e2b585b2812719a43378093068a006c00b801900f601f44fb8a690b6e1d5c5a88b4316ba458c1d18b550afa066c02c83748eaf19a43378093161a22441a2801b0032005c3ab43458cda19bc29b83230642027c020803f0ad1024e334866f0cda0c84188884301260d140078011002a004c021896d13ee475c0fb496d8cd219bc2928311064604dc4b68b0d112201ac3ab8ae4868b19a43378843161a22441a289b114b200c453b8a8d0cde19b48eb4a8d950a2a7433786690a6e14941e88aa5075a29a253bc01700321d5c54649b18cd219bc586889110860d14344c5330a6e0d820b0c66f0cd20c84188816103de07dc2bb85b0868b19bc334866d0a4a0c8c188801f003604dc4b68547068a158453b8343017229a40368ae4812719a43378843161a224409f8049135600bc10592571362496434486a70132024c1ee806914d20d0c8fb5259841600bc334866d0cde29e4139846b027e1aec37280d5016a49640b681550ead496633786690a4a0c8c1888343003629a4542813700da25b292bc6690cde210c4d5820b161a2244017866d14f209cc235813f0092003c00880150026495c04c86a70d121aec3ab80d4a4af19a4337866d0a6e14941ee8a6907a215142b152538d761e6c35347578cde19a42998525063a0c4422c825f14ee02ec0e6468d8d1a1d5a1a2c66f0cd214dc1918321069200541a28a69013e2964421803100da2a128fbc6690cde14dc1908323013e210c29983e706c22962383c68f0e0d45860ea8be0986f1dc435e4bb58406170a5b8cbd717f2074c6254ad78cde19ac2c74aa794721d9a354c6bb0f361daa345c68b0d511d8e347876294771dfc51cc7bd0d9d28d62a285b28a2f145c3a94a258bee1bec3c6c7a30f1928561ff91a70449284e18e831104b1283e28e85fd246a1daa4ffc9fd0b3a29b24e2cc3b176a2fa24d8c66f0cda15a24c2c2ab033d2386337866d0a9221d60bd8562902f1a3c356471d8cda19ac299852d0bc2179c2e5842c8deb47dc37a4711860e1c4434487990bf91ba62bb91608dcf19bc336854902ea158a35fc2590b7309240e645958d161e12231c68f0dd10b0638d8720839b19a43368a390a6614b40e682c108c610b45124519841e0fa42e142c18cde19ac160858d0b1e19a42968323062e1464470805b02291466334866d147219bc51a866b1476197c2998323063a134c161863708ce1ebc17f827104e61a1c4c288750f0203742e1804507ca284a233c2c309a617f431b879704db1ec43d741cd8cd219bc51a81cd130a08343368a3904e2197c2998323063a09b42fe851908d6170c43a878301ba1a2401286e502dd09b6334866f146a08343368a3904e219ac160858d0b1e197c29b832306421e643ce86890d161e0c37385c302de0fa4012881700b202820e6c66f0cd60b042c7866d063a0c5c0e685cb0bc2052c11c423b8eca1c720e6c6690b2a19bc33582c10b1e0c740e6823b13fd0736334866d1472284c233866f146a0f9432f8321062209b42fe85610a9215143cc8be518fa1a243c185c3039a083c4e2881700f607da2cac2c10cd20c5c18885950ab2150c2e685b9186e283a2dcc2c10cde19ac2c78321063a2d940db8ad700862a9c00c81868b2b172c2ac85428a2f1e6c3d943e18d1e1afa160c31705820c7433685410cd62dc45e142c187c219a43378a350cd628ec32f8049038626c410482c103521bd437b86870d161e043da86370a2e170a1f0c5b90ade1504334866d0cde28d43358a3b0cbe14dc2968323062e045447084d3058618dc3d786870f02494c2ef923d0b2a28540a583e1130a495610685c2a4a70c5c18e823c8b731504336866b0bc216e49294a0f8552283a61bcc8d181e0a4461b45b9809219a43378a350cd628ec32f85330a5a2f0c0e189b104120b040d486f7085e1a2c51287b5099a18da2dbc5b90a7a16da929cb310cd20c5c2968323022a238418e8b0d10ea029411e89fe961b14cc191831d01b2004406e4aa7961a19a429b832306422a9c04f808b102d494618b831104460aaa924c5cd2491493662d83a3190119e633c866f0cd615ac2c647a188061d2600087490ef219ea36bc03b0dae1a463d08690a49319ac33486250966088a627c6e1189e0cfa376c2471859)) (q (ReplayFast.packedGroup 6 0x3152367ca0b0d9d2ade3378ab6905719bc334882b13b52ade6168a1b03992a9e589854513dd16de0e48c2c8127024c2db8af50a92151c334853f0a7a19ac1908311063a0c5c90d82230c4a12d42a28b488b6f15242db4a63942e17ac5314a738cde19b453985eb144d2a36623843d16a1282e21c844116b12816000819122e219da4e2c43b22c516de04985b70a8e14f4334853f0cd6189c312847d0a8a2714190831103e219bc29b8525063a0c5c12c82a7096a0f2400b86bf039a286c5b889f39376468463349c585022f8463f924918da30bc12491a90872006c62546bf969a2d0c4e2824b17a516de334853f0a7a19ac049862508fa189c1408321063a0c440f78aef161e088c92484b5160a2c0455385b704b22be458482492352074c54685e91461024e2a280930a92302460d8c150c8a1afa367cc7708762da2323c61323ea100a2acc53f09621052049c6470a8a1b3c190831d0622024c2a781f104b2156400d89ef86220c7412c8b0915de2c3c57c85b98c8a16e22acc54f0a7a14cc2928b13161a323c1de85ed06f2005c25884548127152436785450c8e0c5c18882a9064207c455b89ef063a0964049855918760a445058a048ab314cc29286450bda15644f9409386220c7412c83210a8a07c418b82a90c8e1b3c1b18afd03a619145778bd317e60734148824b01262d0c1b78ae9825203f255bcb13161a14cc292831d0622096464785ed08a212c455b49ef9612320418e831104b2005c63f85330a4a11644f746478a92191a379c6f30c261c2c3d5464786420c442a281f115d20c5c15686cf06c60c7412c896916f6024c5058afd0c8e2f845e98645039a092c00b8b42a2c70d045ffc0010e461e8c3394bf38a7a4652505c53d0cde19ac33489d1139e181c5ca89c88c8f0c4418e82590a7a19bc3358afd03a630bc1248b951419024e188831d04b219a45028afd0c8e2f84322809314852816337866d0cd2271c4e889cd139626dc2f5859918fd191e188831d04b219bc32f8afd03a6072c6178249039a282c502864707b617048f883ae96f72fb45868b7a95d30c5c18882ad0a8a19a41908b13161207d45748549052a2bbc58791e90c8a27425c1c7a324812d364e28249049e2d325bdcc8f233630fa367c6cf15ea15142a4854716911afe60a832106220c7418b921b0d7e48725a4cc1506420c4418e8317243630245ff85370a6614945fc83c90746005c5a4845904be093c2208a168d9f1b3c58085490a8a317c5ed81d306420c440f88c670a8e2dc62998525063a0c4400b845904be17b25aac60723952c3664081d317d91b3e2a486ce95cb19142d34a61a49a30fc62d85330a4a11645b68a078882092c50b45ed8cda19a42f649ef98962d7461784410522092c503482b94ca166c53046cf8a8a20ac33686690a6e14cc2928321063a0c440f88ae50a8e0f2400b845904be2c345aa85ed8d9e17b42f585e9137917b6334866d0d9e07342f689ee96ab0c74188801704be46844e289ba961b0c74188801704be1494299845915fa2dc4334831706220aa458681d3012619145e9829114852c365f08c2f16ba09241488441140d1dd63d1877495fb31fc0e98be895cb19b433485370a4a32045f68c8f03a6151c1e48c5b249a277c4f185eb0bd22b86644815e90570c841888b13154e2c2458781f50c8a20ac546c669151a278a55bc53f0a66149420a80fd02521162559c4310681283633581cd1412181c506407b8c1a182c03d49f38cd201ec4f9860b13a124c62cc880900da24c2553c5370a4a16dc1e74aa5a3de063a049c59f0b3a024a54ecb91052a3202546c3a30a8e2bf2415d1e90a922bba402c805105601c43f84a898c8a30522dbc53d0a6e14942db854b079520864968820950b0464540c0790002463434f45b78cde19a419083110b6e16c42a681ee94fb199c92a4a798b4a27ee1b491850ef527ae280865c9383141c22846cf938227ec4f546cba2d2062a352c3f9043e027a17ec1250d9e1ef435286cb012a0bf40864a6d87e2135c29d4a5d8cce170252dc5dd09be190208ac145022927fe161863493fb143c17c865c92df11bc28283ed0a751e0e2b585ba8ec704ec1eb80710e5f147455381268dab048c24a87630da91af600091d901d11aa628e86a901a51ab6627815c83c7078c0cf46ab8d5a1c643974559896211420b0c78902131dc4355407b8cd619a43368a7d0126197c5868893027e09cc23585fd0f321e6c35387830212012403d8345108a083c1f485c10132165c018802f14b626b42ac896f14da058435e496f8a6e14941a183d080f70424024866b0cd219b453e8b0d112609cc32f846b0bfa1e643cd87830d4e04fc04980690242211403d807d13fa29b410183db0b3a1702090c20f07d20252084c66b0cd219b453e8b0d112609cc32f846b0bfa1e643cd86a7027e024c19185330a5a0c5c08a891314ee211410783e914f20424034801b012a025c026803114ba491452d4109812619a43358a77108a083c32f866d14fa2c34449827308d617f43cc879b0f060fa42e085970a6e149419083110212048400f801d07a207dc4ff46bd8b3a27f2090c12101162b840688ae482432acc0688ab6821319a43358a77108a29e404983e9062e14b41918115122619b453e8b0d112609cc32f846b0bfa1e7c3b886bd0f32) (ReplayFast.packedGroup 6 0x15660498542868b315462d8c23137a2e1a191c70b0d450ab63b286a084cf11041a040938a8e152404989690559024e133809300d214f429b852506420c442a283d103ee067c19189dd13de27dc92843238a7a024c0348311064215140fb819f0a4a14dc1e882670a7e0c8c3e089f7054a16e42ac8345026e03cc06584148ab3024c0348311064207dc2ac81650cd619a44ad8be918ce323c4f189e102b6181c370836d0e161cea1a2c311063a09644e383410e521d9436f8311063a09640498069064207dc4ef855902ca19bc3368669068a20c441685eb143605745f04345812601a41a247c186220c7412c853d012601a4190854503ee067c292853707a249445eb8be90f82271c8bf495d927a01b4409495b97d2075c63f483192ba01ac418482d92b601ac41649c78cda19a44e38a6b0399271e2f485ef143915662a4855912d2151c156496984ce14fc29e866b0cd20c5c18886270c4a12cc15342ad812615145ce85250a6e01a41e88321062207bc133853d0cd619a418e831705520ab44fb89dd13c627844e3860914c6323a156c31706220aa40498545173a149429b806907a20c840f7866f0cda19a44b489c7139627344e882ad0b3217ac53042ad81262e744f7815f0db21e8c37582ad18b60eb464042ad96ca0c5c18882ad14ca2a7414a83ad170d2d965fc83ad181129965ce8321062201a40f7866f0cd2272c4e88599032230222acc5490ab119de33b80008ab3024c0348321062228bc2ac49db93b62b823afc7410f0e1d7a2acc5470ab22fa453285590a7a067c133809300d219bc336866b0cd214dc292924924a215141e889f713ba278c4f0856918aa323c633834d0c0e4742532c55917d2156404981d714c3151463f45598a8e156404980690a6e149418e831114c215141e889ef14c709644ef4a618ab214f40cf8267012601a429b8525063a0c4412c92510a8a0f444ef89dd13ef12c41bc49df937619b433489e30bd6277a2acc53d033e099c2ac8be516ca27da3e0c53f0a7a19ac334831706220aac31287c108fa0db45ed455986220c7412c866d0cde15a41a685470a8a0a0413380930a7a49240eb92510b7230bc124855908620cfc50bc7230f461bec33e4559839a099c2928537012601a41e8866d0ab2277450b89db8bd228723e0c2670a7e14f43358669095e18923c8c7790f211e9e3bc87a684cf151c1334799896a088a133c54904cd17ee5318a6484cf024c034866d0cd2197c29b85330a4a0c8418e831108a209642a283d103ee29845ce85ed18aa2fa461d8c7718fe0eb44ed89bb13c6277c21984350482091413385fb0c0a1e64326879b0f812986049806906220c842a281f70a4a14dc1e8831d04b214cc228853d0cd619a40cf828116e216e441589f3172228341d681d70bda278c4f08c3b14c231da5b8c53d012601a418883210a8a07dc0cf82a516e249444f7482b80d20c4419081f70a4a14dc1e8853308a216e44f983ad1055283662d8a0d191d2e465cc8be896e314fc29e866b0cd21894152847d24a22f5c5c88be893df2f5c1d68be093bb2dc44f78c4a84cf19ac0498c1503a2278433689df0cd2278c32f83170622323c3048607138e477c4ee82ad01e21bac46387a30db246941338466973b2e740e881d718112e768b08bce97332f5c21c8bdc9723471c5ee4b7b868245cc3754b7187520eb46214b13902601ac49e4a2f8a8a07da506c43918f127be1d28c5e812715242a380928e6b27bc5894271941a01ec33581cd141a18245174093812614fc29e866b0cd209c431382a504462bbc334853f0a7a19ac31382a504462f4c5eb862508fa0a045f485450e6a12bc5ee843915fa46a239acbe117a62f5c5ed83a306da1cd43c786fd15fa08a25b4c59b0b322b825acd1e302bd2be657c8340951b2a3439247778f1e1dda5a4cb49249a31aa5a8c48d169b463c1b64b49991e31e45ce8c6b161f123c8e34b0586760cda553c6450c251b3e249836c84e32a9c049866f0cd614cc292831d062209642a285b904e211444f980170d7e1b3c0e68a2b144e2c1432285990b362b845f64b0586220c7412c81cd0b7214cc292845113e6323c5f48c3b18ee2c140e6853d0cde19ac0e4859b033e28cc1408a618c0e47024f9c311063a09643358c8117c231fc6178c6d049210e40e68a2b0c12181c8d442718b720c4418e82590a6e14cc2928271039227cc00b84590d7e15640e683c9156e2c343228a6118d52c36188831d04b21afc0e6866b19022f8461782e514562c163048c2c956f0c4418e82590d7e07343358c8f18fe2fa461d8c6707462adc3048a1e93e709c40e48311063a09644f98b0515fa14fc336866b039a19145f68c3f02be1b643d186fb044a08ac2f08c8c960b25fc57ec0170d7d16e6188831d04b2312c62d8c5517ae16e46114af98e4a2bd63228a8d8f1e1ddc2d34a7782be28a633f86de92ff323c5f48c3b12fe2e624f9cc8117c231fc6178b91137b09244bfc293185909c6188831d04b214fc29e85370a66149419083170336067c155801708b21afc2ac8415079203cc078808714ee003c0d8818704e225fc1728c4a92ff14dc29283c9039a19bc5188a1b0bd227ca172cc7f08822d72138c1cd0cde19b4335865f1456285c4de8a29144e24f446d897f07b60b94101813b058609c2505c6cf151a))) (q (q (ReplayFast.packedGroup 6 0x5ce11a817302a1253611280a907fd24c61fa809e85470a8c1924853800a19fa418c00719b520b621c843d1eb520ae1b6920f0ed51ef60e4818c8f63022c00186770d3201523d1c28f0c511e6e1478799844e063c3c7c22b0f0f06840a947798ae6152c921476385c61d8a3b9c345067d1dc65c186728edb190c2f8476b891e100a3b4c3a506810bf609e82fc8dab04ec36a47678b3e24c2233c66308cd1d962cb88308ec319a44fe410b827a042a3aec85324751d4e33189fe8e5b199c5da45fd8cca17f2086c13d02191936330864c8c9f198432746338cc618ca04cc141013102560a080948b7f199c2df45c38cce170a06bc13f01ad034e09f80d281ab04fc06a46378cc618da318c6630c6118d633186348e171dc439646d38ee21b4a341c70b0d051c0e38587028d931c2c36446b98e161ae234dc70b0d351a5638586948d8f1d9436346b78eca1ada3a0c7870e811bde3c386f68e971e6c3ae473d8f361d4a391c7b10ec11c663d8873c8d8b1de436246b18ef21ac234cc78f0d311a4e3d186928a3b1dcc28e47178eda147238ac76b0a391c4e3b4851c8e1b1d9c28e43078e2a0c1a338c713060d000633880008d071a0c00046738ce6000237fc66d0cde024c2b041238276048a092c13b0249025e0a08096824f04ec09346f987ca29f2374c66913d51b963358a5a8243050409045198cce146210cc27904311b861f8923c81430524050409f8292027a04ec1490139043e0a2810e826f050c09b40dd828e037206cc14701b11976334865c8c0719b43014133828604ca09ac1430269196e334865a8cb319a432c46578cd2195a32ac6690ca9190633586408d4b0524352411385a6044a32fc79b0dc918a611483cd031d17ee183851d23461c5a2f4c70d060d16e618387190e2d0f4e1148191079b485c37f42e586da09c69078402844710e424691c483f3075c0ea907a83e70f4c29183cc83b307cc18681f88107088c04989cd11c209c42dc822304e214dc2928321062e0c440ec857d01060f440fb89f71309020e0ec857d0446024c0418379105a088c0ec82e5010615f44fb831706220aac0cf81c915fa0c4418e8259039a28c44bf85e90bf616645394083862207642be8223062e18a425882ab010518a60ec857d06ee024c337866d0a66158400792448107020c0cf45c18392067a172c27117c21924049866f0cda15842b1834d02ca1ab400b82e483b315c429b82710a4a0f24111809306420c440ec81f70e6a27742e08629105a09c429b852507920c4418e81d904b21cd44ee865e8c530c4418e82590cd619a431486490cbe10c41a087230f461ccc3708c6712b6278c4f8860713c11b8604989df03ae2f9436cc5cb0a85197e04985fb17d2256c8e946498db22f82314c66b039a287c3038a188b830c4418e82590e95076629b82710a4a0f240c48533002e11643148c5f18fe3204188831d04b22f8436c81cd0c9201a432f80170bf62c34172839914e6080c2e081d90efe1ef437c462986220c7412c8017156e1afc2fd81cd07461914635422391c214cc2928451105615ec1388537063a0c4412c86291896308c62a8bd70492088c0e686e1079217ec51885990bd229ca314c82b0af60c4418e82590a66149422882710a6e1ba431483d106f21e645f08be915de0eb42fd4629802e1ba44158311063a0964299852508a209c43378a0b0d7e0734513862908fa1e645f08be917ba16648e346298af619ac33486290c4a0a942e4822317c91ba6415857b0622181413880930cde19b419089c70dd20a940cf81f70ac2158c00b834d02ca282c35f86ac90572384138882b0b711e161f4851d0eda1e1c3c28518905720ac470c0930cde19b429b85330ac223841b0482b8a4a09c44a6853308a227cc39a882b075a2e440eb86a2929b0064299852508a209c4337831d062227cc12c894d17da30fc6478a0d049207345b48a26929b09c4299852508a227cc00b8311063a0964299852508a219ac35f8a0b039a28ac32286090c0e25323a5cbed187e323c124874a939b15ec4de49c78a6e09c429283c9012614cc18e831117c22fa45ed8bed074615ec12c85fb08a226f62e685428bf7271c33686690bf51ce6309920b0e7125a62b881b7033920c64ee83a3160120b620585428f830eb48e2467b8cf600023a5c1cd190219bc33685370a4a0f246358a1b249a276a374c22316911b66617824918fd1a7e0458076868b45cc37d4271868a14dc33480930cde15dc2d885250b6607a41e583970dd219b41388aef17ae1b642588561069a0cf4392878f0d3e2b5c0e4819301fa1ca608b80788db3024c374827117ae19a43378577068a16c41cb866b17ba2e441a087230f461bec3a2840307fe11f420b86d9054a18a236ccbd3012619b43358bed00f6089c11585e70b9e150a138c3450a6e19a4049866f0aee16c429285b303d20f2c0e483970dd20c7418882590dc21a8c62a8c5b184609240af86df0db21d943d1874b0df61ca42588271050230b2394c249039a19b43358c470cfa01ec30484030bd228da370c66b0cd20a943cc86288d47024c8e94345812619a433785770b6607a42d881c9072e1ba4336834515de2f5c5ba8561069a0cf4392878f0d3e01e408c8b4300221a221a2c0930cd219bc2bb85b3039216c41cb91d304460d12350c4910801) (ReplayFast.packedGroup 6 0x23b20c5c9eb03151bce5cc82288dcf1f0c52e46bf95fa1ad405f46a3914602dc4264689896603da33cc89712520394492466f80da01ac203466d8af60a940ce466b852a0642334c441049e1ab2324c34d067908662bd82188c8f292c070890a8be30a441e945ed891e10022acd1b5080114de32286468a6712c41bb43cf94ca01e2190c3a50ce90c460d8814e812719142f8408384922b82022c083008a0724049866f0cda14dc29983210622158c2b083cf11c20d840f881850ab20e5c5d086a3176114b64299174879f020c1e786e71775020e2b880830cde19ac29b852d118616342f5c1b707291566049866f0cd2210a292c2a512d110ae0b28c46881315ac2a1440794c20da21e7c045012619bc3348321062207c40f7856b078e16c2041c083079d0d6e3798190810715bc02283210622101c8e6840901060d6a204c56f080e473402283210622006c01081f6880f101c02283210622475c1dd83bd03e9101e4b688ac879f15bc049866f0cd2101c60783cf18fa16c41dd91d6880f25b45e143cf8b2e0114190831103120d6e0fa807b803207c2022c0450ade01ea06dc1d702b5011606d8093008a0c762b88542839b15c40db819a808b01142b6807b81b61562022c07b179601ec34480db0126150c2b68c1b039a14cc37f890d0dce061459d801f008a2fb45098aad16da1afc0e980d110c5073603d80db0eae024c8d58c8080f71a2401081cd0eae01ec5ce8b0900361a2203dc757039a30243448c7f063a01ec0c886eb003e459c5ae89dd14622f8218ec757039a302418e867906f6317c1b587370f4e184c1488c2e863b1d5c0e68c090eae317c3448407003e0d6c3ab8c7f0cda19ac18e831113f217ac1e7440798fe19b4335831d0622181c4fc85eb003e0f3e4e189dd04bd0d6e304867903220dec8f74349a30a0daa18bc26d0e25073630283170e3a073218bc605062e0c441548349178e07343358c3b18ce0a441e7835b16aa273a1e7c1d30dce2fa21a4c645039b1a241a48a13039a007c35f434980421a2210cc2a5033d036e324866f0cd615042c7858d0d121d5c29b85330a4a0c74188801b003e005401091e5026e036c10c85cd04b61afc39a81cd0ece101c20489bb079e0dbc1a4840e8813073400f8533063a005406d801b0a4a0c4409b80210cde075c50d859b16860d242f68a26880f0c4418e825b0d7e07342e6866f080e10242158b1303ae166c5a185ed90e602e449f442b839a19ac4e189bf0bda181c64742198d12008400a801b04321924337866b0a82163c049866d0a6614b421589d913621edc4e849b186420c744e581b31361276610c8c73083e2cc24e8c66f0cd227a44f2859913b10d6e337866906b627424e5c321063a0c5c18891e915de486a38eca8918350d6e2cc89ca843319ac33785410b1e1a24049866d004224342b0835b04321c725ddc0930cde19b4190831d121a15841ad8021030d1926337866b0a82163c0d08757012619246178bbb18fa25b49218c0923a632024eec6e7177519263ab868900421922138c48d04e11d96514815c8d131d943ab91d7189623845f089dd161219b433780930ac2003c34449dd810627748fa51f9874619d28fbc0030d0547d65ce86a295df07540e98aee8ecb19b433780930ac615848eb80830d12061400791f523d21d945d851f58cde024c33685610ac62384344818517411a5634a872a8ecb19b433780930ac60c8418e81550d46061c00787648f8716543e151e38ada490a8ecc56f071e0dd28ebc56f0106024c337866d0cd614dc2998321062e15842c7858d0ac60d841c78185038d474e14886288eaf024c33786690ead47462b783748b5f16bc32e427d82821c5c38a868b0d76025c17f80d6808b011413e80dca3831734259841297ff2ffc19e51a3869a15928d0c5f90be9465e1d18368a32b074c515518d829e05440d0822b079928ae1478a2a8d371a6c39d517f8d02063a8b0c10100ae1a6433b4c8d80de025a63cc417082131de2188c6d89662d22635c24b045127ae0d089ea971b19ec36280ea95a30b341088324959b2b44566832497172e345c5832498b709241124c558d0206325f2c44117c9311e115815098871e4436e4c3f86a232da611d2350bf930560d0814e97f310e419f4bf3a462193a5f2c24f13992f760c1823502a12f5e21e8bd697b71bc4380879a94c3298439d4bd7849627325e9c00719f52f3e8ea877c976b001c33b4b99a32619ea5c8c007001a33225c3c62b0c4e0bcc374427784ee180a1e6c18f04c30f34113425d84c20c2c12e4b83851e19f25bac00d1dbd2dc623e92148dab13bc36a4b69849e092471f4b6588fa10c45a444a78936129c29d4b498b9a1052586c0d1160319cc349803895fb001433d4ad787460da43998ab7a2e6459254ec36d14e7483c2004a6b8c0615a2415c48f1055299615686f094c71d241ff4a61a3aa063252dc1d5031928de00d801f1c7128c6127815e945709241e9427184e20daa50ec47d06d9286623e8ae88e131b4c3844a0d8492057a505c1d102bd1d063a0871693ff0a0457449fd84da1e024f9c0090cfd27c623e836a93df07440c649eb82ca053a4f1c3a522fe0da24efc33f13b7470c1ff49cd81a200144e3c0c30d6a19ea4c2c67f0e0208924bfc68312b71cec1b442a3800a1a0a14ec29d0545)) (q (ReplayFast.packedGroup 6 0x7bc2a681f48d9b083c52e460b8286251452684fb05ce0434523820f07d2182c09286d10b2a170a305c143128a0c7c187806900da01ac52089c90b5a07d2086c14511ce182c4d985870b12292c51f84d305860134086460b828a239c0a180f90c160afc02585851496134c086c6370d9a04322bfc11f023a050c0a280f90faa1b942a1857f0b02182c4d947d58286051407c8b9b0f9f0a445bf46e58286051407c8a4d148e150c2b7856b17122e3c2cd85992395047e0a1814501f2047c5bf466f8ade4722304c56b23910bf632285f6823f050c0a280f917360474148811f05fa063c8b88b17001219da17ec2910286051407c8ab905fa070c5b746078ade0f761c7837685fb2ae40a48143028a26d445e892500ce13ec17384c906f60e3c5c491870cde0f7417e411f8286051407c8b9b052204740d0811f103a2ae208fc143028a03e430581a1023e01240258b6f11de181c476881f1712182420985dd02a5182e0d08149028a019c55c804f0096238a08fc143028a03e418d8315063e0c3c2a085cb16fe2e2c148848d1712047c1bb8609861e0c5418d831f171614d40a2852f071e2ae4025842d162e107c472411f8286051407c8b9723a6092c1248b3d003a2dca08ec143028a03e45cd811f16fe05240a1814501f2051c14887cf0fb60474406411f862a050c0a280f917360524304860b028e1b945bf82910f9e1f6c08f88188c13050c0a280f91736052418a81470fc21f5440d883f0c1220f440786e5023e20ca407c14702921f540a287e1028603e408e880e903f14e42978363072920760a2814900b9182e40e860b0c0e207a40ec81d0c1a21124edc185029d25964ed8340929310e404148eb874a1b9e0e8840682430ea40ea8406823f029c58b411d814a2c5a08dc6e70c9d040e2a4922081a7046c1f4820f0bf60c1c0818107021230dc090811901a5046e107811f023a046c1838109186e25923a5c143128a051417382df0ffe282429a8527061e498413b44438e2a1d2c2214855828605144a480e311d51bfe0a181450dfd21260a18145028e2124071885492cb048408080d292132424070896492cf0384269896690b7050c0a2814710b6038442752678286051430686090c8d252e0a181450c0e1bfe37f894aa4cb107c774526383aa1692930c6591386197228ec45f09e2147292fc57d06e9497602d8ba08143086c050525b8aee07a40cf5259859a08e21e7c3cf0321495e1bb83eb06f149562b685c90c7218aa929c3a91699143e2878658a4a327dc258924d8a8210525d8c1e703ba0c924e8c571176124361f585cd121a17345a489d10825492620f84008e1315d41bc429785b20a5c3848124a48b05d42b252418292051402f523d8a9a07942da407b8292050c18f830f00f6021a91dc43d235148d6066801f08a148c621c843b16cd487621d82472351485e1a681650acd485618d8315063e0c3c56684b11571482e5c28351151d47d65fb8351152d47be18d8315063e0c3c20f8acc96370c5418d831f061e2c6a8f4c1490a5e0e3c031454f8a6a149c2a78458a3cb05240a38165005e011c53f51d786360c5418f830f1575473618d830f04b147163498672a2eb150416682d10b253b4e0e181528cd30d443344c8f82522ba4640c0f509b6045263fc5630aca11e413d85d30c0531f61d2916288b7494c04b445788b6148422b4c7380d60b8c09344cb87c6132c38a413182620bb409a844d0a0610520dfc1c103760c920dcc1b9037e0c92633c3bd06e9317e31c8626989715242b24c478aea0f0c1ba4c3b8d2200ea617c43b07fd306e1f784ff07a1303e1c781c300c1302603b91ff0e4a0cf25f6cbed18120ea41d690f49813440c1d290f897db3a5c74883a31d252fa60ba827b02a12f0e0d88bc297c306cc2c84bcb830a2f1e0d9814e9787066c0ce896f04252d762be82f705de067a179c50b05e50c460d98592842706c41888b5d0426054a54ec48d15392ec60ce819b029e054c5b682c51761084e1628212977715dc0cd4bb185d6084e10983249743139408a4b9d86f6014a5b6c15304f2053a0c0c18102a12d760d8831104f2054a364c6c90e752d560a782cd02a12d0e0ba814e967715c40d7819c8b5f142c2d74b3181a200f2172c48d05c92c4e2578b489613067c163819a95df15dc2a685ba95a30ea41b6429b836a0a6c0ce4aad89ae0e52544c41f1dbd018e0db896900c60b2407881108a13142409b49f98aee07942a68a8913f20bb400e813693f315dc4fc4a898a1a143c2dd4a6d8afa0672532c1750a92159a530c0131515289e21d91c494370aa407a4a138b1e164416884e30c8127e60f2819e93d3142409949dd818a0d044ecc6b90e55274623689cf8a0a14ea4e5c2470ec9270e2b9847b8a8a490a0b5c4630b7209140b542f385e6196206ec47b04fe037210fc21f0141036623d80d8937f12bc1bb49b183ca07324b7c19b05d606724b6c5c50a8a24fc17b85b0927f1514494c5c50b69243626b84dd08252386032805f0436027a461c56b072622b62e28590808b011456844a7808a129a14ec0450539228e0228a6c90c701144b7453b808a14ea192c04506490ac614882951da50abe157830905612136167823c8f6f06b40cd47678c4a189c25a82a68eaf11f439ac39706f11c768dc84008c8f191c4b346ff81c6) (ReplayFast.packedGroup 6 0x38c4a2814501f216bc92a811d0ffe0b9c04887d5028e21f4139846b0292206c332813901a626cc103871081a70264071813901f2050c4a28149103602940a3887d01221f543328273028a16bc92a811d0ffe0b9c23580d3148e13ec2c385890c8e28fc269863707c60c5a071c0a5012202643ea80f910b611ac13980e308ce191a071c0f9013204e404887d5014a0adc42d82730292050c07087f3028a16bc92a811d0ffe0b6c07181070cca16142c389590cf2019c026820715b619c414a86f7034d038e332820f07d22242052c09101321f5433285af24aa03e40a48143027205140a388e70fc2213c452846b04e604743ff84fb014a0ad415c82b3117e242c468858b0bba23dc47f8c23099502960718143028a026445280f90b5e495408e87ff09f6239c16c80910faa051c427827308d605243f0866502720394103820f014a22fc08386470b1218cc47b826d07c6134438940e58cca04e438840e38286051407c85af24aa026408e87ff11ce229416c80910faa051c427827308d6199409c828724ce1c44052c14502921f8447380f9040e083c45f8587020d02662d7925501f2149c0a18145061e0264052860d1065029607c809901ca050c0a3814501ce211c04888a904e611ac33281490fae16bc92a852702720c3c052889d07c613142fe879d0f3e16543b7851909da229c3ff85c50cb502960a18147028a211c454827308d617f40a2814902861f5c3cb879d04da165408288ab0b0a14644534099812203e40a4814510922154235827301321f6c05280e311c617f43cb879d04da165428c88e90b0a1bfc082c4c70c61038e0a18145113613bc0a487db109209cc235866502720f8c2628a0e814b050c0a28099113613bc0a487db01f22124048885504e611ac3328139090e029447183e3141d029607c84870286051404c889b09de05243ed8849012221542358665027202943cb879f04da1dbc1f488e90b0a162437f88c10c6d029607c884901222154139846b0bf9026607c884901222154139846b0cca05240a1813901c613243f680990dfe0294249848b020a25042c28785128d04161f1804d0e261c641c240a5828605243f685af24aa03e40a285fd0f3a165428c89470b0a161c03389410cf2013c56d409981f22124048885504e611ac23340918b5e495407c8143028a026408288490462038c08e87ff0122252c0528943014e2cda052c1430bb624cc0528b368123050c0a280f924aa041411880e3023a1ffc276866102921fb426488490272175c2ec894312661194053826b012108c607c8105109249540a48143027205143ed889b023a13bc3ff86610462175c2ec88e5119e130c232826b0152024659b849309222c9c212856f07ba1d643a88ab107c21c4c04880d68463050c0a2889b05ce13bc0a487db1092051c37f894b098e18c43d687b50f76165432785970a3223a42ae855b103e22c2082d25501f205240a18145028e039407387d7108e04743ff860d09da0b6c08288ab057218cc3d687b50f76165432785970a32229c2ae855b103e2252082c143028e051442385d70bb2228444c80a9166d02662d7925501f2149c0a48143028a0c3c04c885b020a041c33386590ffe0b6c40c87e1041e1464118878b0f0209b43a582b90566157c48548198cce03e442d8149028604e407082b70fe6083c28c878b0f0216e4136826b126a176432389670c6d1d2e09c81450c6616e4485826b0abf176446842318286051407c9255023a1ffc45282d910b604e414392670526175c2ec88ff11a209ac054870f0e0a08c2082c0990b5e495408241078286051448380e112c504160a1814501f2149c18786590ffe216c0a481470b8a15742ad8047020a20640178035104904160a18145116e038448f40998b5e495407c8143028a04743ff8099107a291a04cc143128a051407c85af24aa04743ff84fb0cc21d2c0a4881b028e21f44738139041e0fa428c87890f16042408289870abe28f401884690132041c3b74105805e09bc04c81050b7120f60a4881b028e21f42e2855d0ab6261c40fc047005e20665558aa90c8a2a8a3eac0f90faa2922323c0f90286051432345af8b5e322c18a852f0c8203e42938143028a0c3c61982931032165c2e2881f129620ce32c87fe903f05240a288e71036292c52382c309a618dc10783e913fa297240ccc8b01f2149c0a18145061e196c63d87ff0c8a32122d7c5af177d18b624787a08b5f03e46198c85063614d4301856d061e18b429f88190b8a158c0ba85ae90330c6c29a86030c5a14fc2b68527062a0c3c32e87af103205d42b18587047a053240ccc33190a03e418d830f0b5f09645f182490b5e0a3c3e78c0c8c5b15b4293830f0c5906660d981988c5b18b48e4865c901f4624406c6af00011f560a18145121116be07c8143028a282449b80e311a504362d787ae81f3050c0a280f9021a49545c947cf83660672372c37f06d504360a1814501f204345bc8571033a06cc5b7460b8cb215fe2b585c51469047e1e18708821b04740868143028a03e45c9411d8a4e0c3c32c410d823a050c0a280f91736051c08f857f0a7e15045bf8b970522251443e8a4d021a0b9c27d8645148e2e3c1f486cd0b661dfc0e48a39024602dc1e9457f8286051407c8b9b0312047408f857f0f9e182a368c31f061e)))) (q (q (q (ReplayFast.packedGroup 6 0x1234924529b8c8a0d6a93cc2a3091a49e294cc1a122fd4a5e469819c8bcb18e42f25295973219f2949cb991705468e0b291a2a52306dc4b48607071e18642c9528f83a23aca946ced301ca4666115816523314a2e140867ca5130a4c5da5287851e2ed238ec32f0e3930ce2608bc31d0117962f285e10a3a30ca942c43d049619ec3d086b5232603140738c6aa50706dc1c78590a503092c21e84c0a4ff002c341527d8cfe1dea2f3c63f0bcd2856125843d142949ee2c885bd0b4949e63a69248907f20fc92451a594524692912d225235926ce31c89b324a949de31c85e4a4eb09248d25273801a1a0a8d8d1b102a149c62bc9242961310f458483fea4df072415f4b09848e2c22468c48d05fa2344201526d81a2030a935c365066d2bbe33f86df0e022bba934c47d24a9230e0db88c2a4cf05d40a84a77848e074c53b44d989b2163292ec0070cfd48fe08c80ee94e7123c539855ea47b0ddc048838b0a752ed612386f291cb2ed433d87a10d86464c472522783aa06428fdc3b3077214ec1c584a106ed47a612388b6a36f10c43d051a982ca03928b6c2910de539562cf8612916f0a4445b475b8eb61112718c48f169924ce14889329b071234642c749249131fe0e98291140912fe187852f062a0aac25f4c55871612841434c37891a494a619c475085930be14a91de92c7092c4b14c238ae626f25e1c11914bb297433d4b8f89220a4c471c11911c619ea584c7450e9a459c3818aef82ba10ac62d4aab801619fa52ec6b501891b0614986c0926b11f449a4a4d8f220bf2525c57906f129268b881a10f39291e0ea8a048f3719ec33f879a948b10f431b8c6a948315cc9214a3fa3f6049c347c68f0f8d28260e9867f0dbe1bc45044a3d845228d60e4828104d5289635089678e8e259c3a64a0f83a628260c689eb02b528060d8815293fb172483949d18af6067a4e7c295127d2726249836a937f093c0ae49b58af6490a3cdd1930de21e6a4d9c62513630bbc32e4987978606c440e496d846e054a4b3d1710e061e6a4b1cf51048e3f6a4a3c62f128d25661478293207d252e2bc89bc928f08ac2f24945a2e22ed24a1c28f048e45b24a0c24714ed24fe340915e926b0dec14349338d02477a498c247130916de0e685b712d124960058dc2923f11f4076490d82320a3c1e74679872219e2485c1d51509242625a8606920f25a46de4825904a08a23dec1a10f7923fe247836d241e492247bc0ff016523b625a837691d31b7c0ae47e18cfe1f82473c1d518a9239607780bd0451238e36280ee91a7066c2dbc2810b6d23468dc8792919f0a3c8af465b86f2196c1bb48c18232489a45fc2472349132e36f8701099522f614990d8916f074c61648b184960bf2455c3a5169922a61d29180914b0a440c8489b83d2073244cc73d0849225639d919690fb002c6e0485b8016216a40dc1191035216e0068d8290ab1b348e18c2e8fdb19fc14787ec909f3d841e18e389093002c6dd42d385a60672423c00b001a3652422c41f1e1520fe23e8376907b05b4231878a90671a7403a482581de1b1c380481f8882092c4ee481b8882031240cc00d1db51ffe1d681d502320f3a3f9c4b506f11fb6378818e8fc31bc44f747dba3fe01e23cfc2470f3d1f561a080c500e2057a3cfc0c50d6a48b439387450a1d017604d805c8f3b0a3c0c747978e561d3428746ad84921ab23c2c35106791d4e1258a248e230dec388475188761dc23a5c48f07c10d0621d83408e33074c62a47118342022403046ff883e3c8a37bc43b236e30ba366c43b067d139621c83408223017403084e50221114e192923f0a6a114a33cc3930a750e261c4853b07660dd232dc3b90711191e02e893100c90fbe1c783ef23b10e3616782cd071a0c4c16782cd013e0172295c46d085d0fbe27f89b107de14ac1e84641859a0b145364637a34e0ffa1c6c06507ea01721c4c389071918ce1a8833e88cf119c75a461786f2495c4e746158a3e148421745fd8a0604ca2eece551cae0e8c72945d78822175c20a45d985ea04da2ebc4d5085d17060f28b08838b07140de832487df13fc4d8806307de0f422d7c1a1050229b22c2c48f051e46ea2afc48f06d5156e14a915e8a3b135426e8376876b0ed41c4837488931124208450f86821d5c20144ef895e0ae4486837889db123c8c844d18c86184a265c2290993057c263c2810b811306149849123510e361c6853a897f12ec048448b895e181a243c3bb23b111ae1cb91d888cf107c71843e98876298a1f1d1e90c0d0f863a4840082d7098c0b543dd8cce1e121c2c53f18fd084e1ec851c840f0bac10942038a8a081a04ac20f0129038e10180e28217198c08541998ae2066217cc57724790b9e0d989d0857f15ac49f42bd8ad625b214dc57b05350ae62bc89be856f079457742b589a61d4a143c57d06ed09fe169925c84e70be4287421f87f2087a06cc27f01b109ae2be819e846311f42188414840f17142b141ef846e05320b0c3ad03ae2b8204ac3e9012a058436641a78982147c25f413988820cfa08ec7770db5041e10881ee820b0b2c30b864081f304fc135870e81cb070c0a740e38b3a2972069c527061e151432e40a58c2a047204cc4d30c6d02462d78099014a038c04882bf057a0b0c4d98a01149617742c58a45065e28fa048c0990286) (ReplayFast.packedGroup 6 0x9451ec9cb085624c2494c247098306cc26048a38dbe1c0451e815e804b055495980248ec713e43b143dd82820f722e0c56f252113be0028b30894315e427743b58aee1702071c3db01c502062ba83b4804b009404088a30aea006c25048a3803612842a583bb1282072449444a194ee25040e88e688103009404085790aea400a040cbab175e00940c484a1233224c45da89cb19520acc144841f24510096250802506c6020496380c525f2152c1dd837906ea11f451a8fbb1746228a97cc01b146a397c32d9038a45305a40b39228a55703f417a81f68cb7075c4a04389871212ac32d4081818a02d47df90330046020495592ed87864b860f482bea557416412380b507f6414c22b825d20ae10f432292ab1459020625a87f3054a020407e51b788620d341a544a18942408c00a8cfa8943031451a84a1002a33ac67e8bb514ee0a446838d0d07761fca250cd012066003c2508e62914712ac45191b70695228e1ac88a2a5ab01e495ac47d255b0a04942c11701f94a0623e80fca333398c81984a183a225021c4c65b09420e2275cc1d31d71400e82c91e920a532a6341874d0802408c23e8a7725c20de2619c247179706cc5e1c1532332053a5c7c2470b6d1bb60e886ec91cb17242b6921e91a707244e842c7858e0a9a460c6390c4913062be88d314d9031695980c50982002c0068007066a0ccc5398f1f1182151c8f180c50982001c19a833314e6003478f92f900424c02460ce0d20be03940c28d4c8983230401088c10982239406284ed255a44948938293247523962a491e2918313044608547171e26d44724b8f971e13b63a5832f09d92e3e0628b8f21524a048554b8f818a4a145da82932291230626080c5250a400a260c0c5250a4c12062d2b3018a13045c7800d000e0cd400c8bc3262a008479388c119712f0e0108d44971f031401080c5171e4c5400c8bcb22762f0c7534bcb816a1244149923b25692e3e062802125a9121e0ba80e4818b4acc2608b8f001600340038335195203142438bcb0a8e4bb49808b0926212f2e650928d1a2503162be80c51a022a6c1734b8f971e2f2c97e4b8fa6064c1c2a3801b136a28d45c7843d049630ca5c7d0bf171e39fa983ca35250a427a981d2d5003628d485d8bc31cf94b569429136890f326467e8d0119f6121c4a18d06995332a468d8d09251b091c9464a359452091c5da8a3502bd130600984c08f474c5482a44c189824c0c0c28151029e06843d1800b001a0cd400a92d516123bca3d1c22b12620054984907b04961e8a97ed28525f94c0e260802526060cd400a931326154c0e01284c1260e2f2e5e588e5a50a23925e5d285261113065e593030a92005490184c10b924152981c57d004a4c0c0058335018a13049488dbea6074c6c981854726394c0e811930320ad4c762be9243002a130298dd28520e54c6612387a2a62f0a3c8ef5307a60e415296bc247087619ec3d092d717694c562a49270a62729141479032a62349c477f52ed800e003400a8cd691cb4bb4842828f11ca42a424788e3003639fa472c28f0a8e23942489271217d239647292fea5db4a1c98892ed082e24c45da822b052649dc8795311a50e151c988927121e54c4694384910526238c00d8e8ca61f131c635530d872e0afa981c24b0cfe1b7c380930302bd400e84f80df2006105c4988bb504560a4c93b913a818b006c00a930d087a092c52283ff05021d14135922d22ce07240628119146232ca986cd0b130e32aa976d28725d94c2e84f905721ae351c123828f18294c2684f928721ad4c1e00a8d08a60b45143a5841f1e814c0e51a8c6aa603124414986a124761d343818229048e4bfe00a8d1ca5fb42ec94390f0898302d42609058a5f706140a852f9801a3cc2460c2930922230255ec63915794bde3a692e4a5eb092450552f38b8a1582978c17b0ac94bbe21c8f64a5db1d2c87052eb8af6261a2d4c58d0b5218922f2c5790bc94ba60d992e78c72163a2f2c5c90bc94b9623e9248830308d40c052e3887240f2970c3c320a54b7e057811725bb033c0664c5b98b646c433e51a3a2e6459c19e91a302b5186e1bc861b0b6149de2e4927691db15e447647f38af21fca96dc1b30cd94ace95c843b2566298a96cc24f14154b5e35a80e701894b5670280e520ad4b4e21c863707fe1d143a691670e0646c462d52d18bea0d342fc8566a59f17442c752cd839617ea365c13d0d9546c6115822123611b2e09f80ae8c6f10e431b867c83171b2c11582270df61bf48b391710316056a365c15102a605940d086cb02b54b2e0c28d32a59315c483e52c78ae215bc81a52c58ae2407a961c5710ade433a8d3d1a7249146a68d48df8a58336f48ec90428c1f1984331860ea57f12341d18a26a57b0f0c15f52bb88fa181a95cc335065a215229bc4390a6d4ade0068c84982b18a44a3c18518291e9e8c987a7044e251c30852b59f3a238c75243ef87de181a260d057105a092c260523b849648ea5e1c24b087a2f0a959c32b0ea14ac621c8a62a55f061407252ad8922123c89352ab96ba195a801d0030e9644925cac9b30c722e52954c6390b19234621e88d0a54f0dfc53952838ae24a0a952c41f0e9506d62b881b50532067210ec21d013d4a8e1bd8336a543141c32a51fb8ade47ea94fc2a30e99234612788d0a53b)) (q (ReplayFast.packedGroup 6 0x20064dd880100da24aa535c629125b0a0407a47d38a8e1f4c310c7ef0fa6149c0a181450a5e03dc25b862123551fbe0a18145062a0c3c3448a1a8fa70c3c29383150a5e0a9c04884bd09721d9e2e691aa8e33149c0a18145062a14bc18782a9012203d425e461d88fa2b422f5cb67168209245a545d786360c5418f830f03aa075c90d41c7863e0c540e38565830e4902217c3a307522bea1a1c5270a5e12f45d141958a4e050c0a2852f01ee03d415284b6830f010c0d98343173e06540c3831b062a0c7c1878011167e0e3c55d800b146a2e9a1a1c013030f010c0ca81b30342061c1b786e7174e2a441bd8007063605240a18315063e0c3c55d87b115d6006400b8087173e2cfc0e48940832b010c0c9c5390a5e17aa0c3c04323fa050c0a2809101ee06540c981b30b120d0c00d8019002e0f0c18f831b030e14e429a8361072e149c2b2842f0a7e2e5422c841506360c5418f830f175a2dbc5e28bc923ce2eda1a1d1fd0b0602440a1814501ee47f429a8527063614e418f831d0bae26d430e83428baf0c5418782aa868716cc30183d100420d0c0c385668b07149c29c85470a8a0f42217c535063614e43f74347806a1f4a0a5c143028a0c54187836f01a7024407b82a680871b9c2978539072a0c5418f85830b161624021814b038e068429a830f068e05940ba880301a60d841a1801b020e0afc33f86df181a2f8c9858c7a81a714d418d80d30c061582069c52f0a720e5429f854701a610bc18a830f0ece1c62217c5350a5e10bc4018413095e175c2588431125a1a0c33f872b0de247d419f8c4c868f14d418d8539068e1fbe2a3836114d50d1e0a883850a85052e18f8315038e068429a8539029605443f78361070a0d1c2a1414b829648f42f28718a47b1b642e58bb98aae17823f7c30f0a4e49840a18145062a0c7c0a885650ad214fc2a485470a8a176c40181f1247a0aa438c80f508222ee42188017125a1fbc341867f0e561b7c37891f5067e2fdc5078bd4a3eb47d43ce920aa47b149c18a830f172a189c3f982a6925b24b45f847198a6a149c0a18145062a14e4297830f055248f407a84ba80871b9c18a831f0b12162c2c181c706f605240a38bb30e321a0c38f8043082e0cdc1a6932e808705240a38043265f06140234043808605441c285430aaa177a5dcc5cb0a6a149c22c84108e331b9c18f8315038e16240d08718976700340058ab08e33004c6068b2f17c6003497d8185070a182438c8c7a8dcf070c3734ba381220c5418782a8925b2dfc61e88218d021f9a401c007001a2a1a3f7c5390a4e0f4429a83610292050c6248aa3160e0d444968821100601c43f748218292050c41046e78dce0e3c5d946e783420dec29385390a5e0d8c1ca81c3036e160c2c486e700422e8c5d6801917722bac1e583a5080e07242a685b491d711f414080908c43149c0a181450a5e12e425b862101e91b9e297853906c60e542c48583036e070c0d0837b061e4cbc999810711d60e5c5cf8ba30dce2baa475c5b50a962e7c5d18aeb11d62eb2999c52f0a720d8c1ca81b7038606840a481432666003c04381c917462a444a2c94503194cce1bd85390a5e0d8c1ca81c3036e4cbc1e3839706f6003c5488bad26630d4433a532f86c6149c0a481430a720c7c18781f1265e021c00d83c8a65f06845dccba317720484575492f925e312457d812117ed24be18d8143062a0c7c18781472656301c90d8af3168e0ea40eb89e310ca02e4497532ba6562c1c576932d83a60e8c203532b874a048420381d117bd4ca61538090a64f276419f427788f209da992ce771cf60e8c73a451b852a0a447de451587d6125e1ca84e30b1d0d5e1b284c50e261c8c24b430386760d5a17dc33b0761046e28d830305f614542cc811aa64717142a28564a6430fcc1ca417d82fa053a98fc80d0d954c7621e83fea637107c365469b86d61a6c029531388524a42988c0090ce5098614782610f394c2e0e9815a89ab18e42b692550c4e140426a84b8a61313e418386d302451ab621c86ac82ef077c0bb8162a45748ac7e58fc3091a3f02915d22b0926124482d5307905a10ec82b4c338a3a30ca188c57106214c162be819aa6073d84837844120a54c0639992fd8eea2b92169c2d301e94be67e486451f894aae77d841f215d1f1e0b892aa8bd30acc2f447078e0e1f1a955c1ab029d17a613485e8a523172c2095229844a1bec8b981388b0305d42c0814ca333034400280b0a00703fc07a4d818a7e14f41bb8413082a1374619c46d0c2d2e6692b924706f12cc65cc822696130a4c843421184224aaa494c1d31d051a7e0e881d7218d0ab68ff869e804b15bc80182ad004a4ae4005833516122cc2394c29123750ab6801928d055a400c494802500360eec003800b048e031400a8c9d1922325c0e887f3185a0a4465642ada0064a34012800b000e400c062800d055a1ca495c8ca08e53400c06280250016003400382ad1866091c0078729233236048f481d32572381c61688ed096a1fcc14083eb01fa14341e851999c0235dc21d8797233a282a394cde11bce35b421d8160855b006c619928d048e36446c08015193a32448f481d3141632b461686df096a1fcc14082ad01fa0e5c3945003804a4ae40128ca9801a3b8400a8b9082b305640d0816502992cc69468e04804b) (ReplayFast.packedGroup 6 0x31443f7815d0e0200a433f47efa61e28c23b5c85316491a160138a8b02861a140a4801915262a64123876b08fa12bc54f801b15361fbc04383972302009c545844115511fbe00c8a93039207a40af8aa30dbe0e8c8c5476b804e2a2c00c8a931532091c3428091050208a437d917322ce1dac00d8a9a8ed705240a1815f0392021c1cb8ab316911a160138a8b00322a4c2bd831b061e051c550868501220a04152825715322a3c12382290e061dac54f801b153610ec3cb476b84521c048dc848f0ed6209405c88708d0b11f455080191526009c545857b00362a6c3428281243a2a62342c0271516006c54d843b00322a4c23e819f03921fbc342815e8fdf009c545824f15511f668e2803a8f3b000c0028149028a2ac48f98b18804f1e74013801f183e004454c83511642001421887708f3b0c6c0a1830f028e1e723e9cc4f02bd1e86514815a8b07160c2a146e792ee265c03889228c471a0433543c98292050c0a283c9100a188c4d7804b1189188e035806f12ad18661a8877081a7034c8ef45d7896212d431041938a5e14e408183950146050c0a280f50e3218643118592820705240a2881d0dce017a013c011004d010e18a830f095e02443f782a6804f007400b87d3003e009c5ea81030286051418a830f028e010c8e680cd032619bc2e6840b012203dc155419395f62f542938149028614e418f830f189207dc1e881d71001010e00f802717aa040c54d8b25000a19fc3808985008608ac05181531759040e01382490bad010e11482810ffa0242013c0270022040c3e98143028a14e418f830f028e007400b87a1019a10c420588570a7a15140fb80430e321f640cd819311c1010e00b87d302060044013801d028e050c3d080cd0862102c42b85830a8a14f40a28315063e0c3c258837505561ff43ec80430c8d21ae0e88a2a90af150c2b7831d0e31009e01387670fa5200e0518066804f1f4c08184b3095e0c6c0a48143028a0c5429c830f028e15242a28259019a004421880170fb204444708193004d040e3e98149028a0c5418f830f0122201c15382ab0b9a2d242bd8431002e004408192210b0615148fe81f70336064c02f87d990ae200c8b183510fb1215e19f872b17661a0a081c7d30b9a040a403c143028a03da3fec7d30a4e0c6c0a181450a5e0c7c187814704b2033420580f50ffa12f49018a2f04d51ff618f830f244228bc4e84623862a0c3c31182a88f3b1e7406647fb8bf229921b3d17d06cd1f6654183ad15451f4e29a85270286051c91a87a186360c3c3cec01d04b11bbe23e87a08da3107c1ff4621897e050c0a28315061e286a25fc527097d175e00f8c50879305240a183c90bae188402887eb00e21fea310c149028605143ec80710fad175e0a18145009e01b402688968793175c02683c88baf05240a287fd00a21f722d5ca7f06a22b1a217c143028e10bc4358857017a2202217c42f142202e449c442f817602dc4a840a38146006401343cb8752075457241c78876110463a4027838e009a0f8c5cd0a9246aa0e3c01d0145009e0518021061e0c6c12d8719034214d42938539063e0f2c22c85ab039207d43688573137a07c40138ae316a62d1c5ab83a5031a48c45bd40278146004c0138c2515322bdc61c83a50882001c8b14027838e028c00981a1004e2aa44a28c12804f004c0a48143028e092c2208a07085e21bc409895d0ce6009c54141f18a6a149c22c830f0636096c0a48143183e2bec6288bf718822d3c622824b087a25740f845ab861e0c6c12d81c70146114e0ba854902c510be8b9878d0bea17e419f834d14c907c6314818d05021bc40489185143900b6123824f187100a60a48147005a00a43e6410793de034e8b48a0a8147041c00b81a101462f345a08bd101a62dcc147879d0dde464c6358be681a72d045e88bcd028605145f3824b14d5028e3e980d3169e028c5c28bf703424c6460f40a38fa6034c5a78bf703420c6c0a28315063e0c3c0a38c1f04ae1fbc1238453188a3144314843d050221bc46d809108fa028c3d040d3820e10bc0f88143028a034c40380f50bae050c0a280f5050211f40d08149154a063c1bd86f1230a0db42b58397010e24ac2c685ab0c4124ae18a830f0c320aa2403c0d303e2149c2978343097219262b991ce81a7050c0a28315061e034a2ebcb470fde0a0423e8c03243a2fc2217c1070fa605240a18c41002e10bc0e48087072e003c54f8b53164e0a8c395826718c910be0838bfd22f21bc45938853001e2a7a051c0a316490f260a18145118e01ac44f41078fa6149c29c83cb061e041c15f81f18fa6071c0d08527063605240a283150a720c7c18783c903e201ec0e185d717fa301c90d8af3158610bc0eb88c7100e013449745d7838e070c29385390fa60f2403d831f061e07c40d08149028a24ac54885d718922f7c5838ad3074a074432445d795220c7c18781f10292051421785d715da2abc0e98649918e013440345d7863e0c3c0f88149028a051c2eb818d118e219440386eb009a45cc8b38abf158e056c32491e49257149c29c83c912563172548d32b15f60484624492f863e0c3c0f885270a720f2418d8149062a051c5fe8c0724362fdc579842f125e075c190801110ca201c0188a96925705140a38c4117b22bfc1d681d70fc2231c43280a3164d))) (q (q (ReplayFast.packedGroup 6 0x23542a7825e8097015c08c804b03660132308c057164e2bfc08080e9823203a447582568b072bac02b8143028a046444e81011635012e0a48143028a160c44e804b0fe1160e0a48143028a014402787d6880b03bc0518abd07c6318493f873b01be0c5418786290dc90f8e0a481450b061014051861100ce2b240a4814500ce037c18a830f0c5e2abc31483e28c5f037c02b8315061e238c314c47d265110162c180570292051431791f30cfe1c042028ac48b0703bc14086290c221a140a481450b06475c02b867322ce05240a291f3157e06640e48a3115b11a1630880290af60a0404885270a5e037c25c85cd08fa05240a2868523e62b24557925324222b4a342c6110c5f05240a2858323ad18a60a4814503120a3c0518067158918860068ab08c2305240a28803158517ae246919080f7497c03d43e38292050c3418a050e7607241b68397010d01360a48143028a249c44b804d0fd50d0e2b5920484af04645c640ef8286051412b892d04ae0d0c077802d00ae3094593800d0cfe1c046358c6481df095c403847d01de0f8c95b8b2087c7015c91d92b7166503be0778257032a201c06f83e30b5b015c6149215001612f633f870118d631d21a1c343097a00340818ab0897b03bc1a184bd0b5a1bcc56245ad829205142c144bd81de05240a284bd0b0706dc03344bd80ae2b141258ad88687095c005837f2322050c0a2847d01ed0cc63228a2c855b0ab433b4257861e0c5415580ef0a4e14bc04884bd04d6072492f839700ae05240a3825716fe0cc40058a8515ee006400d8bd1183e2ffc3d0834d06a205940238a98866305240a2805f15890ace00d8af684af0c3c18a82ab01de149c2978091097a09ac0e48a6d24be0e5c2be847d097e015c013831b0662172c15985ad0bd6095c1f18ab90b062afc1498343048e0ccc50145eb8b96149c29c801903ca487c1e845ad8392149c29c831f061e002c1a192030b5a29641e8434380ae00644a081b3173d0ace02b925f072e2e6c1f18adb00162a141594331861e0c5415580ef0a4e14bc04884bd24be0cc41a1458380ae2ae43608aae86870f8c56a433180ae0c3c18a82ab0a4e14bc04884bd04d607241cb800b1726322c542829316162ed400c8be285672c4400c894117d503be3108315061e0aa40a1814501ea03ba0e3c37f232103be18a830f055205240a282b3068603bc02f8ac281df071c0778103157103be0a4814501de017c56d40ef80ae02440a4814501de068403383310e0210166358ad8866311f402b86c724ba48fc53f800f155d03be02b809108fa051c3f386290de21b1c07780b7017a19fc43b887b0662101443c434382062b12159c315061e0aa4048847d056630f45f88b7f00160a548ed8b208567024423e805706360c5418f830f056630645bc800b0526238c5da8af30032486a159c343012211f40e382b31736002c2c1862f0c22175e33f87a88b07002c94c856f0b250ace1a18049012215bc2c181a105661f9c55586f08b07071c048847d0b2618bc2c180490565160e3088aab0f51159614787fe8567071c23e88471736476c59b41c7851e0a445cd4057804e071c5a9805706f605240a2837f156a159403341c7804e071c3428ae2838f009c2eb8ab500ae0dec15983970f3a2d84293853900d2160c5a783d10cde172c0e391628b0701a402b837b004e175c55a856f05660eec2c1802716b6015c5b085270292051418785cb0b922d9c32e862116d6191434381b3167d175e02b837b2481015e01385d716a615bc0138103156a1a1457187ef0f621e742eb8b53167e298433d8001162a46d434b85eb00ae061c0808b3d005a0ddc9728b568fdf009c3f78b5b0d0a2b8c0818ab50f3a068459f867f0dbe20040138b67168e20145a092f5169520160138b610a9a478c36c862090032eec0f285ea8ffb07945dd45eb804e2d2c5a085eb17851fbe013868515c61fbc0e481d503ae2d1c5a0819b0342009c0818ab50f6229823f7c02702062ad43428ae30fde2d3c0138103156a1e740108b410bd646923f7c79d004e05240a383ad0cfe1a0c33b86df0e5647fc19e8077069a022c545804702ca056c0bd8b408d0b0064013801b169e040c55a86850f3b009c0048b148d0b003c33f86df004e2d040a4814315161c641cb808703921a1238cc35117fd1a162f5815e8baf1a142eb836301462072342c0270d0a175c1b180a316c214e4297856d0c720e542c946858bae0d8c38c464b8a8e26d22ebc0270bae2dac325836b0e7649cc58a464b804e11f424988071679175e0138b3f004e2d8431c83630292051429c852f23e60e5418842b3804e0dfc8e88b5281c3050c0a285d701ed00b60a18145096203da014c00f00361a140148019004e14d429384590f3a1b7c38087930fde03840168bd104962f9a070c7ef0af618140a1801906360c3c013825f00d206240a287fd0502067c92d81c902be2f445f38bdf088217dc112893d11b6192c15980e1052d1ff618d830f004e097c3fe822918711ff60a48147088231ac409886f17a200bc0ae47ef803215ec0138b6716821fbc0af81c9033e4a2c5a547ef803217aa3cec79d0d0917ae01385ea8f3b1e7433f41c7804e48c40e38b568ed7009c59e8441172d00a634280290ed61b7a014c027169e00645ea8c1f048e0c6c18782570af6) (ReplayFast.packedGroup 6 0x32e06580fc8c230a9492d453b872e1fca25bc4af08251286001867a87ef099c22087270f2222c21f3c4f30a7501061fb8041013d08061f3820085f70f6417d4469827e133c05386a887631be4019883c85bf13ec038859f147d038e071807105c61282093c3db0b3a038c8f883b081ab0b7c27c8126806300c4132846901a911be15582af05d6066a22dc2f70cb10d5e6d483571b6d0e261248984860b15ac31e8388860311bc05242cb8596028a13ec501096d035e13e8301060a116c06b45ad80160f822d5c6a70d161aec38b830101a9026616180988b0713dc1ec876e862f04f426983170569049616c8124840301ac10080968a9f13e4397413785da04da29dc5ef0c990bee27882fa8a730b1417580a28a6b1714421410d8fe6086425a82a5021914be1d181d32395149e21c87c0897f001c0058c98832f0c4c184819d032e15dc0fb44bd8ea631aa253c48d05222a74200874722e21e9472a819087db11e41f680a4894328ec09344558492335a217c293051e34ba206c28909f60a3c14881230d1e1932205c28f05224072202d26520cd0f261eb8365075d0e262e2858c86df0d5c6fd828f1b6d0d5e14a82911b550c9627483fd08ba226438a431f89d60f5c1ab431b86260c6411e431582324802154c0f705920aa2169c29905a50c3e37d874512990b9e1d4930106d90b9680982911fe10ace1a88854853b0e94172425f88fa103a12bcc8902b5081e16280a2804f009c61941c5804e2e620dfc0270c2d06e60138d808327009c1c44187804e19e20a5c02723f5052601384a0828f009c0e24145804e06e20a1c027037d041601382e68207009c5d840ef804e081a022c027008903a601384a681c3009c14e40b7804e218a056c027248d0296013853a8147009c19240a1946246fc1ff409180b2028203dc3a517fd017e21c89e280af19fc3808c6a80970e941b440438b9a1032016c48d06d500a68c29196804f00a40c3804b004e050c0a280f5050203dc021802d01be151c048881d0b59010e021856f0095010e021807b0096009c01680570286051407a828100be12f4048c0570286051401380f708fa4adc9598b2480f7040c5d9405f8096009c0168057183e4acc61440438096009c01481870286051407b80f501c20dbc0cd801b0052061c18f830f004207dc2e2858f014a16c2013c04b00520c54187805f0ade151c0218543004e1734155809106de102c1a540278086017c2a3804b0ade006c0148187004e14d4293831b063e0c3c03d80a30c06115453292f3069607dc0cd814a81472efc03dc05f0a8e012c2b79243097d010e025805f0a8e15bc00d804300f62c2a021c34d009600a41c78bb306f6028c02f86830e3e0cdc2a3856f008602b408091ef0db22b52056c04b00be151c2b7807b165d028e02f8547009615bc5c9807b8a86490c2e584be80bf00a40c3807b00be053a033c0d115fa1ac4056405f80f6012c014838f00be2b1c0b2817500ce314203dc05f1759019e02b8bd51556093c474405f809600a41c78057030e05240a38bb30d0619cc395916700be276c033834d008e05940bd8bc5137e2e7a033c05702722f1202fc05f00ce012c014838f176614e429a836100ae009c293831b02860514187814708b201ec1a88a871552040422080430d462a0c46d801904bd01ee02b802706360c3c12d842e80cf015c0258029071e2ecc341872b00ce16ac09c8ad880cf012c014838f0052061c18d8315063e0c3c4ed8aba80bf012c014838f170a017c3b58013009600a41c78ab90016015c0a4814716e61dc41a6804702ca272c5bf405f9572002c5c2920b0ed61dc2026c1050b1d012e014852f0a72040c1ca404380ae19ec36280e8805300a40058149028a017c310402981de015c18a830f009623b40338029009a01ec02182a7012211f412b810100ae2c840628b2a8087010c077407b805203bc02588ed16f201ec2578091050223b4051407b81de012c476831b062a0c7c1878b8b0d061d3403d86d1162d028e94c83c880f7015c21e8b96809b03bc02588ed00ae0c6c18a831f061e0134573801b188e01ec15c8b85072e27145c5404d81de012c2bc82b906ea0e5c0268b0300363114341872b067a0d4405b404d80ae03141598057009a10f421d8c50809b012c07785790dde0dda014c0ef009623b402b828724be00a423e84af072e01345818ae7018a2bda026c057009a1a0c3a6830f062a0c6c18f8b8b24922c5a033c0ef0096040c18d8315063e0c3c341874d00ce11f42578acd24922ac2033c57906ed01364718a850502234a025c149028a012c02681931572019c0db80a2832703bc0c9804d01de05240a280a300ce2af456a43e3845626120cac22b1661013602580ef009a0dfc5c4819301462af46304193828605143448194809b012c077804d0052028c0c983c9957a2e4a0c9c029028605140c980f6816f003c550404d81de012c02686830e7602dc0518abd181a31841b4836b072e11f41e48091039202e61408a04816f015c077804b0cfe1c04341873b016e02e4048828116fe31ac5cb40b993e22e2205bc143028a02da026c143028a2b9c02680b7854a03d2026c0a3157a2c2a025c0ef00ae009c18d8143028a0c3c0a383e30cee1b0c20280290c220dfc2c1804b15be040444e884b161602e405b89b511ea)) (q (ReplayFast.packedGroup 6 0x38ba132c82910722054405833b02ae167484d4095841a04ec3c4870b0efe1cfc1ed8095028f279c4f689d708ba00cc181409587b6167403783af012a0d8c32941418c561404313413b87b6170a093c55723c5046e2e486090a3d02b61f58689015a178a018c5c90c72177c2ff856d0b1a49dc3f782cd04f6181408d854314d218242a4855504b2147c09d86270bc61efc078875d09fa0f541fa8459016a049c06382ed014607ec0188141133e26b44c7898311722184330846104ca265c27b84688283203404c88b480631ecc3da86bb0b2a170c4c6885f0ff200c44c0413b8c0a1d843e885071382029422c91c107aa0fd405a8113024f049c288813b0f0209b4318899709f2248a09dc13b09f21fdc28c8994827724843968914824f049c45989890fee26544c8899709a611841ee41278276049c4d4897701c6248a09dc91b12ea038c4ce41278276203440187ad08c228e448b897318e61fd208dc5c90c72177c2b6811b0aaa150a08dc2a70b9218e493b856d0bbe09ec625932304b216343f7860505d21f241ea83f502361f4409d8127132624744c5899b134a13e44094127824e13c427a8918824f050440789971352263c4bb86e70676049a0a0c97d123625d44c88801133904ee09d81410fd1046e3e483d5028e4c8c17485c90c7249dc2b685df04f6312c12c858d0fde181431387bf01e20b7408d84f30b361f1433185dd0bde22bc4bd84c312f917762ee89a08237264c4d3898b133626944d1811b09ee204e23088028f934c8c31c856d0b1a147c2e492770bbe09ec3f7880507291f164d685ef1305051e99186390ada163428f85c924ee177c13d87ef0bc649544d982ef0a46051a28fc56d0b92147a174c6390ada16342e4876108221f2212ccb8705d209623dfc2eb0089194e0248394854f172431c85df0bfe15b42c692770fde0b341c3838b0fe6029425485e324aa47f432982a68da722140538a528c9b1f8c053883487630ad40538a6e81e303c4089420f841e0ec22cdc64d133625f448d80bd0b3519362ee864d0f7e1f1413686d3101a26944c189230dce265c05e80d48bbb269c4d68999135622ec22e866307b60c5a2cdc9a1123625d416f899087cb04f4444888b10ca21b444382c30b3607fc1f2452f8bba4c940808d771ae635c42978d6c80d7227c3ee806b118d203e22e88028987118418b432589860c92406c4cd0c61200e33184cd100512e626b84b9100f148c1ca4805859a070c11c48038e2609b4318451f8a3e135c4d94801817a038a3e8c2f70089051e0a383948763098c0ab83b08f9315b431c85c90c4e178c26b850301e612e23aec4d709fa0292103c5e324aa194c10340718eba1f443e480710f951fc626b84ff245d1fbe2b686390b1e17243b5c5df0aa2478a1f2c2630ed5082610483e50b851fae24792528faf489c0ea92fd0dd51f0624892250d4100fe072803f181d1ede1a883a317fd03be4b480ef03991c1e003800b19ba365c9578f5480cf001403344e1896214cc1b9854107720ecc2098415026e11b427080a487e309240ae41618882093c0b0436187e211e41b046518ade37c2284c60d0b4d01fe152821901fa01fc17a850884a33b2c20f8fa8817717bc17082650176194438382508ca317bc328479d91b223f42f7890285bf0b8c16f479183fe00bc646476b8cc22fca279c4f109e6266216ec97105c20b744bc43478ed60d1c411476b806600bc43f475383a6075c71e472f86360532394c84521cd194617086508e2f141c2f146f38af20dc2377cd2b0d37151c8f145e38b9215b446045358a8a14d21c8c1c307222af2235c5530b1d0ae629f85e2814310f405040eb8ade27da060c4b10c0d01d637980c117f6050409d846b01d60ae457880750d3a1ccc193836885730ae40078a9488d719cc8b9833d01d70ae454a80c117f60e940078af081831bcc0758b4508d610c409f813b018111ae0758b450de611ac1cb871722c511ae37c8c0124a22c4c3978b7685731bcc09f814106a22c02075c0eb1582004454a835108d61bba075c00b027a050409d82b908621a6c5bb867b0002458c3628697072e03ac029847d06f60dfc1b98bfa8d371a6c20b87528d371be4600869b2522302a15cc6f918021d4c20b82b916ee1a6c20742b997de002c09e814105722fec000837f0e511d4e00587528d37002c37c8c01027a050423e84b117f60dfc34d4753a63e2c72397cc170e5e2fba15cc6f9180204f40a0872f0002305c34b8b9d05711cbe09e813b05261af2394c69700a51c5e2208c108e2b10e41ff46f98de62c74406931a818319cc91680c08de7003458e46ef827e050400380390d2b1a543c246d1891a1ca2363c333066a29ca178c45305d20bc407a46c18a720bd407a46a985220f3222acb9108aa121c351459187ea1642352c56b23b20e3c0e18c0f07861a942c84455801a001c66586a31722001c00681c3199e11545e14679874a19e2353c17f029d1a8e006800b000e324a184c25b061208f2183c00d000e334a15dc08b106619ca102c20505760c1a31ac5310a520e5228bc6350a2e1092347c5710f6d1a2627f83eb01491a1e23c86028d0b00244074679866618f61968674868b099c1a28c6a859303f407b82c9174118be52d8629875a48e2310c3a906fe0da209bc0f7026e03ea30bcc7720c5) (q (ReplayFast.packedGroup 6 0x81e05a9306824f14fc09341ff8ada4ba208dc56d023507ee05a896283b715e490241bd8a9249120d6c5cd096d05de17083e682db15c45f041478a8a4bca09ec54902ed04d600c89f882631be4600407580ea2fd2093c5750c35046e2e489b28227076c347410b8a8617442c64109801a2c32079c6d702b503c623880a481c7076410a896f03ed00be31c802e81bb0a3c50240d98a0a141c2d840d787f2164206ac24904963dca056c4eb015903261d683a31cc902ee1e187f280b313c402c40ad879213143a040a79f2609247d940999e9209247a84097882e008a04acfe108723f92048ca390bd101c60118f4080df0034775406d81d22d22035c41f1e05016622f833b07b200c63ad870c805f0bdc17586268047008c2e486390ed5008e93b87ef0b9218e42ef827b0ada18142c685ff023602b409380310a8629a430485490aaa0964017862b0c4e05043b087d10dd2029402c82d507aa008c4e0845907f6470405a811301e201bc09e806d014e02ec0388091012e0ad417f82630f6a01ac3e64091812a2174447809110d101b62678099012a0324212874f0eaa28e42ca8a7d12d628cc06a806d10810326289846112aa295c07189d68133133c09e809705860ad413185170f5a144c2308a39102224e463989b88047172431c92770ada177c13d85430a92182412c858d023617fc01786270fde02b43e880590ec2155453481270176021c02380cd0045025e33182c3056a1ed43dc85950b7229f40ff820b1011024627c80e2805f172431c92770bbe09ec3f7802f05de042a035c68b0b2a025c53e8033110500be06492770b9218e42ef827b0fde01ac402856d0b1a17fc08d80ad00b2150c2a4860904b2155409380310bc602ec01783d501b20292017c27f04f61efc3028091041a29f406b878b0f0201a4231826d013201c4137816f068e00d4017880d1051036625483948123024410581ff0c9a1f2a05dc0d90022037204cc50305da03cc09a40918262024408488ca8123098c0ab8091120a23ec48888510b3e02ea048c0990f66197c0b68347014e2234447888709e20242098c8731442029c46e40c9a4ee172431c85df04f61fbc03588050ada163413f85ff023602b402c85430a92182412c855514d2049c01880c70bc611f43ae84fd07aa0e1c228845923820324085c14324b104264f280a710cd02661d88099111d035e333810914fa04f43c4878104da026404a81bd0da607ec05384cf0b06224a064c0b50f7e0a0430282d505420bb406480f101ae01be0de82b50f5a1ed451c859514fa01ba078c10b028e23cc3f2890f119a083c46f40d7810e029c038852f10b20f9427d888a818f141c4d8406b8b9218242b6806b018e178c28389b2818f01ac2e486390bbe49dc13d87ef059a15b42c685ff023602b43df80590a86152430482590aaa29a409380310c0a1d7427e861f01e20f54228845907f6470405a80d7026202540de84cf035a031c0fd84250eb21d5440b859514fa21044fa8791111d07ee2328461110906b604381ac837b294c5378a23106e083c4f341ad827a133c0d6820d02761e24346842508c2275c1538828835b25ac52b884113ea29ec171806d08c219842a74131816a134c15a87ad0f661ed451c873d0b2a04c453e806f084a144c230882713aa31cc4a9406f94be257c510806f106904c617680a3035a0b1a06bc0b5037a031c1768131014601a40fd810911f6243c48888f10fc6240442884f708c200cc26680d68213170c3bf87890f021eec084826d04362034103809484371f7c1a38096840f244c46f82e109ee166432741bd810e042c0a380950fca243c15388cc828f18c44068511120223e446480e31141042e3d687b51472165453e88fb11ba229c3f1806f80da0352035c5c90c72177c93b827b0fde15b42c6811b0f7e01642a185490c120964302806f028e0f5429183871366187c078806b02161e7440687b50b2a253c07081fb0b86244446e85ef1209042e31c856d0b1a172408d87ef00b218240a383870a4626cc085806e80d718e42b6858d0b92177c2ff811b015a49dc13d87ef00b2182417489b30a86152412c8a69024e00c41bd8efd00d6042e08580df129d01ae043806b1d4a449489981d70752231a035c087037a450475d83a500d506f60de8eaf074647e43ee88fb11ae083c46341bd83ae0eb446341478fde18e42b6858d028e046c2e485df0bfe029425484ad01d249dc13d88050971051e31c856d0b1a17242ef85ff023649dc13d87ef014a081c0de83950bc618e42b6858d0b92177c2ff811b0389024609e8663062e203c22f8a5080b30fd410d809100b2003c04e406fa4ee172431c85df04f61fbc3df856d0a86152430482590aaa16342ff811b015a049c0188095028e0294273806e828f18e42b6858d0b92177c2ff811b015a49dc3f781270062150c2aa827b0a92182412c87bf012a29a41ea8523070e26cc174861f010e051c53a89f5146625ac53d80bd0bde0b7a0a3c20d04ca170c3c4870b028d02565278a1f13c220bc1078a6680df172431c85df0ada150c2aa858d0bfe046c05681270062025452b884114ea29bc4fa846107b200cc105806f06061aac04b40958b9218e493b856d0bbe09ec2a185490c1209642aa8a690b1a17fc08d80ad024e00c404a8264828f051c153c59d00de) (ReplayFast.packedGroup 6 0x1be2359c5c10d651be6819801f1ead1ace42d864f0d661b9e374867f0de21b9c98b86d28ddb049c00f8f608dd3398c0938e688dcf16c436dd057024e41ba36bcdbf024e3712369d033024e40e2359c64f0d661b06147893e8d7700540088f5a8d67193c354864f0b6227f42bc86ab94d2415a354ce5f0d4f4694124903c8a1f46e48f084390a1d1a3e20b802308091a3620f8edc8cc715e46dd927f0cc51a2e7ab801119f919560068e228c9f193c32a804906c641149608607072e11f48e3904a8d13003477246678022342a331c303207918c62bc86308cbf105c011903a8cab193c8228dbd24fe1d348258715082e008c82446539b7e0024770464f8af21936820863184d2412230fc3030e062e0a30dc6830605185608b80cc8bff022402345f7887604643cf45ef8c1234da2f4c5452265177611585e520a916fe5148a308b6319fc1a545ab8af20de42cec545089d166e12491a48b3307a45dd42e783ae0b9a2c8c1d715c902de05b85471f7e12e42a28fc507463b3c0068bff0aaf0c9c27a445d86fe13d21a3c43918f90a761bd86748447123422e41ed8b8a163a06cc43b053902de2ab80b701b212e47e483471f960c3c1d782231c963f141cb81ed057d0d1e21c84cd07fe1d148b983470032392a2c1c37f03421ec22abcfbf004203622aac6091fe5153e00984548a5f458c5b28b4c895b0e5c1a684ac8a3f172c534451984962612288d25d0e0102de7e18767016e3f1a0bdc24b22d902de25c8fcb1f8603642888fbf1f923f2c2288fc5074602dc7a383f71f7902de2e5831d1f7611447e283a31f964be4157851b0a3211f42099313082a3b3c213844d254200340528a430f6e171c05b8ceb02f6312a28cc73906d9144600f8f470b963f2418e8fbb1f7a146c63585110e01134614084d08a2f1d2492744f7866a01ea27ac683112913561a884ee899b105c0118fc6875f0e8c111435b94524c2a0e3c78d0999069e26a83f081b303647e44123878e4b8206cc4f509ee0fec0d384b91f723f2c91581c71f7e088c187843907320e8c7258fc5072e3f2c2e2856b057e14d40e481e90c8609cc22d8fbb075e03641ad8a7112c20a342df8a3b0245071e7e58fbd0492145c7dd81c7002a33aa0e3c0070b6e071c6d245179f7a0c2400d8e4a89ef3f2427b8fc31f8e144e2e5831c89ef13d427b4511802a3b3c4298cea89ef13dc7dc4503839213f60d082ec89ef13dc7e344f9839205942bf82030c8617e42f944f789723f0c7e58fbb0b9618247e281d309ee13e47a3801f1f7e057c1d184fb95ea1b6a27cd1e91f7913de1248fbc899b468426644e786f6139a27ad1e31f8d13560b2932285e715fc17982be898708ac92544b9a01a13d47fd84c30972004c26a8cf289eb008426144f3887a0e1a275ca4d0e4d0e1e1c382fc89cf068417444e1887218ca13bd32304ee080a12bc3ad03ae095a26dc24915dd135621c835113be107c76b44b98972004c261cfc11fde40347e982491dae003457744b9a01a135467984c31ff60d447f7801d1e9e092c22081390e4e1ad425c44d59fde40347e98cf3000e13540b28a2907e113568068fd31fde092467980071fde3f041f1c3e302a1134e220813913b249b2267c24b245113368b99167067e485c0ae44c39fde130c80344c583664a5a261c54720160fd436c856b0ae2403c8048fe3003e3d3c8f480211fa512e69368ed6896f45941d18a8c895b051c29a85f90ed9126e219831e88e3126c989444588be1112234c3511a1103c627e80f0860313f418044659b4238042208e1a85530aa407e4463990203f2222c4f106760bec3af844488c3142c32a445d87462d32228c54d07c9113e2f1850b0235110e907924e86270c4c0fb43df87be110a1dbc293044d0b0e1db82c2871712c42998373089e0e2a212c8f701f50fe61fc90c1117a3f821fcc42507f20a5487f44259fda0a44802440f882a103c2e5861487f30a4c14790d887170ef427043878f261adc93642698a8e490a0dfc3bb0ade0aec1348374829706fc2b7814b06e906fe2b7838b070e1d740df4269876609a21fac5470ecd0f9e3818c6a87cb172c20443db8b9a0294074844d08290f6621d88a887ab12c40dc43c98016001c64843c1801600346c74269894a09a21ddc38b070e02921d8c2910dd90ebe1278a31188617da1cac0071a090dde6908cb703a234420edc6a70145049e1dd82bf0a6a17141bb845b024e076a1bbc3bb0a021c221b7c23701450d5e0a78151034208ac354434b8492228a1a3c4390ed101160ee81e7008a14e40ce43178a16196218ac3ad16f6489a187c3a504450c26124829101a50c0e21c879685ff075c18a88be821f043c26d931285970bac165412389f2048a176c2bf05d20e5c90942e98ad622b2171c38f188d0b860e887a085bf0ea40ea91ca84fb09cc07a80fd09b609f216ec34d072e0d2a15dd25705760dda16ac43913bd0b1e1d68bfe85870f0405242bb87160292061c30f01850ad614a87d6854f091c125902c8543075448642758d6631aa137c0090cf507860f080a284db2bf4358919884d312640524265882e008c3944263830605fc051425986de0d5c6ef82931bd9086e06191eb02bd085618686c0827f04fc2d541fb89aa008a04cc1fb013101fe259807e840b09a4102420f84ea0c22106c0030575)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b6484840d580420fd406a41b5948e3dca06ac4fd036a007c33b91710d061cec7bc8e3b1eee0a448b688a5148e063c28180d4836b19ec8c986830e7613f43b681b504c603bc3c08d6b1d021eec72647818d061cec2a3831d0366172c7ec90bd0d9e27241d4837b003e0ba47b941b5836a098e00f8f68836b15c40d981b5033a0a0414f82270456098c0a645838a82261a27ec76d002a1e1c33b91710d061cec27e824b22da160c74044fda17e0a444528781031e072427e90b68b0745b44c28d1f04563b4c0a985831bb91eee1bf89c88f0f1db400a85470cf6464c3dd8e711a1e4214125898504563b4c6e6837f0f0e1ec23ddc57103661b640ce828118d642ea3b6c3f50ed91ee62a38c22815b0f5c05644f7865613da10ac30b04290aee2b782ba8bd3151c2f447b78ae21f3a3dac56d25cd1a9601f86a48f67001c3db476d8eda0084962851f20551ebe2e5903a8f5b0c7472f4791863a3d5a3b6c76d00421e423cfcf671eca38e4148879d87521f5a3c8ce5d205e0a443418a050cfe291c39d81c90de240a43c4c4fd031d1e061488a4722da092c73f477f88fa2d320a3c475028d127624e93128edb008481046b587962f3c52d40c38e4e45cc35a80c2852f08bc14b476b887a091c49889c70152298a387cacb159e1c3a088c1b702211d861528c8e853b0e5c14e458d83420a042c6475f874625223aecf19083e443239ec73d22151d6e1d181d315c11d661408a1889bb137421647558e12080a3a7c2bf22151d26118836c8c571824694461d8746187498546258c4a031c3154741a3c6454239ec41f1e2d1ce61cb874706f645c4394472d872e0dec394c2bf0f7a0ba2390ca2925e91b8608b928080ff0a94259807f18d919760118d2a8c4f008c86a45bd8ada2af4973837b0b7a29e22c6d25516e22af21b4c3a50b8a15140e891a30dd61ccc0c684e706d108462b680230c721b842c64141854a0864108866c805f18e42e4856d054a08640a08627005e1972385d255018e178a065c5bd24c500be2b685c9005d01fe065807e8e13176c01146f987520da235cc3a30a5d18768b7878484af036c12b86df0862461430e84148d67467438184c885ff0ea417f46a7a4ea3e1a347c441049e2772345c119103d193e0e88b4d0bba039c50245ab891e22aa264c249099219f20fdc5c903f5169620f8f2c899b00347704033829200ca1dec3ad22c500ce2d580330d1600cc2d284cd001e0ef41ca864e8b4b00cc2d585a50d1724247e145ab80661a2c7e18033096a16ac833468b806613346e183bd1dca41a400492928c9f4a4c83445a5899a00cc73383bd10d641a2266c03320890ef601990370b8200cc6e183bd0066193c2d89068877b002477240bb8a8e252a019c0bb121200ca0b7c0251ead00ce0198ecf00660ef47df816f001e33ac1a8841f05aa3f220b7c033077a3efc725816f1e8e3f1c4e18fc502c23f220b7c033077a3efc0088ceb06a2001c7258bff0ee20eb40b743bd8066007c7a380251f7908267f081271fcd05de7f681271fe502ee42d80bb099a1a2c1de87f30c0a0e5c5ff86830ce619fc8b1877d22ce1bc421d839700d205dc00b884e82ef074c8d785a70b4a057c0bb87c304111a2e266868f021a40c447684b5004a1a2c7ab461f8876091c3cb88a30d7246748f087d4899b216c266859701760ef43f9839722c605be21c816e899b02ec1de84cd11da1fcc1f58397096a0ce41e8850d01fa1b6c140893f1cd113363f98397021a21249719162877b00cc6d2800b01761a0c3a684cd0e2a3f2205dc61f0d4e1acc3f980bb096a0ef46df904120a6002c01281d31eb602e4574461f8d4e1acc3f984b511da0e5c2d5885b1cd6187c2ee46db83a2281495685dc8d6700cc2bc8fbf04d23f1a353c6a70d661fcc08683bd20651ace01986a700363efa353c68f021a397c81888490d4e1b4a347c0331b4a3eec7de800b0b623f22345c129059116ae2bc85ab2485162e61d872085ef091c21d8ae0821b12d447682a5043219b42c5810d05ee1eba331c24f2349187e08b82c88bbb0744540403387f600cc2ee85f7801e2e422eec3fb006617dc32785dd00361be496b85c11eae4a4c7b245dd87f6193c2bc86630bba187c36d45dd87f6193c331828f006617dc1fd8579071e181c3478c6708fa17748dd46638bee02d433185c11dba1a2c8ec8607072e11f43c291c32491198e1fd80330bee15e41c785c118ce40ca2fbc85b0d660fec32785f70cc64a4c36dc67f0de2233c0b745f78d660fec32785b125ae3d941fd86b30c9e15e42d88dc91dd6107c555927f020219ec45187970d6208fc2fb822101651ace1fd885b0c9e1acc33f92930de2233c36d46f9818a3d6a359c0330c9e006c81985b120ad186e68580051dd517de080843100021abc8ee86bd07fa4b7a019c6b30c9e15e4019870b0bee186c30f86f88c3700cc38585790c361c22385c0c5000e38e40088cb08e1315e42fb86f99eca001c333461b84920c0c10586b91cbe206c003868a806715e430d8e6d0af2186c30286830f2e05bc33f86df234a090401946e7801635a2371c00b1b91082e287834a82df41bc4e19072806719dc8ff86830efa036c1d681d717fe01dc019820b02de1b8c3dd81770b4d1ace32780c50d66001c35d8d01003e336a359c64f0dce193c06286b30d82) (ReplayFast.packedGroup 6 0x3e2412481d7052626da099c0b5026e0f9406a81270042052c0998fdb202e3fac80e91e91fed04ce1f28021029603540938133222a432c849911d052a24fc00a84088267035409381330cfe1b7c0bb9289117e45620bbd0b70fa24212099c119016a097409b82af000e4bfc1238015026610bc4f4893682970ce406a83e5004202d409b814b037e08247e7866302ed08261bb894103ae074410443779fba05ec7e641bf800e00543dd8cf919de0ec4678414b80420f9406a8127029619fc36f81bf06ee1a7c5184377a0f2423c3e69094837f092c3f18057051e1f74843414b8232052c06a812707ca008405a813704ba07641578007037e005469e83c506ee34841278295136d06fe05a825d026e0abc125813381aa00542178937026617f41dc924d06f1052e06a8447089606fa09bc0d502b212c41c5814b24a210541dc85cb026e09fc5b6884d02a5052e0a580d487cb02ec06ac3e501aa3abc1f280d50a3e007c720451f81aa0f9428f85470a263ab228fc3e501aa3a4c1258e870a3e3ac491b86fb22ce1e343858eab004213e473b470b87ca03548f480211ced147e3dc80d507ca3a1c7498eab004239dc4a184b91d5a0fd663684b30e150f960ac810507ca202c1f287e90a3e0fd406a87ef10110f963f4851f07ea056400a854701aa0414406880f07ca4412407c3b107ca437a406d0e31aa244240e880071281202e06a880a8fd31fa4402c10502b11fa640280d50fd2202600f8f8c8fd3035428f83f5100a20243f483091017007c7d147e981aa1fa2404c01f1efd201606a801507ea147c4028809000e202c8818663220d202e1d88a77228520266a883b11a65201686e8d252186001c32d451f8042035428f8803803e3dba28fc0d50042200c85392c90a3d200e01080d507ea42ac84580151a2a001c0bd90a887973b4c1e580e48fdf007c3f783091efd2006006800b1b191fe633f86df0e0213223fbc00b1b951fd62b78a688fbb4694877414b888e052a3e6c295148d056606a8159024e410c0ac812701aa39940ac812701aa1f743e647ef824e1fa600f8fa48fbb056409380d50f72418c3e78021204a0ec481a85770762131c81a47cf800e005468145d98b9641ca0acc1590bb21f3a3eac56f0a85176682483598ade147a0acc0210f9e0fd40ac907120521bb419c86e907621b4c00a906f0f5a16c20acc1591cba39bc51b91e90fba397a0acc35902b2075c2ec87e90fde0f5400f8f6506121f547ab47ef803e3d1a3f4c293185a092400f8f648fcb24cc81e45d983ae035405a83b1048e4b1c616828105261f9425883d513ee03f42a183b90bb2172c0cf903a8fcb147c7e3415982b21f9400f8f548fcb1f2c80f902d0fc63ee41ea92030b9640aa3f1c29300ad0d6681783590fbf007c7b34359917e1b7c92e83588fbb39ac2be851e8fab480c2e58f628fa30a3c52347cf804203543e7887d20ba410c73290250b37166c83047cf80420fd406a90431cca409483187cd048e0ec42db90348f9b007c7ae47cb8522291a3e4cc6b20c11f160068ee28f87003476847bf801a3be23ddc00719d91eb60038d068f3f32fc6598caf128632d23c8c00d1d851e1e0068ee6820f0924083478193d217f45a442a187520a82083c10703422f0a3a9c00d1db91a9e0038cfe8a2b001c65b4409800e34ea1e2c0071a21035600a845501a90d6600a8d0c82b3008400a8bd281b709245e140d587ea0d641e2801f01b6172c06a81591c7e390c7238e490492151c18e8e3d0ea645ac452435981b605641ac43c581b605641a185cb06b3007c722415d8dbe1bc4507415987ea035406d83c502b228f474d8e97049e19fc36f8e9902be151c2e5831d125105662a584090b96035406d867f06b21e0474d40db87ea007c0ae815901aa0f1428a8f951f2e3e441d481d715ca1dec3be9185233a036c0b280e50c42366a28ac15d02b2035428a86a70ae2147a353c67f0dbe1a9c7d78fb718fe3e1a353d27525ea3e0a28acfad1f6a13ec7d944fd8d4e3e0a0aec54b07ca05740ac84c5803e3e4a0aec54b07ca05720b6c1b301de14540b6415d81aa0f140ac856b0cfe1b7c00f8fb3014e4bd42628f8482b3035427e8159078a1a0c39d867f0dbe057412791150c4246a406d415d82ba057c0b28bc70d3d056606a83c50cfe1b7c498822b048e46945e5815909b643b23b6c7e113d60b8227ec0d50eda1e1c88c854b0b2e172c27e476d81aa152c3b6840901aa19fc36f82470b961e1c50590f082b307440ac87e08f0f19fc3c0c7930dbe13e23b6c577098d0f161fa83c48cb3412c32d906e878b196473080d50cb20f1400f904b208e198c7ac43c5878a172c1a146598a8e19641e285cb01aa007c3b68e691cde38e48f487ac8cb3151c1e2876d01aa007c2e58781048e19623c0cf610f3e1e4232cc941234a074432c476d87ca0f1227dc3a903ae13ec93a43c5803e3d8c82483c501aa39ac123876d234a19fc36f92d90cb340e4301c571098d0f167b183c5209113e61278a3109f226fa1e2c0d506b319fc36f82471396057c0b281c92646080c2bf82bf06b2180c1e2830b0cb11db68d29154898f2ed4263894089fb102488a425f882e097a1e5c27922ea08f206ac02107ea13f4341877d01aa39cc84a90930eda0f2c847476d8ad6147c06a909089fb03542a390790ae2)) (q (ReplayFast.packedGroup 6 0xad422c851b062a0f3c3ff80bd07a63ef222ccfcb0aca413215acf671e8e0ad47b240d3801a0f5422a8149002611641d681d50f223bb4360852b062a0f3c05e80d3205914ae1488b7488b338e47378e6123d23972013c459067e00ac2ec852b0bb2052442b851b109a009c73045d987aa052431285d910a61b063f78441102239822eccf650fde38e2236c2950bad0dce1bd839706e5116619f802b08b2003c2368cff1eb20d443b88441209511b60a4846d0a360524236802700322182013c6450bae11f401385410b9621641bc45d78bae184a013c415082615bc013446d9ece34341a88771088241da22cc02b067e0f543608865067211642ec80ea88b30ce442e80eb8962104c20a846d08b214140754865896205247b3904d20ee218e33f870118d6092c2208281250a2972430cf6523d240b242ec5410b96217242fc3d50fa921764fb8859872e0fdc7b1462587aa20f483a402b805600445c846178c2e02da060d02503a60302015c011005514ae8258fc90fa239b20d6c5790b9a12bc0d68b1309bf189426f86390a55215e8268fcb0fa239ba3f7c7ef1099214e82587cb1cd91fbe14886c1907a4122314c027082900ae0158d0306a2005c1638e6481830a448cd906080570cfc00e80170d820304015851b0fde33fc7de8e6120420d44314855a900b0a443f7c7cb1cba39b40e9919a8d83005c402802b0c0a1fba015c02b209a00cc810402b8d8200cc67d8fb900563972402c01710091b0681786c11f952146775884d1c45213e2a4894a909b0eb43eb484ba09221062a4883d8b961f52414c43106290cfe19f881d8f0e4194411906e867f0cfc4148841206e20f482d8f5f208a004c40e9026908320a495987911081211698a90729083208c9598f64907b0e8c772800d10111b1e3638e30906b10e441a48398666017a41bc439075e3bb4737800d18f920d61ff8ab70e8920ce20f84a6905f002c412482980220cfa413c82320c1209676f841f0d061d3438a904a90471a0c395843917f20cac531481391da12d4164433f867e1eb4683906506a21dc421c906e867f0cfc81b8cfd06a2001c9718770867f0cfc5c8880f874620265ff87e9864e25fa19fc33f0fd234141ca8f5f06a21dc422090688fd3115440788128e4f3d1c7de80251f710cfe19f80170fd21c9c67f8cb119d60a3c1d687d1244e0cb491c472786a2001c5ff8771075a10e4736402b83aa0eb43e8828f244e1bac8b9869d00550cfe404905b102a340c1a8833f0e4e46d41ff841f1dc5205621c90609013202440a88230fd3341473383950fd1208e22a882310622092411c8230f3e32c2412ccdb0fd238e2411c3510ea1207e66d880f86a2203a40ac019102a41148138f5f103b00cc8f4906a902b20540198cfb1eaa0acc04b902a902f33fc6868cfb23d2336a40ac815097e204c1a888170ea23d6240bc7511eaa31fc7b34815a3b2181c1cb847d144e471c7b24813a566336a408c2910315203e3a892ef0ee12036003871890170d4404583ad03aa3022404c017003a2014405890917220e5c404480ba3b2201625f87ef00661fcc67d83970e311fbe25f88050fde0d441638e5d18fe39ba404c719100b343465887cb19fd1fbe67f8e610fd30d4416343d9891e0f623eec1d1055906d622081b48f9b0ebc73747c1a41201da015c02b06791eee831830920c1185e3e5861722c50ab600182ac8f731ee4686402b805601da3dcc0051dd90b0e1618a4a8f3f0eb44e2478b88720bf2366c2470d9a10ec061470b875a075c57c42b5875a0ad22c8c3ad0b211b861d684e48d57107c16a46638ade0b0c1dd83748bfb39bc83b81611ecd13ce12584f28983478c66a43b9877202642fe8015072a130231dc5710ff1125e2e2849705d117f604c80150042409c81b83950d0619dc39d91710a8e419c8f1906b052231fc452818f0a0641922dccad10752075496a92268a3f08343708b4c8a2b02646aa91e31ab1144693a92070df113b624686e4898315c4225c7f920d1111e1348e6a88130ce44fe86aa87cb1a0c1bf839712b50f1620f8eea877302640109026871709a482f4387883e0a4c3e04377883e1f021acc6f9230a0572189c6c709d908268f19112837f002c6dc41b5849e0e1a0acc247252d052e1248bca826f16e43c5813a81ab0afc22d85348177173463684b3238215b4295863b0c49026600d8098814f1b9493f873a8133007c0a580a701aa049c09b8e570296029c09b8e511c6e008404c80d51c9a056405d8e5b23d21304727414b814e037c01080d5024e05640da8e971ce60f9474e80150a2a273c0a58e82836b029c01080d5024e05640da8ebb1cf6390c1f28ebd052631ac3808aab251a35da0dac0a7004203540ac81b5037e391c71d8b69232a130471e41bf82b2005430280df014e0354093814b01be1e7c0df8e7f23d23a320dfc2930a2231aa0dac0a7004203540da80bb002a3a046628943000e28d474741b587ca39220c5c6450979029e40280a6829706cc099c57d260a29b4175831308dd029e053802102660f9400f814a82ef002c8d2414b826e3d447a98f4d1e960c247a440a7803e0f9406f82af01aa049c01081d90266056412e814b1ed63dec7cb869f052a26dc1ac80a6829707640a5828f02ee3ddc0e8818a82ef0a3c43587070369052e7b48f871f06) (ReplayFast.packedGroup 6 0x2f605e8019004e15c411c9063204a3d74830824705f908e6013802f075e03c62e5851303720f5424c84a50cc614c42138411060203c415c85df0c8208e413c830b0ad20aac2c38a6c817b009c05e801920be0ebe83985b1205502f6013802f0ae2144c05e8549068f40943fc9060868b31f41188b4c867f1fe47aa424fa096093c7ac42dba05e091c7b340bd8b96144c0dc8499094a02f433141e3896227dc92b83d10a0a103a017c02f103905861d282f6808306dc6e1402f82c200bc822804120b6399c0f1902720d20ad60eb83ad05b5078e82d87b300263412020c0410066409c064d31520cd010682290691cce0eb4835811d07ee409c00e8f5e805f0584013804103c603240178e6120960ad4411402f805e032415a89c5005e0324013857b056a0cfc2ec83418aae01ea19fc01d1eba0d1c7b2432b883e388a017ce650192009c7368b0f016e00bc73541e38b8200cc0f184bf002606fa0f1c03310462114816404182c2010482686171cc20eb41958dbd03c63d6495d8a2686573984005879f1eb2078e8258439003a167a020c161008203240f1843b25721bdc20f832b18fa3b8a195ce65257e39ba17bc7e900f5078e06483cf067e078c00e83af0126418215ac32d06660cd4190881512c9078e831883720ed024e27b8a9c808305840208025004e15f4049902d09be40ba049c0270afa0ce404983ef03c5024e05a800b0f3e024c20941e39b92137c6e540638afa018a089c46917fd01060b080270082078c00e8133004e06dc08941e39ece3d942248f468083009c02082b5004e15f462a811300c7181c0db838f039a038c0314113822606fc10586e28227044c1d68823205a37240eb82ad0ccd044e72e820b1cd90106013857d0672007422b8e391ece3d9428783ad0a4e10e4322877b08fa120424489650b4247f420c832b08c20f7452a8113008220ea049c027072e0eb492f91fd1cde39b423e8439080614dc3a282810a9245cc3c68a6d09c2024c2c48cb10bf221d20b0c161004e078c822857b20d2006481382490ff216dc49241e382c2411401381e30a2205840f3c0171ebd078e8359045002e41a47af857d0882006445884bd204d058601381e703c6410c1d186170af6005c7ac843b068205843929049016e1ddc2e482a5043207242d3864318bd078e0f3802707ea10ec06280b7068a15ec152821903c6072431283a3096e289c17b864308fa178c8154625843207242bd82a503c6409412387d306a211660078d02868b079c1fa80c5016e00641a243f583ce009c1fa80190af617641d186c7016e086400b81c908b23d922ecd061204a13ae359872b0e9a2fe4195871487eb079c00b83ce83cf009c1fa81e7209615f428784eb0066006481044eb8f2600642ec41e787ea031405a80270672115c0f3810d00321c9a0f3c01903cd0fd61fa80171eb10fd60138019002e0ad2127c441049e13ac13343af88720ebc1fa4617a09a412c1d790428bb34134810824f0f15167e810870b1cc1137e21d84de8663092c40d41e7816a097415380270afa10ec3cb919d0e0608a4140826b0392079c0af8657205a0cc4817456580063702295cd0d1cde372c81781d705591446835906920b60e8c1fb4345816a0974288843b0a56418c81783a3144e1a3c95a83448a57092c19c80b508ae19140418a2d04fb0a0413e4511a0ee4afc83044df9162143c3c942fd88820bf425ec6b30f2911667aa875f1eb90cfe19f8e6c88931244149853687eb1c2c81242b5856a3d7a1e7cf5f1eca3d9c1d78f5c867f1f34732420b8afa082a15ac57d1eca082c7aa418b8496110425e83450b3e0f4a0b0c3a31055020e220818a804f009c8238161004e40e419f906f079e39a41fa905d074a07c481481d110d60ad404143f5806607c481443cf801e0f3a05dc3f501750f3e83787ad20da07c41fa902925263f121bec3a50e310c56395878482c3009c8389039208e0584734831520de39a483890390612004c8144315a0de1eb4184902902f600747b04161801e009c19c87ad1a0e0d4400b93030ee1009e19f802702c2052481a87530d710b6e1248511064e2d620b0c027067e058481f90311eae0b6c81a83a307ee40f216dcf57067240f4220818b052640ec7dd85cb01d507668c7862082c3009c81f9031002e397c0b0901f207a047693a811d0b21058601380171cbe0eb400984550e3233f2069c5cb017b109c2244027879e034c05e8339004e0d8c0f983a3067e11640ea82db06fa076412e89bb054e40840b0904a85b70d8c7ac82db062a02da22cc6550d71104e71c8e6f1cc20fdc73640bd879e034c01383a306c60cfc1be80bd016a0e8c1b182db016e0c548108b750c9d02f67308e6d1cba465415a80bc86fb0cfc0f883ce862b104c147882916910b6e0ea860507460fec06f8c6d08620c548c18ad722ca12dc16d837d0e4a1b543ed441386c611f425982df051e02da1e7c02701a6203c0068b751dda0a4442840d3804e0cfc00b800f06c6006406986b910621a9c5e9824712861d6c15acc77016d034e3d98816817b074c041402b8ada17345a484df0825009e19f802b004e3d743e280bd1cca410c1d6890b0c2d02f605e90430cfe1c0406980b7051e1f22069c3f520bd02f6821906323d20064812402780560cfc01381490bee034c32a83ad03aa))) (q (q (ReplayFast.packedGroup 6 0x14a0acc0bd00c605640c981d7172200840558edb0b623baa055c29309221a0c33f867b0e9a1c0436280ab0d41075e03180bd0042007c39341939f9603143ef415981c6018c0ac819309222e446428edd0fa2388a0c9cfbb1c9633ac767851b03aa14b20acc7b91f9639bc3e8903e82330ee482d40eda35a483455340ab815603b2071c01b017902ae05583b6817b01fc82880631f7e416482082931dc2124408c406380c60054031807f20b2133403f90511dc202f4827848d24921d1c8d98ad1001e398a060c6031eb502f603f905120823b8405e9023004a1aea05ec41f003a3d6c341874d040e0ffa031cb910182018c05e904d05ee411401090212096005c4688f58817b030403180bd0772064c01081d7091a056492980e305f905662468cc924921d1c3d2896905022a9c68540e380c6030405e81930042075c00b8969050207340e481b70ae20ee4071919b02b1075e81785b7049241da0c9c3b90042064c246801b24a635a412e8e228327006c00f902f05b6469473740e39db63d54279902c8183018c05e807f1dc24164828848d24921d1c8d987a50dca36fc4b4828101c5018e5c880c100c6410c01090250b36006c73240638042018c810801b1cc2075c00d8e61003e3d642df865880c702f4010857d003607640c9852900c50766010801b003e0a1c0ec8e67204e196c7af428799f632c432d8cda83b302f4010801b003e0a1c1cb81d90a550a1e05e80210036007c8fe847d03b23bb46e5825da49246d413741d983b240b473686591ec907660ec825d09e60a9c8d28eda84bb16c47aa41d99c4613cc71c40c1817a01fc770904120a2413c2be81d904ba408c060857d050e47f492b83d10a1a181c164425d80fe3b84828825d08fa49248da826f056b0fbc6df425d8afa0a1c8fe925707a214341f782c883b301fc828904100320762060c47d24921d343599056817b01fc060825d017a1a9c3dc813b0772123400f8831050a0a4491d861a850b3b740028cfc84bb0054770904120b241444199032817b030405e82b505ee0ee412e848d050a0b7a17bd045209a30dc73042dfa4a6397a15ac2b5017a030416f90451dbe413493c8cfe85bf0ee416f82f7203e005c7ab88d120790bde2538c7f05d7107c76d42dfa07e40bc53b80171ecd0ad601080bc850b123414884a705be0caa12ed03f1cde19fc34186730de21cec34e85b8817b030403f904120b240cc05e807f20a24164148848d05be006473140c180fe32a406042298f9e413a09dcee1000a3402060c07f018208a4127801504520974818904517522e9476f904d19fe408473081d30d060b843a6877d148e059c0b49249050a0a34338847d0c1a165436d813b0b450976114825d04522014737902f0e4241da12ec6a9203d093e82090592066408c4998e62845301fc010904120b240cc0f9c7cb1cc5030600c81f3206a410c060906283e7006c03f904120a2076681181bf804a06e600b8f5a823349243a387a501c72a9c82b40bda08240cc63f9022816b004c5c8407f816a01fc3c340b580fe02d405e9028816b01fc00c8e6900fe02d40b0905c817b01fc82380270c7641ba05ac02f029201fc3c3807f016a40a4013906f0b62411a05ac07f208e41c400c80b51f8a0a4c33f8701045200747b0824b20dd02d6013857d005e0ce40f1407f81c6203c5ba8027005e02f407181f1101e0d8c19c81b903e601fc1b180b7101e07c40dc81d9016a1e040df83a3016a0974153893b023216dc72e41bf8dce0bfc0df41d9837211540088e390e0e0ad47b241b9801e076208ec327232d038e01780bd01c600340a48ee281c700bc05e8149208600bc01381490af607c41a340bd804e02f408e81b90746153c42d8571036e0734071806106f618f20ecc4bf17a6005c5c78830823b076405e854f023a408482686a71cc200441d6824e823b02f43e28027005e02f400381d90a9e0bac19c857d023a078c099c1b70265047605e86e7037e047437142eba05e343400885fc83b3009c05e81b9801e005c00c88310d4e12fc5c78bd2817b009c05e81b907460bac8268e6103b236f417b8cff00260044127902085ef0e8c1a8878506421c941bd87770ae207340db81c924f50bae0dc80bd005e009c17582f706820bf672e85b7049239b217bc3a305ee0cfa175c34108ba35a20fbc37f06a20c820dcc0bd0372398482681f72042412c93e859083ef06e4821884b005d06e605e8027037207344b482eb05fa07dc10b9283081e418a17ec027005e0ce41f783ce837302f401382fd07ba103c20983f5004e00bc1d78513037211f420c8dc91f920a4c8ee8eea8833191408e8fb90526175a1fac02707ea00ba209c027017a15c472e87f91cd9103e7329025023a41821fac3d50a2640ac08e907287bb15c481783018ff241da17ec0bd005e009c17e8301079f1524289905e860300bc01380130ae20c0408985490a250cfe2a485131cd50c061cb83ad23fa27dc6b48e4b08fa0a4c8ee8e2285fb1524289907481e315f40f140bd804e02f41d180f1209a11746de800f039a33fc0e487850e4a1ddc572904a81e302f40138571003203c400b82fd1eca131c81641599eca056481642fd87460fdc19f42b986a208e61bf91f881e315c41d1902f001e34343c2872b0d6641da05ec0bd005e009c82180f12091) (ReplayFast.packedGroup 6 0x16c06483dd001a3b8c41c806e87bb016c064833182c2209a064c0c90a9e4c54009868320e61cac2708d0884eb41847ae8275066103666868d0301b2336a18bc4511cd50be63f39116856b1cac3ca82b483bf1ff40f28589033e16cc17c829f062d04f60ef82f302790f3e3c684ac8773172c42f4345874a0d121dbd255157a0a0494c42b7854a495215ac43909ca12b45fc4193874a2d42084c77108622c4a05ec3ad0f090236339869d0d061df439583ad03aa291c37089c50b4e103403c4063874a1b3a02dc013004204ec0109041003a3d6c031905900b640cc0bd905680b7008402d80bd20a1016e01080631cc6016c82790590276123461b8b4d0cfe0adc17b405b8042340473190410afa0424828808d0a66016c82b837b1b7e000c00e8f5b0f6216bc02b408d8042018c82c90411f7e00747ad808d0fc6415a084c021003a3d6c1fd8d011cc6064c77087fd03420ad404587b1064e042218cc4b101ed0ade3d483970aee079415b84d1033d078e23e842481ef172c314929080b715f40f18533096204d43fe805b01ed096e18c825b02790e9e21e88b080c7018c01083a7076e0ee42a691e28773413c7319053019715b41d481d50b7a068452d81210dd60dec3ba80cb25510ede0109054875f17e410143a780421e8a1cdc08b0fb10d1e04c81b88683022c156818d00e6068c984433f821a341a021c417008502fe08687ac80c7018c05f903280c700843d1904f0062018c153905080c700c40f2821900c50cae1348d0885ff159468142fd87462b9217bc07f20a50b7e23e8aa681eb04a407a42db8b964862161c07f209d0a9e2a68c228537026414bc07f00610a1e086903884e3008c87d425da30a0bb2127c48f0046105c539840106f61d1c5248abc8437105c01185a4840f12a416141f3882e008c3ae41d9821a41c20ebc4390876368a0e6c37f04e106e608c9044805f00bc8284193805e00c20acc10d20c9034606886be828345cc27040318062414a099c44125a204e2088d32724d904362cb803081e311f407640e3802e03aa04dc9fb15c90236009813a80c73efc77084cd254900c603f8031013241040318e63099a02340714063801e01fc01880992082018c09d809b1cc607c4071c0f12045026e018809900fe04ec82080630266026409d904103e2408c0e980dd14ee3efc5028f5b096627fa046c03103e2018a018c08d002a00c2047c5c90fe90236018806300fe3b8482884cd011a023c04d8e63075223fc7df80130efe050204dc07f20820064811829b01c6026c292811081c73b8414d857b083e36fc1bf8a73098e3efc3b08f5a811f01fc8208031099a004c8199023011e398c3909056811f01fc0189041099a40cc00980e2811b413c01987a3204500c60318031021a02348228cff0d4e398404790310c62410c3f583a91f7a0a9428f8906811f1a0c33986770e761a748b8863120861fac2dc8fbc811b04340188063011a023c0108b910af6111c1dc83630fd6494c05b847d0281023e046803100c600842bd8269037200cc815408d821a00c40318159011e02345c88e5f203e4694124856d081102365c8808d19f632c43908d0a811b19fc33986f10ef61a7406083a903aa291c52d8077055a0a0c04640c18ada111a047c03102b2043403180bf1722064c06081d5075219fc1568a050ce61bc43bd82830d3a296c03b808d811e02341d4926303521bd42e1419391ca39aa0acc03100c6151c0c981590af200cc134902a837315ec1c54193804200c20acd1e320bd043600d80308183239468440bf91ca40ea042c085059100c6031807f20a204ec0188e63017e408c019904f0fd60ea49298fbf08fa050436d9032817f01fc6808e63027602fc7df87eb0f46413a05fc0bf054a043482783a90a3e14946df40bfa0661a0c33f86730e761bc434e87a30b72413a018c07f2082414409d8d011dc22ebc5d58063018215ec00c90230066413c05f8fbf1c6218b43a5839b074e131c3fc841b083a00c205fc57b031201a4770860501be0a9410c81c9017e3d6c09482d312d2323a05fc24701a230b40af821b0dbe1b7421b86b7232602fc14b8224818301fc820813b20660304071d02314ee06e2060c07f0182018a04bc09720a903062a491e320a902f62a4851320a902ae24980bc80c702ac03f80630132410406081590026408c26680e282b302642668013049d030603180ab00fe026482c9041099a0304099d0330032408c071c0990ae21fe482b40c181320a44009902303a6038c1e940ab80fe018c04c9041027602ac81180c1013201fc73180f1a34a038e1249056818301fc0318099208204ec055902301c6026403f813b002e0302071c099204641648208c7f206502ae03f8063013204ec680905920823b8405580191cc603c482780e31f7e0a4c33d86770d8a1a640c982b481e304ec1d4867f0d061dec39d86211b7e07340e48ae520ad038e04c80f0817b1b9436491ac815701fc0318099027641648209033003207ca031c0bd002a018c05590451dbe41343538fbd09223212055c0e3017a018c09980b7023205645c880ab172239949528e2281571fac0558ee282b31ee473787eb20c504ce07180bd00c60564772906b1a0a399c7e1800505261f4433d8677206e1b1434c81931b8600840994193800a040404591ad126a)) (q (ReplayFast.packedGroup 6 0x30604c8118810315b4954404da04e00ee00c8056806f172c3044031806e00c401d8e670b96026406c8e628083072412e403b806200ec73186551c46107c33d91b50e2a39b201dc03101820ce40188e6f021a388c374841f1cca493c3a682a3002a32c201bce6b00630134018803720a2056409381b88063015c018810d205200ec4e1902a8077015c0188037204604348148127204a3b6c817848d10323212018c037008200ec018819f20661334040419f8066413c266811383a2067a018cee10062416408981a7209e41042bb9057069609244f99297036e36fa0d3cee1099a360a089d0592066044c82040818066413c341874d0046105c3a584011f7e11f415b403b8082020401d810d034e192c81c41a78066043482e81d10f0e067e33b8a050fc246cc2c6403b810200ec08690470f0e067c82e85b120dd067e838817b891a19dc34191b30e9a0dac0bbc32f249d00ee040803702ee043482e803b208d05de0408177021a1e1a0bbc6830e9a04340ec929d1dcd042e24682e6810302042bb804108f6020408581270aee410c00a9061049216dc12481e50995042e0408015172215dc33f86df0e02042c180904c82171a0c3a6924f151213241e240818082270c01b8081024e40d48319043045224ca040c01501021a9c3dc8285003e0ec441840818cfe1a0c36f86f10e9a042c9278a8901021a32085d03f209a4bd483b4093875207445238a770cfe1c842ee877b081a169a020c03720aa013400a840517221a0c3a683ff003e3d8c21e907280771b4c01d80250dd900ee82c802512663d6c00380111a0100de0268057007600dc02085c901b10106813904500fe024c82d8369206e042c0208320821701fc834832702f50296190833300f5024e835807f0aea41a41848249206e228c94b81b7124a19fa040c1d1114900de02b8037007340b440c8822806f00ec01b8081074a024c011841712ca10e401c4093874a024c33c8b4c81270d8c23e848f056e02da040c06f1dda00340b0406f874a024a01bc03700660cc401987c4806f00ec01b806f208601fc2a285750a8640c482585c5056a46748ea89d313de05940d092cf040501be037807f0aea15142e2817701020e3c30391d9060a042c23e84ff072e02942b091c706be41dc81e861b126505de03f81770d060ad43f2907682ef1fdc3718309109100de01b904300fe20bc0bb8dbc806f01fc2bb803709d6418201bc07f006e05de2e29282806f082c03f85770c3e3d943718dc90cfe1a0c4518797006e199a01dc04d20ce00ec02b902a807700ec0cf803300ae069a01dd0490076067c1d28033062602dc10c81c9129241ca01dc19f0066417a01cc17700fd00de218823f00021a4433b91ff011600dc19d803b0072055c067861500e500de11f800300021a4404582ad041a055c08b92dd006d01061bd837f00820ba20f2c2ff0cfd077e1d2807b18fa1a0c5a684e908be1cec24283df0095069e815807f20760da482f419f80fe01342e7860883270efc2e2857504064c8c23c83ed0776136415d41798f0a022c3e0417786d240f2089c30920ad01be3dd9034809b026402b806f009a40cc08990570132408c0bb80310b2e09242d885b700161b5a0bbc0992081044e04c804d00de40cc08980572046415c82082490b6e19246df817720a5044e0268099209e416402b902300de40cc82b904109f6414c2b880990a8a1b6482a40c98b9a0362026c1790b9601bc064811320e6172c03f804d209201fc2bb8dc700161fe20bdc04b06421ccc1a69167034d01362e2857712d206dc461804c82f301fc03781130aee4722089c7af01b3182403f40c980ae01fc037901f0aee40ac05ac5cb239101be14d80570c9215ac2a286d9209240ac83a830920e5018e7af80991eb5016e04c913a80af015c031805b00fe1144824406380ae411402d854f1049015e02b806300b60c5c03f406380ae016c733801d256638e202bc54f00de018c02b80c900b6004c06c8113052202d403f868322fe281409ac73b0a0502d605a807e822740d41be8cfc81b3418c1be8d0c816b114482f4057816a016c03f85750192015c4fb8397096203dc009811280af02d403180c900de016c00e80571f923eec7e5817b1e8d015e03f857512b2015c16d80d91ec605ec83940579ece015c83b40d9a07a1f8c7ab40638a9e016c03f857703ca04d4064854d05b6018c169801d033e0a7c12d80a302f209dc0b1406381b2016c03f857703ca01bc05b86830e76067c140801d04ea0e94031819281b3016c03f81e5019201bc13583b501b20aac5ae857e83273d9c7e5868b20ed03662bb854d03be14ca064c54f00de016c06480d900fe064c835905b206e0e944bf829109ce45fa0c9d2b3003a064a06cc05b019201bc06c905b074a2d3400e847d24563d7c431906883273d740c98f6681b3016c03f857703ca0324037801d0026067c06c828106a201ec83083dd1eb9032602d806f01920f9c8359037003a3d7c0bd906887cf4acc03f85750d060c0c00e8f648193016c03f81e5003a004c135828101923d7c682835120d20f76220877318d50326009801d103e01fc0f2826b0502004c2ba80c91a160f1415940c987ce0c0a037c05b00fe0a9c037868900de016c064905b00fe1a0c39585c5074a01fc2a6807b0f0a0d349788d0480df) (ReplayFast.packedGroup 6 0xd4493f880d10461d3438f839700e2105c0eb8400815302a4862845504c909f61bf827c84cb136c87440a9809e02a422a88231a5902a61a880a91b0e107c1da40a986a211540548265083e0b54151880d0e9a1c7c924833706ca4382132cf0506fe099413ec6830e3e0cda054c3510152107c250927f236a203438f9249072e075e19b847d01b30dec37940ad86a21fcc476839706f61e14160833681530d4413282d51e19013e22a80d9015a013c6f98d3506a20ecc054910106fe47e433a910b072e14d415f81c904fa2812054cf150766115405441578ade0e6c1bc40a9a22234d41a88df3262220343b88775072e15bc1bc910f0956110406a8f8f2216005c2c88e94809f02b406c804f03ad00f6148803d1661013e22a804f1ab20a444998cbd176a005c672404f809e385c14889331aea38541a883dd002e367a027c35124fe0e3c3b8871f007a454c08384411d6e005c7d5403d8cfe1c049888693052248dc502917f02ae00f43ec80a9009e0cda0ebc4551b1e334c79c80f986a249fc3d580f8815b02b422a81d7083e0c841b4927f0e9a0c949248d3d091a34ca192c41f06a20b5493f880d0e9a1c7c924833706ca441a190c455040a0b964118d3a840b107c1a8827306cd075e22a835e82630f0c06a40ad8262036422a82e503ae107c117822d040a1a0c33d874d0d62492436580ad050a145c35084b8850b33e41898d50815b298c21a84330cfe1bc434187ab0e3e0d44406833706ca0f5c25c8321051e24fc63491df015908160eb841f08aa08141428cad144a325a142c82319ee0e1c6b24205883e0d444ef82d5086609cc12c8db501ba1a0c49f867b101a1c7c3a681d10d620cdc92486a10d962b7405641d788aa075c192828483af1154012828b040a0d4493f88230f5603e47a2413181b204c422a81d7050a107c1c08ca30a2e32b21c0c41f24fe0fa4531871f070235441bf8b0510110e06499851706e732ec00b8ce2850b334466c82851925075e22a8351064a107c4ef82d506e6388416a84551266075a1b9c351083e277c21a843301be49fc0f1867b101a1d3438f87ab045e08b43589249066e1b2c1bf8381064231a418f4325864a36340bd8d94864b0d4493f880d0ee21cec38f87ab01f23cc459c8b3506fe08ce1cc836b064a0cda07cc6730d2619fc3808291246e183c5988a0522fe091412081cb02ae0694119803d0e0a03e2098c0d902620a2c20f8373195a0a4431b8caa86e711542b7828b083e49fc0f188230cf6298c3a687ab045e08b43588433086a4924365847d06f20e5c5ff834f1aca0c8633f8701052248dc2408a050c1e091496642a999ce005c660428b88aa208c66b413188aa0d44098841f05aa09cc710893313be0b540ebc1d7002e35ea139c41f24fe4bdc1b94131804a115409882058692005c6bf413188aa15bc1a8802524fe208c406871f0f560e5c1ba837906f611f419b841702623d1433d8291140a184c3d381c903a6190c29f87831e7904c622a82511e86005c499846681b30c846f28f0721d6431469380d91fca0a4c40691dd072e11f424990db0ade0de206ccd27218a379422a80d921b60dfc3d98683101a439439d839706d614d415e847d04e60aa206ccd2706a243ac783845521d209242698f8101b2005c7448bff075a0dcc1cb839b21c903667838d2706a209242698f81180a379409884550842108c19780171d1203645ff839f07564a543d883890ede0a2c1024321875e34841a88f01083e0c821d7c3af083e0ec464e8351076b0b546f543b1875e107c1d883b5077f34bc1998d24876b11541a882d50d061c7c19b837f21c10ec61d78455083e09bc41191b5249211f469683738d061c7c1a8880d06e60cda1d7cd871e1e333422a83af1e0a0dfc2f543af86a215bc786850f0872092435687930f1617d40b283af1e110b9622a83b107662cc414782e4876711548888d351fe20a544068a05072e07240e9874e876311541d888230d0619ec3a686b106be107c0598ff702021a846fd43b188aa208c2058b30873712ac06a438f87122cc4148915286d337c428b8dfa86cf0b546fc435f90463c6a1a5cd7d0e4238820f1c41f24fe19ec598874d0d620a040f192488693359c4998d94867b107c199c48d0b590c8616a90ca843f0c8486440878a8a16ec2da8273043e021a14cc7010cf906be123919e832f06bc14c8196834f069c86843318cf619dc148919322e21e62190d11b1d3230bc7fa4317a29244946a7801b000e24cc7574309891a0a440c78aa50e3a1bc2182c48d0522089c8dd8701230a0cbc016426b84d62f6c247832f06910c060e18ed30ad61714509428586fe1234005919080fb0a148ec807d181d00a6014815c85ff074475c42e7802a34e2169c69b21910aee9918687040505e61d68178813f005407291d9181e05fc1d9809e856f45449499010856b13f471e42ab828a053a14fc7211d450a6e0058de0850b1a948ec8c0f1836181a13bd0d1004a3df213ad15d1aa509ae4b385ec84bb001c504411d874605748f09185023a0cf212dc00b14110286883910121863e3474981d1014108a60e9928e840f148410341db8286076a106cfdf02ba3fca105c3a306ce0cf20f2c2bf0a1615fa0ecc397057906e614883dc834f049c872419f803e3e2208cd13b020e43fa06cc0030735)))) (q (q (q (ReplayFast.packedGroup 6 0x14a027c6830e9a19fc36f836321a23c0c86c82772586435c20f9249070e298c04a83f108fa013c0b2837924ae1434094819307a1013e8689249009e11f41644053824e009400d82b4809f0d8c86892c3107d010e027845500a6010c0388149194620241d18649194d01c60218053009e01c40a480a51a660dfc3248d3703a64cb41d181a10b7a34e2052c4550136096c05292930c923572052c64919e9026e25986490055021e945925480e3010c0278053014a12bc2bc8d2b0cba10a421381c50bc5010e029804f08aa010c0438071013637c432487b31be9026e1a88771086231b433f86f101361ecc3248db12526386a04dc4b90c92233c705408780e2378c32480868087014c0278455013602b40388351008619fc33d87711e261b7c37886b1086244143248c6d0046440c25c8417235e4c2c8c481a101b30594115814c815b01c41a880430cfe1dc42188c6d17b612e204dc053009e11541a880710136010e1bf86830ee21cec38f84310dca0cdc23e804281370d442e68f0523561a0c33d877121be1c7c35884310c72008c63684170972462419b822b06f617842a8808080e30d440844053809e115402980710136327464f8cad22da0924655409b814a02b469e8d3306fe34e42e585ef03a60e8c04d8d3a815b11540568809101e0e5c06c8d63006e357a06cc67f0e021bc414888a50cfa072415f8d5c815b35441488933176a0dca052c4551a4a0dfc27a8d2b0b9618aa038c053009e01c405680a51bf637c46fb85cb0c1237d40e983a30f0a0c5439291d523661ddc0c8850906d902961a8833908aa1a0c33f880d0ee21cec37883970862036440780a501f2172c20a847d06d60dec3948d77002e119207cce1f1c3249bc45240d99c1e383414885cb0c1228140e98e0a815b01c4029804f1bc637a42e58609010f1ecc6f3407180e2014c02780ad06a20ce422a927f101a1dc439d871f0862021c7899109220a172c304910317da441c00b81b51f1902b622a835124fe19fc3b8873b0e3e1b7c2188087015a00f48a385cb0c12450c8ae8249229102b607c8f3080e3014c027835108aa01c434187710e561cec38f8431010e438c86f85cb0c12437405e90e11d0e06d400b8f7e810f0dfc372825f066d01c67828f0b0f66172c3048f0880a7013c22a807100a6021c64f8cad126632440568c97252632aa056c4b1002e047c64a91e9194d021e0388053009e021c69e80d919e22aac14a80ad0de214fc8af85ee81b30f54056c83d1a71021e05684550cfe1c045ed8cf9010e33da056c455096219fc380856f01ee358c6b08087849248da029c071009e115402980871bee02b412c8a05101a07240e98397057e37d2056c3630962194407b4087810e09643cd8db31b6a172c1248609185a074c6d84087896215bc4fb80f7072e387c70e87850522285a029c455009e01c4056835124fe19fc40687710e3e1df436f86f1072e10c492880d900a6087c88d855b0cd615bc88981c9010d03667fa8b7d17023fdc7fc85cb0aaa074c8ae930b235e19141ce85a3048609340b381a5112102b633f8bdb101a0e5c1a887710862494433f86df24fe1c7c056803d2036172c304901d203202be124915c815b03e476c407180e2377c6f6804f1bd2172c2b786d90c1237ac1ea8de704b219f437e87a505be03da038c04f00e23484695856f0db234b41ea8cef155610bc14c4071809e115403890cd06a2115486485cb24fe1dc43be86092196431c220859101533dec00b8e8280e30d44341867f101a1dc438f86df0e020e5c2188c5b21e2014e2e58411082e0cdc1bd91d0809f013c22a80a900e2014c69a867f0dbe35546ab89c3049209d2029c0710152013c22a8053015a0a2c20f845524fe208c531874d0e3e492423e80af066e0cec4ad8d4e815f0dec1bf83b71a99014e22a82e500a602b64118caa80a70094145841f08aa49fc33d86771046298c3a6871f0d621a642198435249211f4056834f064e0cec06c8cf7051e03740808483015e014c35e813f0401036601284551026078c08b822b0bba179415440ad97fe0cdc1cb80d880e302a40278071015a0d4422a81d703e637cc70487b310120e84341867f1c220e5c39d871f0de21ca410292a283e711541a880ad03ae49fc33f880d0ee21cec38f86f109e2086c19b820503e5086e1bd837f227e2af404081a10b8a46bc89e4205872e181420b842108460cbc011913f18de31c43d9839906d6452c38982bf0e46072406e849483af363c5968b291e5249fc1bf88090ee21cec38f8232815b15e41a88455015a37cc93f880d0e3e0e5c0f981d6815b11541028e130046105c70a80ad252636ba102c57906a2115493f880d0e3e0e5c3f982b70046105c0ebc33706f60dd2038c455009e02a4038835103ae081420f82d5064a37e2102c3511b123c4c93f837f0ee21cec38f8205066d075e1a8845503ae107c10d82a3101a1d3438f9249066e11f41bd8365076e383210dc351083e277c21986cd0c0a49fc33d880d0e9a1c7c3589249066e1b2c23e837b06ca0e0c10d831f051e037408087630d79086e1db8c6283af075c1a8927f101a1dc43a6873b0e3e0814200833708fa0dec1b283b71e5908161fe832f06d6086a038c071040a0d7a038c35100e2107c16a80ad04e61e6c6da407180e2075e4118d9280e3) (ReplayFast.packedGroup 6 0x1c8400d8d7880a7115402c85470cfe1b7c02991e3012b1a0c38f91451e820dfc4bf841f14c60e5c8db833680b3115433f86df00b2151c04c80870492057c0e991e32295021e04c874080b31154341873b0cfe1e4c38086df0ef2026489f9151056e1b9439084f90cfa11f475a89ff1f51014601e804308aa014402c81491bfe00946ce80871c02074c06e8dad0fe623b440983eb025a04a41e8408788aa01640a480a51bfd01666c586830e9a380c01180871bfe016492440878c9238047028a770159014601e804308aa014422a8087004a029404a80ad8cfe1c0436f929304921c841c483f10cfa057c11581650502074c0a68f991ffe3a840e08c8e812b1a0c3a68f25226644dc92481d308fa0252052c4550d061d344e186ff080211f408f829f226d021e33f86df010e052489481d3141a44b2043c649138644aa028c6830e76024c1fd80871e3e1b9423e80511e45021e341874d0126492423e80a5010e448489181d3012b02e492a40878d061d34924841f07fe11f400086af0d961c7c33f87930e021bc436f837f08fe25fc19b8087012a074c98591af0426057c0b381a502d501460288022814b1a0c3a68093249211f41fd8545014a448c2e28023076e08442b0847509b902962cb86830e9a492420f83ff09d2000435786cb0e3e19fc3c986df06fe11fc4bf833706a60d5404a82130e1a1cfc17d87e105c2282c0d281a302d50256330866518a609242f940938126192433f86f1012a448446780bb09710256341873b0cfe1c04372847d04b6021e89880872265024e341873b223e44ac372802300b311f4028c3b7009f18d426e403d80861154027803d00a237bc00d876d1add014622a805100b2024c0938095004a24cc1488a0503a602866bb80171b4102561488127013238440e9919b1c29016622a805900360d2202cc45500b2024e00d834a80b302644998059003635ca02cc29122da2cc48bf8a05048a090411781fd035248cc6c1870e80a31154703829100a238040e9919b1c0901466c580511bfa24cc6b882910aea047c23e8e030a8a1b647028dff234e19f2028c29118fe45fc5028683026a380201ec04f00861154052803d00a20264341873b00b23c5478e84ed1e25016602c81b50132069c20f851704ba440a02cc6830e3e152c02c841f14c610c400d809306fe25fc16e83368127026400f80a080b319fc3c986df0132443c27c801f1f1d014622a90f521fe43ec1bf8c21183a1a0c39d802d21ee172c30490f901f243f201ec45500b200f4341873b0cfe1bc402880951e7e3cc40e98a77119e024c3728a051d9a3b643ac8e34812b0a4405640518cfe1e4c36f80511e8a13e400f8ecc80a31a0c39d8291126645fc50281a10392006c1768e2c807b000435786830e3e19fc37886df013200f404a8109083e01440e981d100363af2084c25d229d025604c8118807b000435786830e3e19fc37886df007a025420f801b02120146502815b02be063411080b1016600d40288336821307240e88eb107ca0afa04ac67f0f261b7c04c9153003e13e47d5403d8d061cec04c8291126600f48bf8a050342072400d82ed1d51016622a867f0d061b7c39d871f012a042409b8c5918ae449c89c856b06fe25fc37285450db20e5c89782bf083e298c23f81c9066e25040af824900b104de22a86830e7619fc380829122fe281433e81a103920bb489241098212097489a410988aa19fc3808291140a19f40e99132814b11540528109024e04dc09f81b584ba445a09fc127013204fc0d3cc2b184e442c07c910e827f1a0c3a68127249211f400d825d0ade3a5c0e88735055904de78e8b1f16463c5c07c8f1a82133c4487f8c21183a1a0c3a690fb21fa03e487c86090b9643dc20f92490d4211f47f6811f02ae3a441cb87dc81f319fc3bd86f10dbe074c98591af0c8a2814572816702d206942d1828d026d029622a80a501f24c448b38127013204640849153015e453a084c127004a006c084801f1f6d042612487210212057a08cc67f0e020a4401e8a050cfa074c8a6410983a63af207cc1270cfe1b7c05682911e7e02bc7a240ad8cfe1c04502867d03a63cf2052c455014a02b489d91390ade4a4c36c83d5200902b633f8701052224cc502867d1d4a07240e992bd2265029622a867f0e02029489782910cfa44b2052c455012a0094341874d249211f433f8701007a44ec08c8f9f252619f475389ff200900f6341874d2492107c1ff84e900021abc365871f0cfe1ea43808291246e00f4240822722fe183c122824106a60d5411781a30bf5025633f87011e4e0a4433e8f24809f010c0278de11bda377c6c380991bca107c04a8de3253e493a04ac0991bca009400f8d98809f010c22a804f012a433478090c3218202646c190c4812b013c0218455012a026478190cf0d061cec86a86e50b9611f430490d3082a18842188e85002e02947be4095809e010c22a86830e9a01c413284550d061cec3a68095083e007c056924f21e61dac7c440ad9efe1dac87040a5848e273204acf0f09da3c12038d0d11e06436494e90ce809f010c22a804f0132430433f86df21ae014e1c4842b07e1013e02790c51e024304093856f00363a0c137869f236a0ab43ab9248809f1154027867f0dbe014c0d390e924ea006c744405388aa013c33f86df003e)) (q (ReplayFast.packedGroup 6 0x107c08980a506d103d601280a5023603d2094c1b303fe11c49908abc823700dc014411386fe298c34192b309ea10e439d871f12b6012c222833681eb01648624085896214cc04289f6801300248b040d98d4600540574093a1ee005469a4065836615c40ce819b050207243d080d9166100a6082802900ca00fc01a4065a19200a401f809280bb0054012402980523c2c0898ed304560174014800d071243c202ed0c90053044c0148ed301ca070c18d8279047a0b3c02e81850c8d017676980e504f208f416282cf0456070c02e8455220a4a3405084b901ea3e82014c11b022604a407281851da6039413c823d071a3b4c0728279047a00a4162928d059e019407a801b200209ac895406580363e6a014ced301ca09e411e82c5059e059411581c300ca0dec014812d08aa1a0c3d0873b03920dac176847d01f64052096cbdb014246142af83068253044c072818508aa3b4c0728279047a0b3c0b281c300ca0dec339867f12fe459c0ae839702b6072415f91128237046c95781128237044c08d8ed301ca070c2b6876704f208f42a982d10b1d046e04c811301ca0594180811b02523cec22a835a825304a4002833104ba455a094cd5b023a351208dc45501ca0c040b2835b2225044e04980352191024e01a80b9141200d401280932225035e08e8df4807f00fc06b4087810e044c66941198306053206bc07d181e03940e1856f0036035c10e4113810e0024652410986f600b2083c0a3028605f207cc025006a03e402c8035004a1a0c33f871f02ba041c05291030e7a0dfc4048b0514c5041e052910a80b300d402c80b9801600346c44059804a00d405c80f9006a016401280350eda208c0078e9a80b319fc0ae910b0eda016474a40f98eda039e0078e90817300d405c8dfb1b1237cc6c18df0817300d401280b90eda039c411911d220e0cf478d40e7801e3a5205dc73d222e145c88140b9a1fe3c4487b833d21e902be005800d1b1500d601a80af001600346c340af947a00d433f86df0e02316c7c38011004902b620f8a72806b009400a803481430a3c5984035815e02b401a8025017202ec050800d1b22052408e8d8c81431db451e867f02ba028205dc0bb001a0f0495c80111afd02ee4ed81a125f608ac0c28b550eda098451e867f079a0e240ae8281202e35dc6478da08173029401240af806a002c33d9193004a4bec1158227051e0a044ed81a10cfe1b7c62d867722e249fc3a68a3d04b61db40c680af0c923ebc00b8eba815f009497d822b001628f40529017015e3acc17f8e2f24d24922057c00b002e3e9c0f18ec8815b02bc0128d8b001a1db405640af815e00d205ac04f157902be01292fb045606145aa800b147a096c5988281051e02947ff8f99191e1db475040a5a5f606143aa8092806b00d405288470cf619fc05791930dbe46c433e8e20815f0e2471040a5814a009201ac00b0cf619fc8c986df18b6002c1988a3d001600d2056c00f1ae102960c28356812b2cc43c7917e8127061497d8b55047a09ec101408b928e45fa043c0050006363a039c76d1d2d01661e1811f257a14d4280845a80a70ea415640358eda00d2021c575016901065028b3122fe072c0e7822d045e47b201acfb7002e3b02012c043006a01040128d310ada09a41734025808200d402180250dde151c26080530a8e11548f18d610ed61c8415440538c0a151c28a40259a46014c0a48d41004a338422a8d470e42005c65c405380b20fec6a28d3f08aa044c0118cb9009e02042e28d4314ee014a02ccca108aa024a020c035008601046908d3108aa006c3b68cb6808300d40218059013201046938ccd193a107c1df8025003e337a020c043006a0164020845500e60a44499808703a60f4c124801b1985021e093801b197d0106021803500b202640208ca5192632b4651841f0612014425381a106f60ba46534041808211540438cd905222ed400f8cc6810f11540438d511266006c65d408786fe0144039cd65020e006c6624041813235646a582911aae092433e91d3116e17c438081a10082354a02cc4551a92348c1488933176a32e4029c01719c1014620f803d888600b201ac043007a00d402882d32181014601a803d00860144029854723c63c2c8788bd7003e3e12029c0990d36439a028c4551bc2014486785790c4e435420b89c321ae434c12491a51d0a1474103811b08fa12bc86885590941014633f86830e021cec86a86e508fa4954140867d21ad00d601e804308aa014402980350af2016433f86830ce61b7c378874d0d3a021c09385790132151c00d826904123a6417f875d186230d488c930b235e022c96c8a0b23be01cc2008169034a0b5c0738340806b010c01e805100a600d42b6805984d237da01ac043007a0144029845500b2000435786830e3e19fc37886df0132151c104930b235e05940d0814d04561a6c3ae91051e3202c41bf8035066d021e04c869b2219016633f87930dbe02642a58779221a025427c84c480a737bc87d89c304b643e2028c03d08aa01440298059024e15e451480a480b3016401286730d3a19fc37886df024e15e400d826905fe0374502815b02be0a24141816904923afc6418c87068101662bc80990a8e006c13480870e423ad2029c45500a619fc36f80590ada02961348e1d015e386202cc7791c3a) (ReplayFast.packedGroup 6 0xa42e5860900ea01140e189db01ca059407780b3251a115405d80d786623c0a05dc0bb002e035c7868f0909f6389a06bc11d052245dc71740bb9d8e047476440b39e4e3c3c79f861d19b101d600080450386276c014805b01ca05940778f111e02333c30e83511e2e0ba414e82bc80e33c241828f32808b00040148071067202642a391e300ea04a406c80450166052c79b8f451e7a30dc71940b39e2a3c6c78e8f17021638a203ac05d00e3000403880750ae206cc4ed86a301661fe47924045836604642b887b7033607740818045059607bc188858f009e15742f340b3800201d40d989db00e200a408981290296364c66b82b91e7902a60d981190ae21edc0cd81dd02060b2c23581ee80eb00d4038c0011b123c4403881b306fe01d433a835113b6333a03ac3a5074638a42cc8f1680e300047888d8900523c0401289db03420dfc9968f170ad6151405286d900b1019626d8f0c800304140008071002a0194072845502ca01d405480650386036a054c07121c202a4000801500e20ce4014854723c60c5a054c06501ca0594000801500e2115403ad0c300360b847494071820a0194769822b000200a42a391e3002a01c403a928d001a107c04983e1091a067a049c01b0eda0c1400f8e4880eb03940b281c301320c1c00d84db0ce619dc8b391b302b643a40e482ed045101c6014806500b600042a391e3002a1154038841f003601d428b90cc80eb1db428b8e9c80e3026419c8093218a1db412e8e9522160f1c15e406580ba00060328001038601c487a80db224901c603280e502ca070c077800100ea036c054818508aa02cc03882e1002e3aba059c065038601d406d8001251a3e8a054c065038601d406d80e501de000401485cb030a18248708d4f04ba450203ac06501ca000403a80a9220210e420f89df06a24b2a054c0ef218603940b280290b9606143048d33220619a49858f8d0dbe005c8f08bed0f0901d6000910680e3000486d90e1083e4b4a000c02900ca00042b6863901ca070c2c7806f8aa6478a02dcbdd028a0aac0a9817f06dd01062b98639038607b2000c06501de0194957806f0082019407281650002436422a82e11d4d0006000806500de070c06d807321ad010603280ef00ca4abc037800100ca012402d8ed3045601c462c8c5721b244bc22a841f014224c402083e1200a1d647cf407180ca00a45ee800100de016c769823703b608ac03990d108aa123420f807123761d0c14083f90d5e04bc80180b280b7005c0e180db00b601cc9468f7c80e70a44006809480df01940778065255e0004039806f000a02ec054807501ae0df474740d7800a360c6028e8909b628f40ef40a9800a0cc43b682a31d6e1d3438f83510152203205dc065000201cc037800501760d4406b841f0d9a145c00b8f8881af070c06d90e88177001419882a309b61d3438f8351101a454c054c41f24d64922037c0a9017634bc65a806f1a4d02ee00683310eda3312054c0a91a4e107c9698d2c815300341988a3d012a1a0c6ac8ce905021d3414292e515d101ce0008065001a02a4039835100f602ec0e180db1d1902ee01485cb04ba0cc43048ebc80e700a42e58073068a32d2054c0290b96003400b80a901761ecc51e86091f0502ee00b800d0052172c12e8331147a18247d840a981524a3466f40a98662136c6b240738eda136c661400180024abc0324001800201940778d31000a43fc0398d8321ed01ce69880290b964304002867f02ba182487c400180ca03bc03292af00ca000403990cd1a42431420f806f056602a2039c00d0d0619fc39d815d01ca070c0b287a103920bb405d910a8003019401485cb000201cc7bd80171d060394304816504ae431a039cd2106a200a42e580e50c12059486384ef07461a52000c0650052172c006867f02ba000400b860900e5000600680010d2200a433f815d0b96039430485ef02ca13547c840af874a1cac39d87490ed1019603280af21ea00d40a59124815f00a408380d701ce041c03280af005237bc08980f92181041e03280e7020e04b401a813502960cf4896412d80ca039c0838e071bfe107c92787450e9a459c38180350ae2132470241079bde43fc19e90f681cf01940738107025a00d209ac14b227504b60a581b313b600a42e5831d0bd2351c1518bcb0e76091c3108f9d002e3a92083c03502963812073c0650052172c30480af1bde43e41bf80e70ae206cc87e89db1a62066c0e48def23ee19fc39d86df0c4228c474880171f15039e860802506b2039a07ac14312da041a06bc1130069019606b880101ea019401a40f5825a035c07a81352205046611a8118826b06cc40089db220e34cc5f283511f1a0b1c00b8e92825b035c07a91031be2096c86140f5805204b406b90c31be22004014803701f1035e06b8035001a019206bc029017203d406b8113026a0dfc09b84f522161cf428b9116826f03d406b8029022602e409a837f09ea035c07a8029022604d40d989db0b960dfc88a85ef17ca0d447c88675002e2fb209ac571036637d46fd83a313b6327c3c287250eee066c0e482fd1bf1035e01280f501ae0dfc05c89db034213d4863800f17da3a5c34f840681af035c6ef40f5805203d4096c113025306cc2b585c5092e05b429180d4822706cc0118129016903d605c802501ea))) (q (q (ReplayFast.packedGroup 6 0x50c08a821505e1016e02b8087002605d4087805b01ca00847428cb91ae23a440ae8ea6810f015c07681730026021c07781b30296054c140822b02820f24598408780ae121c02b813d0026016c0a081630ade021c1e4868302d60cc41818ec082d7208c746408780ae004c02d80870281058e1e481631d6635d465e82b91d51058e0b18eb106623a1a0b1c163198a1ecc75e41638662088c74540879d6e3a2404383308283004c65b8e951ade000c61f8751003a38fa09ec05702ea058c0a08057027a080c9918be90d0e050c0f780a282c705042a681eb05e6058a0a0c56b0216015a02dc54923c603b2022c5c924310096076817d02d63a040118417004a39e40a08e771cba011402c847d08021d1c8d986e51ad60104992836c808b39740be8e7502d63a040118417028239dc022805b196635ac1e4835104f905f60b5869b1d0105ae0a08e7702d600c20b6c059008905ae0128e79091a05ac6b586e50e6e46d49248e2482d739cc71280251cf21234924874d0e0603bc76984c31ce105060a08e75004a39e47398e7f1c4a107c0b691b9263a05aa0b6c1271cf6009473c879301da023c74083a702d7007c71d4141804a39e473f84391c4a107c1ff816b0e8a0504659416b804a39e400a8e7500224acc71d416983422d0a0afc15f02b200040128099002605a40b58ea71c6a3b046628e4906a20446220824b022105ae0008025002615240b580991ca638dc65785131cb20d440dc8e4e82d70a4c0008025002611540ba819502a105a600080250026056422a85491d3a39445a181a11042144c741415f80020074012415d80060cc2076c15d01da0084751415d9cfa000473540ed81da391473580011cfa004c660845506a21dc42208ebe821f05d45e340ed9cd6000400e8e7c804b00c40ae8e7f02b23a04739815f1c9a0a4c01f8d6b1cfa172c01286091c4a0abc73d81010c8a03b423e8415021e4a84477415f82ba0ee473e415d9cfa056e71285cb001a026473a8e770c12203c73d415983e203e473e89c302b206b473b415981f239f44e18e7b013239d4712800d0d7105361478b0882971f1c0cc8b3b03c1051620b8023255504fe2a287f109761404421411b84a6046a09bc473085904d62e280808263002c6ee412fa5f606142e98566820715fc1778102825b0004019410d821a40a2094c11f094a04c208ec175020d046e12a8142821748640ba85c9020f080c5f482ba819300ec80f4097800240f4000807f207615ac2a286d9206e09240328001207e01fc24684390a8a100c0e3874480cb025c05f80c9000240f481b865f00c9032600080c9012d02fe000807f017e15cc083810b000201fc0188599036e216a085c0010ff241ca083c001006216640db836303d2086405b85730046105c42d80010e96112a05fc0010191025e0008107017e025c14b4109817e042404bc0bf000200c41b1859903d206dc10c8dbf016e0dfc3249051012e29ca05fc001021a000401881230af602fa084c001052d041e0798001050e00043bc903a817f000417b801520de02fc3fc40658002019403f410383ca182a07cc001006103d629f853d0b5103ae075882281e7000481940eb865a0cd416a40e78016036e0068d8481b33d5406c81051ed103667aa87071eda3dd4198869b1ef1035e1d193308177426c52d907a8173463c37c40b3a13a008c850409d800201c4049c01b0061022e093809902b101c6000904100e2000403f803700022dd4412904480e30004824406fa0c2019621c871505aa25941e7874480bb15ac0f687bd057d011e5a886830cfe0e5c39d86f102121ca201ac001016d002630482968003000401f8008805306cc536930503fe179410b82350a7100260828008804b06cc536856f0b96144c0a4831908de190431f8bb903dd002602e803500123c04012802900de3c5a014c25b1b1100960148025008a00042b780b9008e12bc02c404786323c0478e82b1011500260128011005200240118001004a011402c84af093e10b423b84730a620034186800f013a011c0b280652182432c41190c480cb0b843b28b691d3501662f182ef24a90026006800900b2430486590c5083e4ac2022c18101e9002601280010052172c02292fb13b608ac0d080651bbe3f7c342832f0011019601280010052046c4ed81a10b960114006806480df00a402c85c90cde0002032c6770cfe45c40ae82f90419011600880ea80030004022806f002a019407780e51e0a11540b282e1003638b2032c04500023c4c032803480df00040228f131e3e01bc01a80e502ca0614668835100e23ca43568f2e80e300040228f1f1e2601bc01a80e5030a33441a8845502ca070c78280290b96182479581d3261603cc36f808923c208ec030863306f610c463c833680df00040228f1300cb052c797404580520114769806f002a000403880ef0456151c8f18455251a019404c833101263ce203ac3430ad617540f6407180de00a42a391e3008a016c00a809901de00047808ccf08aa3c5478e848d04ba2d340ec8f1680df00a402281c301ca01c403787b480e302ec03a8001008a070c4ed80e502ca3b4c11580ef01b202cc22a807101ae115408e8f07199a123428b8351065e082a06cc1c300523b4c2b581ed0baa182205dc0450386039401480bb0ece154c3da40bb8002) (ReplayFast.packedGroup 6 0x3ac6b091450f66455204dc04f067215b404d85490076121c06d80130216490c06bd1131bee441415c8d38816b270c086409b807200cc027805981d6424a01cc04f0136016419c8039006615b484680130216121c06d8d35221637cc15c910080b300e496d856d01ae486408585c900b205d40598b550169036e0ba801311da030c2c4814e81af00cc02a8149096a1fcc85780cb9386113a027c033009d00e601d80390067032c00080330c92151452090668067000401980cb068e026c01740cb819601bc0008d0b019f003c07c40cb81d601bc2b680f90002003c1958d0080df000401980cb0ada033c82782c320be008c20b806e819f0004019838a819703e4000856d01960194818861100fe1932065c0f90036001c33f86f101f200042b680cb004618e420b83e108fa4954140818f032206840e981ed05ed032e003800120aa0d4400b87511ec501660dd81710e5d015602780a500aa032c03092550502016406b816d1032033a06bc04f00c2032c02c925505021154067c823166208ac769902c80b3032c030925505020164292804f20fe033677b800d004645fc33b81a123662af41bd8393232e04dc21681472159032e03084b3028a128c23e804f0b92008c31c842d08ea178411580cb1dee00340668f71002e22ac01240cd84da2d3468b83a50279032e259814508fa10043a391b3009e0dac1b6837b074a2af401281c3001e005c5e983e91ea9029e957845480b3008c6368427014d015602a8039013601842e48639016201640a182350c02178202ac0cb001600e4052804f08fa128c259814506fe1b9439887370d2e1c6c8da8061066e100401180b1069a0d4468b842d0342061423b85ff00a9032e052804f019637546c28c6d0862003463e8025001e186464d40cb8072029402783fb2566365c03080b10376070406d8161004a323c5ee80e08073013c03f864900720132027c04f0a8e013c01080c7a3c60182027c04f0079030e2a48175037a0d842b1404f8ada0114027803b036607040dd856d02ea042c05980b5803205440fa830b047902ce0ba8453003a083c0a840b1816a008a027cb43007500f681180b12132013c6e8803f0386029484e8ef3157a0dec01e404f81621814059804f014902ce84c80411de502c62598c6d00c2178c02c850724c1029e2b686390db249542f18507018e061c07a40a38b26163c1f98aac813f0004030404fa1421fcc25a8579213a1674921404186fe00f684e841f007a422404f802520464284020819725d619b410c82a508c637440d081ab05ea1ec405181811a2501068509089013e009481183fb20f6010485083631da6032c059804f026a426a020d07b019615b431c909b03da01049118754813f003c68980171eda2f5c84f4089813a4222039c01500e6343c093800321021a0c3ca8061011e42148439079074e098a039c0a50a8e029c030848d23c6421a033c28101f603f407f811700ce0884068406180c2427400a8d1b00a642bc8488efb21762f5c00f8f7480c3014c85780eb2175014e06180b12106014c85a8649217a40ac198909080a740ac058908300e6014c0528061213a42ec01f8dd9001642440a490af011a033401240618162420c0398053014a006c01281d5002a346c04f8007212237643e882ad0a763f62029c0cf1a36018406b909d0036014a030c0cf1a36001c029837b06fe376407281c300c20594044801b213a0e8c1a8858b0f09033e007805380a6346c06792af1bb1033e0298d1b004a02c4841837f128e0482029c0530f664272029c073004a001c05890830752014c4bf8dd906f6151c1e591aa80a707540294073a17a02c48418efb00e64242066c01b01d64272061c00d1df502c6082902a814b4094036c0a5214e01b485192af214e422c68a8115000e425c00d80b114023bd4854822b083e2854401406d8132425c03689db028101b603680a5211642ac04c9097036241f414880cd028101b603680a5814a374a036c099212e4abc03640a58092002c061907d025e428c067801513b64bec84b81a1059a08ac84583cd04c20a0414892b3097242ac7b780a5191e42940468024819f41f408a9097019e3bd2061c5710366276c68a8141212e030c534413d801e0092097d08b0132425c6e9813d0016276c0c292fb034208ac8548519231a3dbc14880172156009432488e72149030e09780c3214504be2e590a68187422c2c18dd3000642a40618823212d030e4018ef50186425c00a8d1517ae42a2061cef5214e409421d853f2152092c0618bf9069a04bc08a4141827a0454851413d9a2a0d4400390a9214e172c304908b1dea345419c811117fe3dbc095c0870233005c01241159a2a0d4477a841f05aa42a2036c06d24e63bd2036c71f0e56345403690a309c242a2036c72b0b9234541a880070c6610c42088417084e0cdc036837b0b8e0202067c099214600340c4908b002a3454853801b016103360c2918c8163009483e8ef50d061d3420f83ff016245fc4738291214a42ac3bc90a90872425a058c6830e9a409420f83ff0862068408c867b0d6219fc5ed8153029e12e4115823702fe46644c280b101463dbc11f80cf02560332076c1f92135021e04390970752426a043c3ad074a429202dc07f2045015e02d80ed00ae057c24e817302ea2d0c0728b5502a2)) (q (ReplayFast.packedGroup 6 0x1dc0184083800204b403180310252009a01cc0690072020c0318031004e0524094408380c6024404180a12101020e01c809100d2010c089856f00c6181484283f701060e5c0a689f71f9902460488043007201a405080af0226002c19840af9bae044c14880831bb502860988068812301a401f803100d200e4031807785c6009a01cc3fb00720264031907b00d201dc245809506620264078407780d2010c04c8dd100160264031907b00ee0a4433f870101e501de04c8149214101a6021809900d201dc0579023014202640708fd11ba2002c019809081e731ac84f40e18132374407080030f35038604c8d13051e427c1258c14814302bc034809900ee408c0798099066242840708ed304560282079c069013202bc078c00d1de502be0008069013200c4007813b00d201dc02181150002026482a803705ed01e604c9139006e44d203bc06900c6026483d809900c603ca034c04300ee01e403180691a1e003c057800f004a19e405240af814a00941d280630d061cac133908480f301dc031809680ef010c03c80770002018c013864920ea000403180270a8a091c1489237185a06bc37d87010dfa07240b291730f1a46148b881330f12418203bc00100ed01e603080a500d2010c2e5803700f204d41a2813d1a3101e62e580a50f7e0e8c22a800f02b602bc15081d5064647543e188a5032201e404a8281022e12cc07e4069808603c403480370242001c2e58673026a45cc1a88139216d01a6021809f00d10246198809480d340ac031809700d22f045de8ee9048e00144c280e3012103c6036905f00ef00dc03f404380ee010c078806d1eb903c603b804300c63dfc01d810f03e23e9202ac5490fa9010e02a8841008501560a48043007601540878fb480ab018c7c24043808601840008f628087010c02a80f10243000403f40f18292010c02a80631ed23dcc7bc8291004e0ee42b7803f1d8a3d2407b8d9701e23dda089c149012901de031812f00ee3e0c01b8f8480ef04bc090811300ee0cc409b81f11f6104de01b82a71f6904be090880f00a904862a7811380ee0004383805500c200dc4078f72821f05d41ab407780aa018c01380371ec5015604c80631efa015403b803b02ea0d5c0f88f9e80ab0fec02a40ef81320222031c041000200c403180ef00fd018e04c8041000200c4031810591360a5a031c041000200c41fd80990ca6410414b8577098e005c03140efa4b607a40a040b58082000403ec03100360a5a020c041021e00ec020c105008204bc052807d072e0e941d1802525c2048203ec10500fa20640a1812f014a2d44077407d825e018405a807d012a4bac08940b580c201f405a809480fb05140828605025e02dc5e98143008204dc09780a5001e004401283d900f905160a1812f02f602920a1c105026e0132077c033012901060778ef3026e426409780a5007a37441bf8041015a3f420a0c5450ece040a09bc0530132041402d413587462d34118916281f709fc07d413180860182097c12f021e00ea097c10500624bb408641258cde3be202fc455074a00cc02f852f0249017e2d58fdb1b4e0dfc02f41259a2e07dc6ea4121807640a2084c7f302ad021e0439324817f02fc084411594ee0272085c03303f5038e943809c815347a404e406d800201b2034c069006102568178061012a347c00a89db25f642840d081b30456425484382611fba02a405283b9217e03ac85940a9a05e025468f92af1bba04c400a90a10216117485c4095821642e405480a50f660252054c10b21720184817803f0ade37740908a690a86428405490871016045401290b301c603dc7ee8eff08fa47740a69094815306cc0549305004a07240bc41158ade048453481148243018485f85cb2166425409090a1003e3bfc5eb8f78824301842e590b3217e0d4416a841f1dfd042e03085450ad61b64859810b014a049c08ad0bf01d64282085c5c5205e042c68f92fb030a0e14304410b8216025604a90a081ab0d8c33f897f0de20e5c02e872901aa138c403410b8f6642e42b58115021642ca08ac0eb217d042e2a286d900c103fe0ea83a30c5e101c19488e6812b006c00a8d1f212a026485980071dfe107c01880ff0cfe0f8423e8bdb012a3f7400f80671ef103fe84380ef8036041401840e180663f4206dc03b2045034620b827080a700dc02940cba0a2000484c4091800a091c4e680d1176a272c21f812505b2059c0484097800240d404b9030818f00c414b92ed2065026e7f68a7321e901f603b8f6f1ef238ec7b8830f1eed01de06c8f6a80ab0004031404f83aa0ea447380b90e2201da01ed089204601f40778ed3014a41ec779822b083e16147e8803d0da2428201cc04d0132408a014c0290a8a031a014c0e707f600cc03080391fae013c01992b31e9200cc19c83fb00523f347eb80551f9d013e0198da703f6029405b828106fe0e8c05881a10366461c7e6403980c2008c20b8039009e4a9c052404f809e03ac85b404f86720fec014804f01d6008c20b83e921263ddc02ac08d0231013e075908480730184011841707f60ce46eb804f014a00e46e680298052016a027c8351bb500e66eb80610046105c6e783e9011a04646cb4033806600e40308033013600e402a87f3096a032a01cc039009e0ce42b685490076036c009810b2486) (q (ReplayFast.packedGroup 6 0x18c87d8055005643548008033021e44e2031c0012139013e340804e80ab018c02a90fa80c70024031805501be00ac87b9315007e0fe487f8def06ee3c42031c08900ab00ac02a800120f6002401590d1018a017e00e8f7c80ab0d8c02184550f35014e07c8009013a00040df90508087004c06780a500260224009802b20f6408c4ed8185231a0a04148828f012a3f4425a80fb11d900e692d81e9020500ae015804100020414018402b805601040009040805700240208155019601040008189005601940188dbf20ae41640e68017105900ae01580410002413a015c04100020624063402783260422011c09d211d003601f80768013009c00080230132003484f806320f603bc00490a1052200e403085cb01a6182484d802b082a113402180250f3a1f5c03683970ade0eec1b84043801a008c03c80ee8057003404c8023004e000403085cb0c12426c0778039213e018c83d800921420a4423e929b01da0462013c00d00d1008e01d8063001a026401180432181008e04c800d008600240158027077243d422890f921fa43fc00c8023168500ae021800d013243ea013c0270ade0264006804305b643ea013c0990086003401384871bdd009e04c8043001a43d47f6800900c60fe487f80ab1e210036006802b007605540138054806f0004073402b801a00ac0008061006e021a015c00d0072005c018402788a20472006c00d004e00ec015811d222500ae0068027007602642e58451002605d42a485ef01ca1f541a88df522060dfc33a801917d9009e04c807100a6423a006c09900e2009c030809900e20024778800d012a00ac40780a50ade0c6484980f71f9e191423e846c804f004c0318597004e017c01f856f00560024040805705b634e44058df681030b6c22a80630166072404280a080bf018c2cb80270056017c00981751a6603946f8880b0032015a02fc0630b2e009c243805f1bee004c2e584550269017e2cb823906fe0d3456b84310026018c01380d70b960b6c53281bd0822176c2c0402b8132018c038903120f243242e58451002605d42a487d5218e348407290c306a208e46ef402383421ad402b40098056002400081f1030a4bec03087090046109c0b680e90b8e0d742b4402b805615b42e680092432027a015c02b095e2c4c38b80a8805700ac01c8455001200042b685cd006e4864052908f0d7203ba015c023084e18e4238856d0b9a0024000806301320f6c2918391015200dc015847d0146068490c80a50b8e02041bd836b0e76475400b815900be02ea004c5cd01320022054c023084e18e48f184af077603d401540a1a2363fd431190c8810f048402ac04300c601548408063010e343c003835100f20b1c0124087802200e202ac03900aa004422a40558072010c0438055015204641de87cb08620282054c0111a31015602180a5013201e401280a900aa0c9c03d40a9808600940318027001a115477c89db034203fa043c03900860264003835117fe021c09540a196260252043c0070086018c01386830e5601e401280bd0cee1b0c1a887710862018401f83b90b9604946eb8fd7082a0404147891e80f3005c01c4055814a021c4bf4043803a00e601c803b090e010a024c24b007615240ba81510456089437d91730f1a0122021c0430a9e00e2024c24b0265010e01c804900760154021867322e601e40ba80a1015202bc2288106815f018c87086772366018c1bf919721d9028601c81f1009200ec0ba80130a920154021867322e619fc3c986f100f2013c198823f026645246b2837f0f6603548ac40558086012433991730cfe1e4c3788039007601542a48175009e213c198823f0ade0b6c099915a80ab00e40508054815319fc3c9803b0882092c09c85f5069a1fea050c049008619cc8b9867f0e0200e403185410b96173400980a11fd243c42208c6b0c6610ba050c06313ee0e5c13390f080f301e401c8049008619cc8b98063002632741a881391bd501e633f86f1007200ec0ba804f047e00e41f1803a809f114c3de8b42809300e400980990092018c03c8de1009e01a40a48e07010711541984079809e00fc0344067821e381a027c04f00c6026401c80690092121c6f0404f8092010c04c804f01061154650925d0e02019c6d6828f18d63812033c0690092026419880331c0d013e0418039003201e402184550142013c02b8038809f019c01c806901321154339869d009e3ffc0b487ec80cf00e400c809908aa19cc34e80a900ce3c840278e2a8153350c0278cb880cf00e403480190086019c0b4917e80cf0264148806708fa12cc5a6913507523a9a050c09922423a7c69f8a470fa21f2c25c91270966019c78f407980f2020e009803880f300dc031809921aa00e422a859700d20a9c198807880d3026414b803720a9012602481f100710126031809900d2020c0508e850092026403190cf05360dfc05c90d3006e4352050c0190071020e03180690132012414d8039008619fc38080830962004c69190d718d6019c781408380c601a404c8049053619fc380804307f231ac86b4069807201a4087803a80d3026489d809920b200e4021824b002605d46a4800307c500e602180690072020c096800100c60264819803120b202a417b811f09623efc26680e2812300c408f8026810701a4041803880ef) (ReplayFast.packedGroup 6 0x1c000800f00220054001800d00ae0024005823f002e000c00984550cfe0b1c03d8bff0de20e5c00280192202442c0ba805d0406174433740198026115400c4005800608fc00984550ea203ac0028019930a08ac933400580263e5488a811b0009005e00580090006004c22a8351064e19fc34187010e76012c00b8d351a9648dc98a8d58802f004c001835108aa03ac69d800b01d619fc380808d246e35744e18d64801b08fc00e80090016004c22a867f0d061c043a6871f002e4acc673825116be2d8c7c983510e320ffc1f083370662003424d40178012355479a8fa906a2134c8a8401580420002008c0070002002c0098455009d003e00c8000801b45ec005400585d217140614001800e0014004800d000201840088ef7001600040528015001e00cc1278ed0801f00040078094802b000477840118002029400880330ada09a40018015002e0c4c7e74017801615b413480030066093c0758fda802b002c004810b0502000401980a51faa42343f680cd034202c2008c009000202546c1800f211900360538036800b001c006803f006e00140088001000600540758efc802b00240008ef6802300040938ef90016000400d80250f963bc2002c011001615bc093803f0002006c00a8025002e107c00f82911b9e34440028022803f002c093801b004a005c00f8a470045007e19c80271a3a291400f40278016006c012812706720a8c523874d216e4c7400fc01f01b1005e004800b211a1f2c85640118012000c000800f00b24232007c33100150036004800b000e0004030809524e2151401f8033006e00340018029215a3f54846828f2162062c7b88017004d0036003800100c2023c04a40078012002c003803b0022003c0528033205e00ac0268edb05d6014454e800d0e5900ae01d810c801f0044003800e802300ec003801100763ee4004800b009a123c01d8edb021a23fc0568739249100460528011006200ec00d80610006016c0488c471386171400484d7027d003e018803b003600d402d400d8de246148dc81770059001e00380090016027400680c1000600bc018800f072a3414406839700560afc01981c901ba3f0a015c00b00120274018800f072a41ac148802a801b00440458003001a0024005809d025a41ac1488031124a00ae5da81e6800f00ac01880070036000c03f803587860422015c02b0126000c0759060800f00ac04e8093000600d406280eb20c20044004800b00fe151404e8031025a02442ba83c3188e135c25d85010b76072406e8007002e003c66d40358022002c04e8035025a02447e5847d052246f47e4402b86c600ac01885f7001600c403e801b000603ac019804720ed00ae189803480230624005c00b002200ac020800100fe000c00a800b00820004008833f005700ac020800100624bb422c8041017e01040008039006100ae02080010062003c67f4011801601040088003000200c409180b480230104000803100fe07a4000807f261a2032005c04300020114777802b008601140058003002200046878351083e00f2022c00b000600ac022801d00923b1c3558f868093010c0ba815104560124022800b000600ac159841f1e02133c78640498022012400e8cde809300ac00880450016000c42a841f19990116008800b00060d4400e8d2119be01246964043806203240058003005640c404b801702dd004602180010056004c0088f6925f608ac7779079083e28548424043801e00c2005c0210126000403080930002002c6e680151a1e001c015801b004a010c05281c31da6151c03a91e3210230dc04a404381260004005803f1b99002e0498001001500f616a90848057002481b800120fe004c0158009206e000400e907e8057002469390c51f0200ac00183511e0e0444874402b801240dc000802120fd009e523802480170024020807320fd000e004802700160d8c001802b206600c4828809d001e340482a803d20b201bc12780b6807b00240018031001e34040039051001612346428ee08017002c013c00301b5002e0018053209d000e01e80031bde00046e880431c06019c004803d000637bc6ff80271bfa010c12780331b59000e004805f008a00040018061001602540008003004e0294022833d1de5002e0008027014a010c019824f1fa1000e00580450086009c00985490662000c89391e322450116004912b001600240009099008615248f18331225d000e001856d008a0dfc0018033200202b4791400380c601540018043066201b479340638012017e01390f721ea0dfc02f90ff067a3c4202fc009004e43dc01980d1013501566988043001635142a4833123c6352201ec0090002121c01e9098808700ac86a800900564344035800900564344000907b004e433c2a4817523c6039486c83331bc1009e000802b06c6010c02a806500c641ec6918fe1218200cc86c90d71e0605d401390d309e6017a031c06300d200fc6f7406980c601540388fed06c6010c698806900ca05d42b7802721f2001400c8e90800b00140ea8c850eae0ab2038c08900c7018c02a800100e200cc98a8fd080e301c41b18043010501c603483630086019400080951a9201b689d8bd7003a3e7a034c05500023bcc76a8f110066043c7934065801243dc02a8ffd001200ac8688001213200cc087912e80c7)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32859 : (runProg 6 (evenMask 217) (s32859,get4 s32859 0) p32859).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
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
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 60] [63] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 60] [63] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6283 := (m.poolC false [10, 57] [63] 0 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6523 := (m.poolC false [24, 57] [63] 0 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6703 := (m.poolC false [57, 58] [63] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h34 h50 h67 h74 h89 h98 h116 h118 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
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
  have u52 := (R u50 (R u49 (R u34 Z2525 34) 49) 50)
  have u54 := (R u50 (R u49 (R u34 Z2528 34) 49) 50)
  have u58 := (R u50 (R u49 (R u34 Z2530 34) 49) 50)
  have u18 := (R u50 (R u49 (R u34 Z2532 34) 49) 50)
  have good : Claims4 f s32859 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z4814,(R Z7458 u58 58),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u32 Z1209 32),Z5603,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6465,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u116 Z3093 116),Z7005,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R u67 Z344 67),Z5015,Z7574,(R u67 Z344 67)⟩,⟨Z1466,Z5956,Z1466,Z1466⟩,⟨Z2301,Z6700,Z2301,Z2301⟩,⟨Z3326,Z7106,Z3326,Z3326⟩⟩,⟨⟨Z676,Z5174,(R Z7705 u89 89),Z676⟩,⟨(R u32 Z1638 32),Z6140,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2430 112),(R Z6797 u18 18),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3560,(R (R Z7227 u74 74) u89 89),Z3560,Z3560⟩⟩,⟨⟨Z1029,Z5359,Z1029,Z1029⟩,⟨(R u34 Z1937 34),(R Z6307 u89 89),(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u118 Z2764 118),(R Z6902 u74 74),(R u118 Z2764 118),(R u118 Z2764 118)⟩,⟨Z3827,Z7336,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z4860,(R (R Z7490 u18 18) u89 89),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1255,Z5689,Z1255,Z1255⟩,⟨(R u34 Z2151 34),(R Z6499 u89 89),(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨Z3150,(R Z7036 u123 123),Z3150,Z3150⟩⟩,⟨⟨Z405,Z5066,Z7604,Z405⟩,⟨Z1507,Z6002,Z1507,Z1507⟩,⟨Z2330,Z6722,Z2330,Z2330⟩,⟨Z3388,Z7141,Z3388,Z3388⟩⟩,⟨⟨Z742,Z5204,Z7772,Z742⟩,⟨(R u96 Z1656 96),(R (R Z6190 u74 74) u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2473 112),(R Z6818 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3642,(R Z7261 u74 74),Z3642,Z3642⟩⟩,⟨⟨Z1095,Z5402,Z1095,Z1095⟩,⟨Z1988,(R Z6352 u18 18),Z1988,Z1988⟩,⟨(R (R Z2808 u51 51) u53 53),Z6928,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,⟨Z3866,(R Z7374 u58 58),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z4899,(R (R Z7513 u18 18) u89 89),(R u67 Z174 67)⟩,⟨Z1362,Z5727,Z1362,Z1362⟩,⟨Z2209,Z6570,Z2209,Z2209⟩,⟨Z3207,Z7060,Z3207,Z3207⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5100,(R Z7634 u89 89),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1534 32),Z6053,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2347,(R Z6745 u58 58),Z2347,Z2347⟩,⟨Z3443,(R Z7172 u123 123),Z3443,Z3443⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5259,(R Z7813 u123 123),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6242,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2515 113),Z6849,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3684,(R (R (R Z7290 u58 58) u74 74) u123 123),Z3684,Z3684⟩⟩,⟨⟨(R u118 Z1139 118),Z5529,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2018,(R (R Z6391 u18 18) u58 58),Z2018,Z2018⟩,⟨(R Z2865 u52 52),(R Z6951 u18 18),(R Z2865 u52 52),(R Z2865 u52 52)⟩,⟨Z3883,(R Z7403 u18 18),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4950,(R (R Z7544 u18 18) u123 123),(R (R Z296 u66 66) u69 69)⟩,⟨(R (R Z1412 u89 89) u123 123),Z5824,(R (R Z1412 u89 89) u123 123),(R (R Z1412 u89 89) u123 123)⟩,⟨(R u48 Z2253 48),(R Z6618 u58 58),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7084 u18 18) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z621,Z5137,(R Z7665 u123 123),Z621⟩,⟨(R u32 Z1579 32),(R Z6104 u74 74),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2387 112),Z6770,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3506,(R (R Z7206 u18 18) u74 74),Z3506,Z3506⟩⟩,⟨⟨(R u67 Z968 67),Z5298,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R Z1866 u98 98),(R Z6282 u58 58),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u116 (R Z2675 u114 114) 116),(R (R Z6881 u58 58) u123 123),(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,⟨Z3735,(R Z7316 u18 18),Z3735,Z3735⟩⟩,⟨⟨Z1185,Z5564,Z1185,Z1185⟩,⟨(R u48 Z2044 48),Z6436,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2994 u114 114),Z6973,(R Z2994 u114 114),(R Z2994 u114 114)⟩,⟨Z4763,Z7425,Z4763,Z4763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4822,Z7464,(R u1 Z40 1)⟩,⟨(R u32 Z1216 32),Z5658,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2115,Z6480,Z2115,Z2115⟩,⟨Z3109,Z7009,Z3109,Z3109⟩⟩,⟨⟨Z353,Z5034,(R Z7579 u89 89),Z353⟩,⟨Z1477,(R Z5964 u74 74),Z1477,Z1477⟩,⟨Z2307,(R (R Z6704 u58 58) u123 123),Z2307,Z2307⟩,⟨Z3333,Z7111,Z3333,Z3333⟩⟩,⟨⟨Z689,Z5184,(R Z7711 u89 89),Z689⟩,⟨(R u96 Z1643 96),Z6156,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2434 112),(R (R Z6803 u18 18) u58 58),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3595,(R Z7234 u74 74),Z3595,Z3595⟩⟩,⟨⟨Z1042,Z5374,Z1042,Z1042⟩,⟨Z1954,Z6318,Z1954,Z1954⟩,⟨(R u118 Z2776 118),(R (R Z6906 u74 74) u89 89),(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3831,Z7342,Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z153,Z4866,(R Z7497 u18 18),Z153⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5695,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2168,(R Z6506 u89 89),Z2168,Z2168⟩,⟨Z3155,(R (R Z7042 u74 74) u89 89),Z3155,Z3155⟩⟩,⟨⟨Z475,Z5070,(R Z7610 u123 123),Z475⟩,⟨(R Z1514 u89 89),(R Z6022 u123 123),(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨Z2335,(R Z6728 u58 58),Z2335,Z2335⟩,⟨Z3395,Z7145,Z3395,Z3395⟩⟩,⟨⟨Z761,Z5217,Z7778,Z761⟩,⟨(R u34 Z1725 34),(R Z6205 u74 74),(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R u112 Z2477 112),Z6825,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3649,(R Z7265 u74 74),Z3649,Z3649⟩⟩,⟨⟨(R (R Z1121 u18 18) u54 54),Z5413,(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨Z1993,(R (R Z6359 u18 18) u89 89),Z1993,Z1993⟩,⟨Z2818,Z6934,Z2818,Z2818⟩,⟨Z3871,(R Z7380 u58 58),Z3871,Z3871⟩⟩⟩,⟨⟨⟨Z247,Z4910,(R (R (R Z7519 u18 18) u58 58) u89 89),Z247⟩,⟨Z1375,Z5744,Z1375,Z1375⟩,⟨Z2219,Z6586,Z2219,Z2219⟩,⟨Z3224,Z7067,Z3224,Z3224⟩⟩,⟨⟨(R u67 Z547 67),Z5108,(R (R Z7640 u58 58) u89 89),(R u67 Z547 67)⟩,⟨(R u96 Z1548 96),Z6070,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2352 48),(R (R Z6750 u18 18) u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3449,(R Z7184 u74 74),Z3449,Z3449⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5265,(R Z7817 u123 123),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u67 Z1809 67),Z6248,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u116 (R u113 Z2605 113) 116),Z6855,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,⟨Z3703,Z7294,Z3703,Z3703⟩⟩,⟨⟨Z1148,Z5537,Z1148,Z1148⟩,⟨Z2024,(R Z6398 u18 18),Z2024,Z2024⟩,⟨(R u113 Z2924 113),(R (R Z6957 u18 18) u123 123),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z4734,(R (R Z7409 u18 18) u123 123),Z4734,Z4734⟩⟩⟩,⟨⟨⟨Z300,Z4977,(R (R Z7550 u18 18) u123 123),Z300⟩,⟨(R u32 Z1424 32),Z5834,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2260 48),Z6627,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7091 u18 18),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5144,(R Z7671 u123 123),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1599 96),Z6112,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2402 48),Z6778,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3515,(R (R (R Z7212 u18 18) u58 58) u74 74),Z3515,Z3515⟩⟩,⟨⟨Z997,Z5306,Z997,Z997⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6288 u123 123),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z6887 u18 18),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,⟨Z3759,Z7320,Z3759,Z3759⟩⟩,⟨⟨Z1190,Z5571,Z1190,Z1190⟩,⟨(R u48 Z2050 48),(R Z6444 u123 123),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3005,(R Z6979 u58 58),Z3005,Z3005⟩,⟨Z4768,(R Z7431 u58 58),Z4768,Z4768⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z4839,(R Z7471 u58 58),(R u67 (R u65 Z116 65) 67)⟩,⟨(R u96 Z1229 96),Z5666,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6485 u123 123),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7018,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z366,Z5053,(R (R Z7585 u58 58) u89 89),Z366⟩,⟨Z1484,(R Z5974 u18 18),Z1484,Z1484⟩,⟨Z2314,Z6713,Z2314,Z2314⟩,⟨Z3351,(R Z7119 u89 89),Z3351,Z3351⟩⟩,⟨⟨(R Z720 u74 74),Z5189,(R Z7717 u89 89),(R Z720 u74 74)⟩,⟨(R u96 Z1647 96),Z6166,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2456 48),(R Z6807 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3616,(R (R Z7239 u74 74) u89 89),Z3616,Z3616⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5390,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u118 Z1966 118),Z6336,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 (R Z2783 u114 114) 118),(R Z6913 u74 74),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩,⟨Z3855,(R Z7349 u89 89),Z3855,Z3855⟩⟩⟩,⟨⟨⟨Z159,Z4882,(R (R Z7501 u18 18) u89 89),Z159⟩,⟨(R Z1330 u58 58),Z5702,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨Z2189,(R (R Z6521 u58 58) u89 89),Z2189,Z2189⟩,⟨(R (R Z3179 u54 54) u58 58),(R (R Z7050 u58 58) u74 74),(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩,⟨⟨(R Z483 u9 9),Z5077,(R Z7616 u123 123),(R Z483 u9 9)⟩,⟨(R Z1518 u89 89),(R Z6034 u74 74),(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨Z2339,(R Z6734 u18 18),Z2339,Z2339⟩,⟨Z3417,Z7151,Z3417,Z3417⟩⟩,⟨⟨Z771,Z5231,(R Z7791 u58 58),Z771⟩,⟨(R u34 Z1730 34),(R (R Z6224 u58 58) u74 74),(R u34 Z1730 34),(R u34 Z1730 34)⟩,⟨(R u112 Z2481 112),(R Z6830 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3661,(R Z7271 u74 74),Z3661,Z3661⟩⟩,⟨⟨Z1127,Z5453,Z1127,Z1127⟩,⟨Z2002,(R Z6368 u18 18),Z2002,Z2002⟩,⟨Z2834,Z6942,Z2834,Z2834⟩,⟨Z3875,Z7394,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z267,Z4917,(R Z7532 u18 18),Z267⟩,⟨Z1385,Z5770,Z1385,Z1385⟩,⟨(R Z2236 u123 123),(R Z6594 u123 123),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3236,(R Z7071 u89 89),Z3236,Z3236⟩⟩,⟨⟨Z567,Z5122,Z7653,Z567⟩,⟨(R u96 Z1558 96),Z6076,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2362 48),(R Z6756 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3464,(R Z7189 u74 74),Z3464,Z3464⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5271,(R (R Z7830 u58 58) u123 123),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u34 Z1822 34),Z6260,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u116 Z2659 116),Z6862,(R u116 Z2659 116),(R u116 Z2659 116)⟩,⟨Z3708,(R Z7305 u123 123),Z3708,Z3708⟩⟩,⟨⟨Z1160,Z5541,Z1160,Z1160⟩,⟨Z2028,(R Z6406 u89 89),Z2028,Z2028⟩,⟨Z2973,Z6962,Z2973,Z2973⟩,⟨Z4743,Z7414,Z4743,Z4743⟩⟩⟩,⟨⟨⟨Z320,Z4997,(R Z7563 u18 18),Z320⟩,⟨(R u32 Z1431 32),Z5853,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2274 112),(R Z6643 u58 58),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3317,Z7095,Z3317,Z3317⟩⟩,⟨⟨Z654,Z5153,(R (R Z7685 u58 58) u123 123),Z654⟩,⟨(R u96 Z1604 96),Z6121,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2406 48),(R Z6782 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3524,(R (R Z7216 u74 74) u89 89),Z3524,Z3524⟩⟩,⟨⟨Z1016,Z5328,Z1016,Z1016⟩,⟨(R Z1918 u97 97),(R Z6296 u18 18),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6892,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩,⟨Z3763,Z7325,Z3763,Z3763⟩⟩,⟨⟨Z1196,Z5577,Z1196,Z1196⟩,⟨(R u112 Z2067 112),(R Z6450 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6984 u89 89),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,⟨Z4775,(R Z7437 u89 89),Z4775,Z4775⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4852,Z7485,(R u67 (R u65 Z126 65) 67)⟩,⟨(R u96 Z1238 96),Z5682,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u34 Z2138 34),Z6490,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z3141,(R Z7031 u58 58),Z3141,Z3141⟩⟩,⟨⟨Z379,Z5060,Z7598,Z379⟩,⟨Z1500,(R Z5986 u89 89),Z1500,Z1500⟩,⟨Z2326,(R Z6717 u18 18),Z2326,Z2326⟩,⟨Z3375,(R (R Z7125 u58 58) u89 89),Z3375,Z3375⟩⟩,⟨⟨Z735,Z5200,(R (R (R Z7730 u58 58) u89 89) u123 123),Z735⟩,⟨(R u96 Z1652 96),(R (R Z6178 u18 18) u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2465 48),Z6814,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3620,(R (R (R Z7245 u58 58) u74 74) u89 89),Z3620,Z3620⟩⟩,⟨⟨(R Z1090 u81 81),Z5396,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1978,(R Z6344 u123 123),Z1978,Z1978⟩,⟨Z2795,Z6920,Z2795,Z2795⟩,⟨Z3860,Z7366,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4892,(R Z7508 u18 18),(R Z163 u3 3)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5706,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2203,(R (R Z6526 u89 89) u123 123),Z2203,Z2203⟩,⟨(R u118 Z3189 118),(R Z7054 u18 18),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z519,Z5086,Z7629,Z519⟩,⟨(R u32 Z1523 32),Z6042,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2343,Z6739,Z2343,Z2343⟩,⟨Z3430,(R Z7167 u58 58),Z3430,Z3430⟩⟩,⟨⟨Z777,Z5248,(R Z7795 u58 58),Z777⟩,⟨Z1765,(R Z6231 u74 74),Z1765,Z1765⟩,⟨(R u112 Z2485 112),(R (R Z6836 u58 58) u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3668,(R Z7277 u74 74),Z3668,Z3668⟩⟩,⟨⟨Z1133,Z5522,Z1133,Z1133⟩,⟨Z2014,(R Z6386 u18 18),Z2014,Z2014⟩,⟨Z2838,(R Z6946 u18 18),Z2838,Z2838⟩,⟨Z3879,(R Z7398 u18 18),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z289,Z4929,(R Z7538 u18 18),Z289⟩,⟨(R (R Z1408 u89 89) u123 123),Z5785,(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨(R Z2240 u123 123),Z6599,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R Z3260 u123 123),(R Z7080 u123 123),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R Z614 u74 74),Z5131,Z7659,(R Z614 u74 74)⟩,⟨(R u32 Z1575 32),(R Z6094 u123 123),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2377 112),(R Z6763 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3500,(R Z7201 u74 74),Z3500,Z3500⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5280,(R Z7851 u123 123),(R (R Z957 u3 3) u17 17)⟩,⟨(R u116 Z1852 116),Z6268,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2664 116),Z6868,(R u116 Z2664 116),(R u116 Z2664 116)⟩,⟨Z3715,(R (R Z7309 u18 18) u89 89),Z3715,Z3715⟩⟩,⟨⟨Z1172,Z5559,Z1172,Z1172⟩,⟨(R u48 Z2035 48),Z6418,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2985,(R Z6968 u58 58),Z2985,Z2985⟩,⟨Z4754,(R Z7420 u58 58),Z4754,Z4754⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5005,(R Z7567 u89 89),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1450 96),Z5870,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2285 112),Z6652,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3322,Z7100,Z3322,Z3322⟩⟩,⟨⟨(R Z668 u69 69),Z5165,(R Z7701 u89 89),(R Z668 u69 69)⟩,⟨(R u96 Z1608 96),(R Z6128 u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2410 48),Z6792,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3536,(R Z7223 u74 74),Z3536,Z3536⟩⟩,⟨⟨(R u116 Z1024 116),Z5339,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R Z1923 u69 69) u97 97),Z6302,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u113 Z2724 113),(R Z6898 u58 58),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3823,Z7331,Z3823,Z3823⟩⟩,⟨⟨Z1200,Z5584,Z1200,Z1200⟩,⟨(R u112 Z2076 112),Z6460,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3052,(R (R Z6990 u89 89) u123 123),Z3052,Z3052⟩,⟨Z4795,(R Z7443 u89 89),Z4795,Z4795⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4816,(R Z7459 u123 123),(R u1 Z36 1)⟩,⟨(R u32 Z1210 32),Z5654,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6466,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z3101 u123 123),(R Z7006 u58 58),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨(R u67 Z345 67),Z5017,(R Z7575 u58 58),(R u67 Z345 67)⟩,⟨Z1471,Z5958,Z1471,Z1471⟩,⟨Z2302,(R (R Z6701 u58 58) u123 123),Z2302,Z2302⟩,⟨Z3327,(R Z7107 u89 89),Z3327,Z3327⟩⟩,⟨⟨Z678,Z5177,(R Z7708 u89 89),Z678⟩,⟨(R u32 Z1639 32),Z6142,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2431 112),(R Z6798 u18 18),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3561,(R Z7229 u74 74),Z3561,Z3561⟩⟩,⟨⟨(R u116 Z1030 116),Z5361,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u34 Z1942 34),(R Z6308 u89 89),(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R u118 Z2770 118),(R (R Z6903 u18 18) u74 74),(R u118 Z2770 118),(R u118 Z2770 118)⟩,⟨Z3828,Z7339,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z4861,(R Z7492 u18 18),(R u67 Z139 67)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5691,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u34 Z2154 34),(R Z6500 u89 89),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z3151,(R (R Z7039 u18 18) u74 74),Z3151,Z3151⟩⟩,⟨⟨Z470,Z5067,Z7605,Z470⟩,⟨Z1508,Z6014,Z1508,Z1508⟩,⟨Z2331,Z6723,Z2331,Z2331⟩,⟨Z3390,(R Z7142 u58 58),Z3390,Z3390⟩⟩,⟨⟨Z747,Z5206,(R Z7773 u58 58),Z747⟩,⟨(R u96 Z1657 96),(R (R Z6191 u74 74) u89 89),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2474 112),Z6820,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3644,(R (R Z7262 u58 58) u74 74),Z3644,Z3644⟩⟩,⟨⟨Z1098,Z5404,Z1098,Z1098⟩,⟨Z1989,(R Z6354 u18 18),Z1989,Z1989⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z6930 u123 123),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,⟨Z3868,(R Z7375 u123 123),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z4900,(R (R Z7514 u18 18) u89 89),(R u67 Z177 67)⟩,⟨Z1369,Z5731,Z1369,Z1369⟩,⟨Z2212,Z6572,Z2212,Z2212⟩,⟨Z3211,Z7064,Z3211,Z3211⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5101,(R Z7635 u89 89),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1535 32),Z6054,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2349 48),(R Z6746 u123 123),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3445,(R (R Z7174 u18 18) u74 74),Z3445,Z3445⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5261,Z7814,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u67 Z1798 67),Z6244,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z6852,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,⟨Z3697,(R (R Z7291 u58 58) u74 74),Z3697,Z3697⟩⟩,⟨⟨(R u118 Z1140 118),Z5530,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2019,(R (R Z6392 u18 18) u58 58),Z2019,Z2019⟩,⟨(R (R Z2866 u52 52) u54 54),(R Z6952 u18 18),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩,⟨Z3884,(R Z7404 u18 18),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4967,(R Z7545 u18 18),(R Z297 u69 69)⟩,⟨(R u32 Z1418 32),Z5825,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2254 48),(R Z6619 u58 58),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7086 u18 18),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z622,Z5139,Z7666,Z622⟩,⟨(R u32 Z1580 32),Z6106,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2388 112),Z6771,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3508,(R (R Z7207 u18 18) u74 74),Z3508,Z3508⟩⟩,⟨⟨(R Z984 u81 81),Z5303,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1871,(R Z6283 u58 58),Z1871,Z1871⟩,⟨(R u116 (R Z2676 u114 114) 116),(R Z6882 u58 58),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,⟨Z3741,(R (R Z7317 u18 18) u58 58),Z3741,Z3741⟩⟩,⟨⟨Z1186,Z5565,Z1186,Z1186⟩,⟨(R u48 Z2045 48),(R Z6438 u58 58),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2996 u114 114),Z6974,(R Z2996 u114 114),(R Z2996 u114 114)⟩,⟨Z4764,Z7426,Z4764,Z4764⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z4824,(R Z7465 u58 58),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u32 Z1218 32),Z5659,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2121,(R Z6481 u58 58),Z2121,Z2121⟩,⟨Z3115,Z7012,Z3115,Z3115⟩⟩,⟨⟨Z354,Z5035,(R Z7580 u89 89),Z354⟩,⟨Z1479,Z5966,Z1479,Z1479⟩,⟨Z2311,(R Z6706 u58 58),Z2311,Z2311⟩,⟨Z3335,Z7114,Z3335,Z3335⟩⟩,⟨⟨Z694,Z5185,(R Z7714 u89 89),Z694⟩,⟨(R u96 Z1644 96),(R Z6158 u58 58),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2435 112),(R (R Z6804 u18 18) u123 123),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3613,(R (R Z7235 u58 58) u74 74),Z3613,Z3613⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5376,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u118 Z1958 118),Z6322,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 Z2780 118),(R Z6908 u74 74),(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3832,(R Z7344 u89 89),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z154,Z4868,(R (R Z7498 u18 18) u58 58),Z154⟩,⟨Z1307,Z5696,Z1307,Z1307⟩,⟨(R Z2183 u98 98),(R Z6507 u89 89),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3156,(R Z7044 u74 74),Z3156,Z3156⟩⟩,⟨⟨Z478,Z5071,Z7611,Z478⟩,⟨(R Z1515 u89 89),Z6026,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2336,(R Z6729 u123 123),Z2336,Z2336⟩,⟨Z3397,Z7148,Z3397,Z3397⟩⟩,⟨⟨Z762,Z5223,(R Z7779 u58 58),Z762⟩,⟨(R u50 (R u34 Z1726 34) 50),(R Z6206 u74 74),(R u50 (R u34 Z1726 34) 50),(R u50 (R u34 Z1726 34) 50)⟩,⟨(R u112 Z2478 112),(R Z6826 u58 58),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3651,(R Z7268 u74 74),Z3651,Z3651⟩⟩,⟨⟨Z1122,Z5414,Z1122,Z1122⟩,⟨Z1995,(R Z6365 u18 18),Z1995,Z1995⟩,⟨Z2820,(R Z6935 u89 89),Z2820,Z2820⟩,⟨Z3872,Z7382,Z3872,Z3872⟩⟩⟩,⟨⟨⟨Z261,Z4912,(R (R (R Z7520 u18 18) u89 89) u123 123),Z261⟩,⟨Z1376,Z5745,Z1376,Z1376⟩,⟨Z2226,Z6588,Z2226,Z2226⟩,⟨Z3228,(R Z7068 u18 18),Z3228,Z3228⟩⟩,⟨⟨(R u67 Z556 67),Z5111,(R (R Z7641 u89 89) u123 123),(R u67 Z556 67)⟩,⟨(R u96 Z1549 96),Z6073,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2359 48),(R Z6751 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3451,(R (R Z7185 u58 58) u74 74),Z3451,Z3451⟩⟩,⟨⟨Z920,Z5266,(R Z7827 u58 58),Z920⟩,⟨(R Z1812 u97 97),(R Z6250 u89 89),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2613 113),Z6856,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3704,Z7295,Z3704,Z3704⟩⟩,⟨⟨Z1149,Z5538,Z1149,Z1149⟩,⟨Z2025,(R Z6400 u18 18),Z2025,Z2025⟩,⟨(R u113 Z2927 113),(R Z6958 u18 18),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z4737,(R Z7410 u18 18),Z4737,Z4737⟩⟩⟩,⟨⟨⟨Z308,Z4992,(R Z7551 u18 18),Z308⟩,⟨(R u32 Z1425 32),Z5836,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2261 48),Z6628,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7092 u18 18) u58 58),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5145,Z7672,(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1600 96),(R Z6114 u18 18),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2403 48),(R Z6779 u18 18),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3519,(R (R (R Z7213 u18 18) u74 74) u123 123),Z3519,Z3519⟩⟩,⟨⟨(R (R Z1011 u18 18) u52 52),Z5308,(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6290,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6888,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,⟨Z3760,(R Z7321 u89 89),Z3760,Z3760⟩⟩,⟨⟨Z1192,Z5574,Z1192,Z1192⟩,⟨(R u112 Z2058 112),Z6446,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3006,(R Z6980 u123 123),Z3006,Z3006⟩,⟨Z4769,(R Z7432 u123 123),Z4769,Z4769⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z4843,Z7473,(R u67 (R u65 Z117 65) 67)⟩,⟨(R u96 Z1232 96),Z5671,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6486 u123 123),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7019 u58 58),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z374,Z5056,(R (R Z7586 u89 89) u123 123),Z374⟩,⟨Z1485,Z5978,Z1485,Z1485⟩,⟨Z2315,(R Z6714 u74 74),Z2315,Z2315⟩,⟨Z3352,(R Z7120 u89 89),Z3352,Z3352⟩⟩,⟨⟨Z721,Z5192,(R (R Z7727 u58 58) u89 89),Z721⟩,⟨(R u96 Z1649 96),Z6168,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2457 48),Z6809,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3617,(R (R Z7240 u74 74) u89 89),Z3617,Z3617⟩⟩,⟨⟨Z1070,Z5391,Z1070,Z1070⟩,⟨(R u118 Z1970 118),(R Z6338 u58 58),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 (R Z2785 u114 114) 118),(R (R Z6915 u74 74) u123 123),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩,⟨Z3856,(R (R Z7350 u58 58) u89 89),Z3856,Z3856⟩⟩⟩,⟨⟨⟨Z160,Z4884,(R Z7503 u18 18),Z160⟩,⟨(R (R Z1333 u18 18) u58 58),Z5703,(R (R Z1333 u18 18) u58 58),(R (R Z1333 u18 18) u58 58)⟩,⟨Z2191,(R (R Z6522 u58 58) u89 89),Z2191,Z2191⟩,⟨(R (R Z3180 u54 54) u58 58),(R (R Z7051 u74 74) u123 123),(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩⟩,⟨⟨(R Z484 u9 9),Z5080,Z7617,(R Z484 u9 9)⟩,⟨(R u32 Z1520 32),(R Z6036 u74 74),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2340,Z6735,Z2340,Z2340⟩,⟨Z3424,Z7154,Z3424,Z3424⟩⟩,⟨⟨Z772,Z5236,(R Z7792 u123 123),Z772⟩,⟨(R u50 (R u34 Z1731 34) 50),(R (R Z6226 u74 74) u123 123),(R u50 (R u34 Z1731 34) 50),(R u50 (R u34 Z1731 34) 50)⟩,⟨(R u112 Z2482 112),(R Z6831 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3663,(R Z7274 u74 74),Z3663,Z3663⟩⟩,⟨⟨(R u118 Z1128 118),Z5459,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z2004,(R Z6370 u18 18),Z2004,Z2004⟩,⟨Z2835,(R Z6943 u58 58),Z2835,Z2835⟩,⟨Z3876,(R (R Z7395 u58 58) u123 123),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4923,(R Z7535 u18 18),(R Z269 u5 5)⟩,⟨Z1394,Z5772,Z1394,Z1394⟩,⟨Z2237,(R Z6595 u123 123),Z2237,Z2237⟩,⟨Z3253,Z7073,Z3253,Z3253⟩⟩,⟨⟨Z588,Z5127,Z7656,Z588⟩,⟨(R u96 Z1559 96),Z6086,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2364 48),(R Z6757 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3465,(R (R Z7191 u74 74) u89 89),Z3465,Z3465⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5273,(R Z7832 u123 123),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u34 Z1831 34),Z6262,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u116 Z2661 116),Z6865,(R u116 Z2661 116),(R u116 Z2661 116)⟩,⟨Z3710,Z7306,Z3710,Z3710⟩⟩,⟨⟨Z1161,Z5543,Z1161,Z1161⟩,⟨Z2029,(R Z6408 u89 89),Z2029,Z2029⟩,⟨Z2976,Z6963,Z2976,Z2976⟩,⟨Z4744,Z7415,Z4744,Z4744⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4998,(R (R (R Z7564 u18 18) u58 58) u123 123),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1432 32),Z5857,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2279 112),(R Z6644 u58 58),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3319,(R Z7096 u89 89),Z3319,Z3319⟩⟩,⟨⟨Z660,Z5155,(R Z7687 u123 123),Z660⟩,⟨(R u96 Z1605 96),Z6122,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2407 48),Z6785,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3525,(R Z7218 u74 74),Z3525,Z3525⟩⟩,⟨⟨Z1017,Z5330,Z1017,Z1017⟩,⟨(R (R Z1919 u69 69) u97 97),Z6298,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2718 113),Z6893,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3764,Z7328,Z3764,Z3764⟩⟩,⟨⟨Z1197,Z5580,Z1197,Z1197⟩,⟨(R u112 Z2070 112),(R Z6452 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6985 u89 89),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,⟨Z4779,(R Z7440 u89 89),Z4779,Z4779⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z4854,(R Z7487 u58 58),(R u67 (R u65 Z127 65) 67)⟩,⟨(R u96 Z1241 96),Z5683,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2140,Z6492,Z2140,Z2140⟩,⟨Z3143,(R Z7032 u123 123),Z3143,Z3143⟩⟩,⟨⟨Z380,Z5062,Z7601,Z380⟩,⟨Z1501,Z5994,Z1501,Z1501⟩,⟨Z2327,Z6718,Z2327,Z2327⟩,⟨Z3380,(R (R Z7126 u89 89) u123 123),Z3380,Z3380⟩⟩,⟨⟨Z737,Z5201,(R (R Z7731 u58 58) u89 89),Z737⟩,⟨(R u96 Z1653 96),(R (R Z6180 u18 18) u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2469 48),(R Z6815 u58 58),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3632,(R (R (R Z7246 u74 74) u89 89) u123 123),Z3632,Z3632⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5397,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1980,Z6346,Z1980,Z1980⟩,⟨Z2796,(R Z6921 u89 89),Z2796,Z2796⟩,⟨Z3861,(R Z7367 u58 58),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4893,(R (R Z7509 u18 18) u58 58),(R Z164 u3 3)⟩,⟨(R Z1355 u89 89),Z5707,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2204,(R (R Z6528 u89 89) u123 123),Z2204,Z2204⟩,⟨(R u118 Z3192 118),Z7055,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z522,Z5087,(R (R Z7630 u58 58) u123 123),Z522⟩,⟨(R u32 Z1530 32),(R Z6046 u18 18),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2344,Z6740,Z2344,Z2344⟩,⟨Z3434,(R Z7168 u123 123),Z3434,Z3434⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5250,(R Z7796 u123 123),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1770,(R Z6232 u74 74),Z1770,Z1770⟩,⟨(R u112 Z2487 112),(R (R Z6837 u89 89) u123 123),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3670,(R (R Z7287 u58 58) u74 74),Z3670,Z3670⟩⟩,⟨⟨(R u118 Z1134 118),Z5524,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2015,(R Z6388 u18 18),Z2015,Z2015⟩,⟨Z2839,(R Z6947 u18 18),Z2839,Z2839⟩,⟨Z3880,(R Z7399 u18 18),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z293,Z4932,(R Z7539 u18 18),Z293⟩,⟨(R (R Z1409 u89 89) u123 123),Z5788,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨(R Z2241 u123 123),Z6600,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3261,Z7081,Z3261,Z3261⟩⟩,⟨⟨Z616,Z5132,Z7660,Z616⟩,⟨(R u32 Z1576 32),Z6098,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2378 112),(R Z6765 u18 18),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3501,(R (R Z7202 u18 18) u74 74),Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5289,(R (R Z7852 u58 58) u123 123),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u116 Z1854 116),Z6278,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2671 116),(R Z6878 u58 58),(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3716,(R Z7311 u18 18),Z3716,Z3716⟩⟩,⟨⟨Z1175,Z5560,Z1175,Z1175⟩,⟨(R u48 Z2038 48),Z6420,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2988,(R Z6969 u123 123),Z2988,Z2988⟩,⟨Z4757,(R Z7421 u123 123),Z4757,Z4757⟩⟩⟩,⟨⟨⟨(R u67 Z332 67),Z5006,Z7569,(R u67 Z332 67)⟩,⟨(R u96 Z1452 96),Z5871,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2287 112),(R Z6690 u58 58),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3323,Z7103,Z3323,Z3323⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5168,(R (R Z7702 u58 58) u89 89),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1630 32),Z6134,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2411 48),(R Z6793 u18 18),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3555,(R (R Z7224 u58 58) u74 74),Z3555,Z3555⟩⟩,⟨⟨(R u116 Z1025 116),Z5353,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1924,Z6304,Z1924,Z1924⟩,⟨(R u113 Z2725 113),(R Z6899 u123 123),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3824,(R Z7332 u89 89),Z3824,Z3824⟩⟩,⟨⟨Z1201,Z5585,Z1201,Z1201⟩,⟨Z2083,Z6461,Z2083,Z2083⟩,⟨(R Z3077 u52 52),(R Z6991 u89 89),(R Z3077 u52 52),(R Z3077 u52 52)⟩,⟨Z4799,Z7453,Z4799,Z4799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z4817,Z7460,(R u1 Z37 1)⟩,⟨(R u32 Z1212 32),Z5655,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2110,Z6467,Z2110,Z2110⟩,⟨Z3105,(R Z7007 u123 123),Z3105,Z3105⟩⟩,⟨⟨Z346,Z5019,(R Z7576 u123 123),Z346⟩,⟨Z1475,Z5960,Z1475,Z1475⟩,⟨Z2303,(R (R Z6702 u58 58) u123 123),Z2303,Z2303⟩,⟨Z3328,Z7109,Z3328,Z3328⟩⟩,⟨⟨Z679,Z5179,(R (R Z7709 u58 58) u89 89),Z679⟩,⟨(R u32 Z1640 32),Z6144,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2432 112),(R Z6799 u18 18),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3564,(R Z7230 u74 74),Z3564,Z3564⟩⟩,⟨⟨(R u116 Z1031 116),Z5362,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z1948 u54 54),Z6314,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 Z2774 118),(R Z6904 u74 74),(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3829,(R Z7340 u58 58),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z141,Z4863,(R Z7493 u18 18),Z141⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5692,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2159 u58 58),(R Z6502 u89 89),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3152,(R Z7040 u74 74),Z3152,Z3152⟩⟩,⟨⟨Z471,Z5068,Z7608,Z471⟩,⟨Z1512,Z6016,Z1512,Z1512⟩,⟨Z2332,Z6724,Z2332,Z2332⟩,⟨Z3392,(R Z7143 u123 123),Z3392,Z3392⟩⟩,⟨⟨Z748,Z5211,(R Z7774 u123 123),Z748⟩,⟨(R u96 Z1658 96),(R Z6198 u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2475 112),Z6821,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3645,(R (R Z7263 u74 74) u123 123),Z3645,Z3645⟩⟩,⟨⟨Z1103,Z5406,Z1103,Z1103⟩,⟨Z1990,(R (R Z6357 u18 18) u89 89),Z1990,Z1990⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6932 u18 18),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3869,Z7376,Z3869,Z3869⟩⟩⟩,⟨⟨⟨Z187,Z4903,(R (R Z7515 u18 18) u89 89),Z187⟩,⟨Z1371,Z5733,Z1371,Z1371⟩,⟨Z2214,Z6574,Z2214,Z2214⟩,⟨Z3222,(R Z7065 u58 58),Z3222,Z3222⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5106,(R Z7636 u89 89),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1546 96),(R Z6058 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2350 48),Z6747,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3446,(R Z7175 u74 74),Z3446,Z3446⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5263,(R (R Z7815 u58 58) u123 123),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u67 Z1800 67),Z6245,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u116 (R u113 Z2602 113) 116),(R Z6853 u58 58),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,⟨Z3699,(R (R Z7292 u74 74) u123 123),Z3699,Z3699⟩⟩,⟨⟨(R u118 Z1141 118),Z5531,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2020,(R (R Z6394 u18 18) u123 123),Z2020,Z2020⟩,⟨(R u118 (R u116 Z2867 116) 118),(R Z6955 u18 18),(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩,⟨Z3885,(R Z7407 u18 18),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4971,(R Z7548 u18 18),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1419 32),Z5827,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2255 48),(R Z6622 u123 123),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7087 u18 18),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z628,Z5141,Z7669,Z628⟩,⟨(R u32 Z1581 32),Z6108,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2389 112),Z6772,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3510,(R (R Z7208 u18 18) u74 74),Z3510,Z3510⟩⟩,⟨⟨Z989,Z5304,Z989,Z989⟩,⟨Z1873,(R Z6284 u58 58),Z1873,Z1873⟩,⟨(R u116 (R Z2677 u114 114) 116),(R Z6883 u123 123),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,⟨Z3756,(R (R Z7318 u18 18) u123 123),Z3756,Z3756⟩⟩,⟨⟨Z1187,Z5568,Z1187,Z1187⟩,⟨(R u48 Z2047 48),(R Z6440 u58 58),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2997 u114 114),Z6975,(R Z2997 u114 114),(R Z2997 u114 114)⟩,⟨Z4766,Z7427,Z4766,Z4766⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z4827,(R Z7466 u123 123),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u32 Z1219 32),Z5661,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2130 u97 97),(R Z6482 u58 58),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3121,(R Z7013 u58 58),Z3121,Z3121⟩⟩,⟨⟨Z359,Z5043,(R Z7581 u89 89),Z359⟩,⟨Z1481,Z5968,Z1481,Z1481⟩,⟨Z2312,(R Z6708 u58 58),Z2312,Z2312⟩,⟨Z3337,(R Z7116 u123 123),Z3337,Z3337⟩⟩,⟨⟨Z695,Z5186,(R (R Z7715 u58 58) u89 89),Z695⟩,⟨(R u96 Z1645 96),(R Z6160 u58 58),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2436 112),(R Z6805 u18 18),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3614,(R (R Z7236 u74 74) u123 123),Z3614,Z3614⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5378,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1959,Z6324,Z1959,Z1959⟩,⟨(R u118 (R Z2781 u114 114) 118),(R Z6909 u74 74),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩,⟨Z3852,(R Z7345 u89 89),Z3852,Z3852⟩⟩⟩,⟨⟨⟨Z155,Z4880,(R (R Z7499 u18 18) u123 123),Z155⟩,⟨Z1310,Z5697,Z1310,Z1310⟩,⟨(R (R Z2184 u74 74) u98 98),(R Z6508 u89 89),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3157,(R Z7045 u74 74),Z3157,Z3157⟩⟩,⟨⟨(R Z480 u9 9),Z5072,Z7614,(R Z480 u9 9)⟩,⟨Z1516,Z6028,Z1516,Z1516⟩,⟨Z2337,Z6730,Z2337,Z2337⟩,⟨Z3399,(R Z7149 u58 58),Z3399,Z3399⟩⟩,⟨⟨Z763,Z5225,(R Z7780 u123 123),Z763⟩,⟨(R u50 (R u34 Z1728 34) 50),(R Z6207 u74 74),(R u50 (R u34 Z1728 34) 50),(R u50 (R u34 Z1728 34) 50)⟩,⟨(R u112 Z2479 112),(R Z6827 u123 123),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3658,(R (R Z7269 u58 58) u74 74),Z3658,Z3658⟩⟩,⟨⟨(R u118 Z1125 118),Z5417,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1996,(R Z6366 u18 18),Z1996,Z1996⟩,⟨Z2832,Z6937,Z2832,Z2832⟩,⟨Z3873,(R Z7392 u58 58),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z262,Z4915,(R (R Z7521 u18 18) u89 89),Z262⟩,⟨Z1378,Z5746,Z1378,Z1378⟩,⟨Z2228,(R Z6590 u58 58),Z2228,Z2228⟩,⟨Z3234,Z7069,Z3234,Z3234⟩⟩,⟨⟨(R Z561 u73 73),Z5113,(R Z7642 u89 89),(R Z561 u73 73)⟩,⟨(R u96 Z1556 96),Z6074,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2360 48),(R Z6752 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3456,(R Z7187 u74 74),Z3456,Z3456⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5267,(R Z7828 u123 123),(R (R Z931 u81 81) u114 114)⟩,⟨Z1818,(R Z6252 u89 89),Z1818,Z1818⟩,⟨(R u113 Z2614 113),(R Z6860 u58 58),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3706,(R Z7296 u89 89),Z3706,Z3706⟩⟩,⟨⟨Z1155,Z5539,Z1155,Z1155⟩,⟨Z2026,Z6402,Z2026,Z2026⟩,⟨(R u113 Z2936 113),Z6959,(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z4739,Z7411,Z4739,Z4739⟩⟩⟩,⟨⟨⟨Z309,Z4994,(R (R Z7561 u18 18) u58 58),Z309⟩,⟨(R u32 Z1426 32),Z5837,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2269 112),Z6640,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7093 u18 18) u123 123),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5146,(R Z7683 u123 123),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1601 96),Z6118,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2404 48),Z6780,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3521,(R (R Z7214 u18 18) u74 74),Z3521,Z3521⟩⟩,⟨⟨(R Z1014 u52 52),Z5309,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6292,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u118 (R u113 Z2712 113) 118),Z6889,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,⟨Z3761,Z7323,Z3761,Z3761⟩⟩,⟨⟨Z1193,Z5575,Z1193,Z1193⟩,⟨(R u112 Z2061 112),Z6448,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3009,Z6981,Z3009,Z3009⟩,⟨Z4773,(R Z7435 u89 89),Z4773,Z4773⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z4847,(R Z7483 u58 58),(R u67 (R u65 Z118 65) 67)⟩,⟨(R u96 Z1235 96),Z5679,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6488 u123 123),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3135,(R Z7020 u123 123),Z3135,Z3135⟩⟩,⟨⟨Z377,Z5057,(R Z7587 u89 89),Z377⟩,⟨Z1486,Z5981,Z1486,Z1486⟩,⟨Z2318,Z6715,Z2318,Z2318⟩,⟨Z3359,(R Z7121 u89 89),Z3359,Z3359⟩⟩,⟨⟨(R Z723 u74 74),Z5194,(R (R Z7728 u89 89) u123 123),(R Z723 u74 74)⟩,⟨(R u96 Z1650 96),(R Z6170 u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2460 48),Z6810,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3618,(R (R Z7241 u74 74) u89 89),Z3618,Z3618⟩⟩,⟨⟨Z1077,Z5393,Z1077,Z1077⟩,⟨(R Z1972 u98 98),(R Z6340 u58 58),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u118 (R Z2786 u114 114) 118),(R Z6916 u74 74),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,⟨Z3857,(R (R Z7351 u89 89) u123 123),Z3857,Z3857⟩⟩⟩,⟨⟨⟨Z161,Z4885,(R Z7504 u18 18),Z161⟩,⟨Z1348,Z5704,Z1348,Z1348⟩,⟨Z2200,(R (R Z6523 u58 58) u89 89),Z2200,Z2200⟩,⟨(R Z3182 u54 54),(R Z7052 u74 74),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z512,Z5081,(R Z7627 u58 58),Z512⟩,⟨(R u32 Z1521 32),Z6038,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2341,Z6736,Z2341,Z2341⟩,⟨Z3427,(R Z7155 u58 58),Z3427,Z3427⟩⟩,⟨⟨Z774,Z5242,Z7793,Z774⟩,⟨(R u50 (R u34 Z1732 34) 50),(R Z6229 u74 74),(R u50 (R u34 Z1732 34) 50),(R u50 (R u34 Z1732 34) 50)⟩,⟨(R u112 Z2483 112),(R Z6832 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3665,(R (R Z7275 u58 58) u74 74),Z3665,Z3665⟩⟩,⟨⟨(R u118 Z1130 118),Z5463,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z2006,(R Z6372 u18 18),Z2006,Z2006⟩,⟨Z2836,(R Z6944 u123 123),Z2836,Z2836⟩,⟨Z3877,(R Z7396 u58 58),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4926,(R (R Z7536 u18 18) u58 58),(R Z270 u5 5)⟩,⟨Z1403,Z5778,Z1403,Z1403⟩,⟨(R Z2238 u123 123),(R Z6596 u123 123),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R Z3258 u123 123),Z7074,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z590,Z5129,(R Z7657 u58 58),Z590⟩,⟨Z1572,(R Z6090 u58 58),Z1572,Z1572⟩,⟨(R u112 Z2375 112),(R (R Z6761 u58 58) u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3467,(R Z7193 u74 74),Z3467,Z3467⟩⟩,⟨⟨Z936,Z5275,(R (R Z7849 u58 58) u123 123),Z936⟩,⟨(R u34 Z1833 34),Z6264,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u116 Z2662 116),(R Z6866 u58 58),(R u116 Z2662 116),(R u116 Z2662 116)⟩,⟨Z3712,(R Z7307 u18 18),Z3712,Z3712⟩⟩,⟨⟨Z1164,Z5547,Z1164,Z1164⟩,⟨Z2030,Z6414,Z2030,Z2030⟩,⟨Z2979,Z6964,Z2979,Z2979⟩,⟨Z4746,Z7416,Z4746,Z4746⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z5001,(R (R Z7565 u18 18) u58 58),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1440 96),Z5858,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2280 112),(R Z6646 u123 123),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3320,Z7098,Z3320,Z3320⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5159,(R Z7697 u89 89),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1606 96),Z6124,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2408 48),Z6789,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3528,(R Z7219 u74 74),Z3528,Z3528⟩⟩,⟨⟨(R u116 Z1019 116),Z5333,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R Z1920 u69 69) u97 97),Z6300,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 Z2719 113),Z6894,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3820,(R Z7329 u58 58),Z3820,Z3820⟩⟩,⟨⟨Z1198,Z5582,Z1198,Z1198⟩,⟨(R u112 Z2071 112),Z6457,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z6988 u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z4789,(R (R Z7441 u58 58) u89 89),Z4789,Z4789⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4857,(R Z7488 u123 123),(R u67 (R u65 Z128 65) 67)⟩,⟨(R u96 Z1244 96),Z5684,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2143,(R Z6497 u89 89),Z2143,Z2143⟩,⟨Z3144,(R (R Z7034 u58 58) u123 123),Z3144,Z3144⟩⟩,⟨⟨Z403,Z5064,(R Z7602 u58 58),Z403⟩,⟨Z1502,Z5996,Z1502,Z1502⟩,⟨Z2328,Z6719,Z2328,Z2328⟩,⟨Z3384,(R Z7127 u89 89),Z3384,Z3384⟩⟩,⟨⟨Z739,Z5202,(R (R Z7732 u89 89) u123 123),Z739⟩,⟨(R u96 Z1654 96),(R Z6185 u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2471 48),(R Z6816 u123 123),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3639,(R (R Z7247 u74 74) u89 89),Z3639,Z3639⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5399,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1983,Z6348,Z1983,Z1983⟩,⟨Z2797,Z6923,Z2797,Z2797⟩,⟨Z3862,(R Z7368 u123 123),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4896,(R (R Z7510 u18 18) u123 123),(R Z165 u3 3)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5712,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2205,(R Z6530 u89 89),Z2205,Z2205⟩,⟨(R u118 Z3201 118),Z7056,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z531,Z5091,(R Z7631 u58 58),Z531⟩,⟨(R u32 Z1531 32),(R Z6048 u18 18),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2345,Z6741,Z2345,Z2345⟩,⟨Z3437,Z7169,Z3437,Z3437⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5252,Z7799,(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6234,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2511 113),(R Z6838 u89 89),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3672,(R (R Z7288 u74 74) u123 123),Z3672,Z3672⟩⟩,⟨⟨(R u118 Z1137 118),Z5526,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2016,(R (R Z6389 u18 18) u58 58),Z2016,Z2016⟩,⟨Z2840,(R (R Z6948 u18 18) u89 89),Z2840,Z2840⟩,⟨Z3881,(R (R Z7400 u18 18) u89 89),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4935,(R Z7542 u18 18),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z1410 u89 89) u123 123),Z5816,(R (R Z1410 u89 89) u123 123),(R (R Z1410 u89 89) u123 123)⟩,⟨(R u48 Z2243 48),Z6614,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3262 u123 123),(R Z7082 u18 18),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨(R Z617 u74 74),Z5134,Z7663,(R Z617 u74 74)⟩,⟨(R u32 Z1577 32),Z6099,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2385 112),Z6766,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3503,(R (R Z7203 u18 18) u74 74),Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5291,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u116 Z1863 116),Z6280,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2672 116),(R Z6879 u123 123),(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3719,(R Z7312 u18 18),Z3719,Z3719⟩⟩,⟨⟨Z1177,Z5561,Z1177,Z1177⟩,⟨(R u48 Z2039 48),Z6424,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2991,Z6970,Z2991,Z2991⟩,⟨Z4760,Z7422,Z4760,Z4760⟩⟩⟩,⟨⟨⟨(R u67 Z333 67),Z5007,Z7570,(R u67 Z333 67)⟩,⟨(R u96 Z1456 96),Z5872,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2295,(R Z6692 u58 58),Z2295,Z2295⟩,⟨Z3324,(R Z7104 u58 58),Z3324,Z3324⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5172,(R (R Z7703 u89 89) u123 123),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1633 32),Z6136,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2428 112),(R Z6794 u18 18),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3557,(R (R Z7225 u74 74) u123 123),Z3557,Z3557⟩⟩,⟨⟨Z1027,Z5356,Z1027,Z1027⟩,⟨(R u34 Z1929 34),(R Z6305 u89 89),(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R u113 Z2726 113),Z6900,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3825,Z7334,Z3825,Z3825⟩⟩,⟨⟨(R u32 Z1203 32),Z5586,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2084,Z6462,Z2084,Z2084⟩,⟨(R (R Z3078 u52 52) u58 58),Z7001,(R (R Z3078 u52 52) u58 58),(R (R Z3078 u52 52) u58 58)⟩,⟨Z4805,Z7454,Z4805,Z4805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z4818,Z7461,(R u34 (R u1 Z39 1) 34)⟩,⟨(R u32 Z1215 32),Z5657,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2112,Z6478,Z2112,Z2112⟩,⟨Z3108,Z7008,Z3108,Z3108⟩⟩,⟨⟨(R Z350 u69 69),Z5032,Z7577,(R Z350 u69 69)⟩,⟨Z1476,(R Z5962 u74 74),Z1476,Z1476⟩,⟨Z2305,(R (R Z6703 u58 58) u123 123),Z2305,Z2305⟩,⟨Z3331,Z7110,Z3331,Z3331⟩⟩,⟨⟨Z680,Z5183,(R (R Z7710 u89 89) u123 123),Z680⟩,⟨(R u32 Z1642 32),Z6154,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2433 112),(R Z6802 u18 18),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3579,(R Z7231 u74 74),Z3579,Z3579⟩⟩,⟨⟨Z1036,Z5368,Z1036,Z1036⟩,⟨(R u118 Z1953 118),Z6316,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 Z2775 118),(R Z6905 u74 74),(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3830,(R Z7341 u123 123),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z152,Z4864,(R Z7494 u18 18),Z152⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5694,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2165,(R Z6505 u89 89),Z2165,Z2165⟩,⟨Z3153,(R Z7041 u74 74),Z3153,Z3153⟩⟩,⟨⟨Z472,Z5069,(R Z7609 u58 58),Z472⟩,⟨(R Z1513 u89 89),(R Z6020 u58 58),(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨Z2333,Z6727,Z2333,Z2333⟩,⟨Z3394,Z7144,Z3394,Z3394⟩⟩,⟨⟨Z749,Z5213,Z7775,Z749⟩,⟨(R u50 (R u34 Z1724 34) 50),(R Z6202 u74 74),(R u50 (R u34 Z1724 34) 50),(R u50 (R u34 Z1724 34) 50)⟩,⟨(R u112 Z2476 112),Z6822,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3647,(R Z7264 u74 74),Z3647,Z3647⟩⟩,⟨⟨(R Z1119 u54 54),Z5407,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1991,(R (R Z6358 u18 18) u89 89),Z1991,Z1991⟩,⟨(R (R Z2813 u51 51) u53 53),Z6933,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3870,Z7379,Z3870,Z3870⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4904,(R (R Z7518 u18 18) u89 89),(R Z193 u66 66)⟩,⟨Z1374,Z5743,Z1374,Z1374⟩,⟨Z2217,Z6576,Z2217,Z2217⟩,⟨Z3223,(R Z7066 u123 123),Z3223,Z3223⟩⟩,⟨⟨Z545,Z5107,(R Z7639 u89 89),Z545⟩,⟨(R u96 Z1547 96),Z6066,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2351 48),(R Z6748 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3447,(R Z7176 u74 74),Z3447,Z3447⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5264,(R Z7816 u58 58),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u67 Z1801 67),Z6246,(R u67 Z1801 67),(R u67 Z1801 67)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R Z6854 u123 123),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,⟨Z3701,(R Z7293 u18 18),Z3701,Z3701⟩⟩,⟨⟨Z1142,Z5534,Z1142,Z1142⟩,⟨Z2022,(R (R Z6396 u18 18) u123 123),Z2022,Z2022⟩,⟨(R u118 (R u116 Z2878 116) 118),(R (R Z6956 u18 18) u58 58),(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩,⟨Z3886,(R (R Z7408 u18 18) u58 58),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4975,(R (R Z7549 u18 18) u58 58),(R Z299 u66 66)⟩,⟨(R u32 Z1420 32),Z5833,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2259 48),(R Z6624 u123 123),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7088 u18 18),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z634,Z5143,(R Z7670 u58 58),Z634⟩,⟨(R u32 Z1582 32),Z6110,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2401,(R Z6776 u58 58),Z2401,Z2401⟩,⟨Z3512,(R (R Z7211 u18 18) u74 74),Z3512,Z3512⟩⟩,⟨⟨Z995,Z5305,Z995,Z995⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6286 u123 123),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u116 (R Z2678 u114 114) 116),(R Z6884 u74 74),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,⟨Z3758,(R Z7319 u18 18),Z3758,Z3758⟩⟩,⟨⟨Z1188,Z5570,Z1188,Z1188⟩,⟨(R u48 Z2048 48),(R Z6442 u123 123),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2998 u114 114),Z6978,(R Z2998 u114 114),(R Z2998 u114 114)⟩,⟨Z4767,Z7430,Z4767,Z4767⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z4833,Z7467,(R u67 (R u65 Z115 65) 67)⟩,⟨(R u32 Z1221 32),Z5662,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6484 u58 58),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R (R Z3127 u53 53) u57 57),Z7015,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z360,Z5052,(R Z7584 u89 89),Z360⟩,⟨Z1483,Z5970,Z1483,Z1483⟩,⟨Z2313,(R Z6712 u123 123),Z2313,Z2313⟩,⟨Z3339,Z7117,Z3339,Z3339⟩⟩,⟨⟨(R Z719 u74 74),Z5188,(R (R Z7716 u89 89) u123 123),(R Z719 u74 74)⟩,⟨(R u96 Z1646 96),(R Z6164 u123 123),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2437 112),Z6806,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3615,(R Z7237 u74 74),Z3615,Z3615⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5380,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u118 Z1960 118),Z6334,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 (R Z2782 u114 114) 118),(R Z6910 u74 74),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩,⟨Z3854,(R Z7346 u89 89),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z158,Z4881,(R Z7500 u18 18),Z158⟩,⟨Z1313,Z5700,Z1313,Z1313⟩,⟨(R (R Z2188 u74 74) u98 98),(R Z6520 u89 89),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3158,(R Z7049 u74 74),Z3158,Z3158⟩⟩,⟨⟨(R Z481 u9 9),Z5076,(R Z7615 u58 58),(R Z481 u9 9)⟩,⟨(R Z1517 u89 89),Z6030,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨Z2338,Z6733,Z2338,Z2338⟩,⟨Z3412,(R Z7150 u123 123),Z3412,Z3412⟩⟩,⟨⟨Z764,Z5227,Z7781,Z764⟩,⟨(R u50 (R u34 Z1729 34) 50),(R (R Z6222 u58 58) u74 74),(R u50 (R u34 Z1729 34) 50),(R u50 (R u34 Z1729 34) 50)⟩,⟨(R u112 Z2480 112),Z6828,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3660,(R (R Z7270 u74 74) u123 123),Z3660,Z3660⟩⟩,⟨⟨Z1126,Z5422,Z1126,Z1126⟩,⟨Z2001,(R Z6367 u18 18),Z2001,Z2001⟩,⟨Z2833,Z6939,Z2833,Z2833⟩,⟨Z3874,(R Z7393 u123 123),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z263,Z4916,(R Z7531 u18 18),Z263⟩,⟨Z1380,Z5766,Z1380,Z1380⟩,⟨Z2230,(R Z6592 u58 58),Z2230,Z2230⟩,⟨Z3235,Z7070,Z3235,Z3235⟩⟩,⟨⟨Z565,Z5116,Z7652,Z565⟩,⟨(R u96 Z1557 96),Z6075,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2361 48),(R (R Z6753 u74 74) u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3460,(R (R Z7188 u18 18) u74 74),Z3460,Z3460⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5269,Z7829,(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u34 Z1819 34),Z6258,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u113 Z2617 113),(R Z6861 u123 123),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3707,Z7299,Z3707,Z3707⟩⟩,⟨⟨Z1159,Z5540,Z1159,Z1159⟩,⟨Z2027,Z6404,Z2027,Z2027⟩,⟨(R (R Z2942 u89 89) u123 123),(R Z6960 u89 89),(R (R Z2942 u89 89) u123 123),(R (R Z2942 u89 89) u123 123)⟩,⟨Z4740,(R Z7412 u89 89),Z4740,Z4740⟩⟩⟩,⟨⟨⟨Z310,Z4996,(R (R Z7562 u18 18) u123 123),Z310⟩,⟨(R u32 Z1430 32),Z5848,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2273 112),(R Z6641 u58 58),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7094 u18 18),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5147,Z7684,(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1602 96),Z6120,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2405 48),Z6781,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3522,(R Z7215 u74 74),Z3522,Z3522⟩⟩,⟨⟨(R (R Z1015 u18 18) u52 52),Z5312,(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨Z1899,(R Z6294 u18 18),Z1899,Z1899⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z6890 u89 89),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,⟨Z3762,Z7324,Z3762,Z3762⟩⟩,⟨⟨Z1195,Z5576,Z1195,Z1195⟩,⟨(R u112 Z2065 112),(R Z6449 u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3018,(R Z6983 u89 89),Z3018,Z3018⟩,⟨Z4774,(R Z7436 u89 89),Z4774,Z4774⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z4848,(R Z7484 u123 123),(R u67 (R u65 Z125 65) 67)⟩,⟨(R u96 Z1236 96),Z5681,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2136,Z6489,Z2136,Z2136⟩,⟨Z3138,Z7021,Z3138,Z3138⟩⟩,⟨⟨Z378,Z5058,Z7597,Z378⟩,⟨Z1490,Z5982,Z1490,Z1490⟩,⟨Z2319,Z6716,Z2319,Z2319⟩,⟨Z3372,(R Z7124 u89 89),Z3372,Z3372⟩⟩,⟨⟨Z724,Z5198,(R Z7729 u89 89),Z724⟩,⟨(R u96 Z1651 96),(R Z6174 u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2462 48),Z6811,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3619,(R (R Z7244 u74 74) u89 89),Z3619,Z3619⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5395,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1977,(R Z6342 u123 123),Z1977,Z1977⟩,⟨Z2787,Z6919,Z2787,Z2787⟩,⟨Z3859,(R Z7352 u89 89),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4887,(R Z7505 u18 18),(R Z162 u3 3)⟩,⟨Z1351,Z5705,Z1351,Z1351⟩,⟨Z2202,(R (R Z6524 u58 58) u89 89),Z2202,Z2202⟩,⟨(R (R Z3184 u54 54) u58 58),Z7053,(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨Z518,Z5083,(R Z7628 u123 123),Z518⟩,⟨(R u32 Z1522 32),Z6040,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2342,(R Z6737 u89 89),Z2342,Z2342⟩,⟨Z3428,Z7157,Z3428,Z3428⟩⟩,⟨⟨Z775,Z5247,(R (R Z7794 u58 58) u123 123),Z775⟩,⟨(R u34 (R Z1734 u33 33) 34),(R Z6230 u74 74),(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u112 Z2484 112),(R Z6835 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3666,(R (R Z7276 u74 74) u123 123),Z3666,Z3666⟩⟩,⟨⟨(R u118 Z1131 118),Z5521,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z2007,(R Z6374 u18 18),Z2007,Z2007⟩,⟨Z2837,Z6945,Z2837,Z2837⟩,⟨Z3878,(R Z7397 u123 123),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4927,(R (R Z7537 u18 18) u123 123),(R Z272 u5 5)⟩,⟨(R Z1407 u89 89),Z5784,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R Z2239 u123 123),Z6597,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R Z3259 u123 123),Z7078,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z591,Z5130,(R Z7658 u123 123),Z591⟩,⟨(R u32 Z1573 32),(R Z6092 u58 58),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2376 112),(R (R Z6762 u74 74) u123 123),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3498,(R Z7194 u74 74),Z3498,Z3498⟩⟩,⟨⟨Z941,Z5277,(R Z7850 u58 58),Z941⟩,⟨(R Z1843 u52 52),Z6266,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 Z2663 116),(R Z6867 u123 123),(R u116 Z2663 116),(R u116 Z2663 116)⟩,⟨Z3713,(R Z7308 u18 18),Z3713,Z3713⟩⟩,⟨⟨Z1167,Z5549,Z1167,Z1167⟩,⟨(R u48 Z2032 48),Z6416,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2984,Z6967,Z2984,Z2984⟩,⟨Z4751,Z7419,Z4751,Z4751⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5003,(R (R Z7566 u18 18) u123 123),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1446 96),Z5859,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2281 112),(R Z6648 u123 123),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3321,Z7099,Z3321,Z3321⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5160,(R Z7698 u89 89),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1607 96),(R Z6126 u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2409 48),(R Z6791 u123 123),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3531,(R Z7220 u74 74),Z3531,Z3531⟩⟩,⟨⟨(R u116 Z1022 116),Z5338,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R Z1922 u69 69) u97 97),Z6301,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u113 Z2720 113),Z6897,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3821,(R Z7330 u123 123),Z3821,Z3821⟩⟩,⟨⟨Z1199,Z5583,Z1199,Z1199⟩,⟨(R u112 Z2074 112),Z6458,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z6989 u58 58) u89 89),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z4791,(R (R Z7442 u89 89) u123 123),Z4791,Z4791⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4858,(R Z7489 u18 18),(R u67 (R u65 Z129 65) 67)⟩,⟨(R u96 Z1247 96),Z5685,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u34 Z2145 34),(R Z6498 u89 89),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z3147,(R Z7035 u58 58),Z3147,Z3147⟩⟩,⟨⟨Z404,Z5065,(R Z7603 u123 123),Z404⟩,⟨Z1506,Z5998,Z1506,Z1506⟩,⟨Z2329,(R Z6720 u89 89),Z2329,Z2329⟩,⟨Z3385,Z7137,Z3385,Z3385⟩⟩,⟨⟨Z740,Z5203,Z7769,Z740⟩,⟨(R u96 Z1655 96),(R (R Z6189 u74 74) u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2472 112),Z6817,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3641,(R Z7257 u74 74),Z3641,Z3641⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5401,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1984,(R Z6350 u18 18),Z1984,Z1984⟩,⟨Z2807,Z6925,Z2807,Z2807⟩,⟨Z3863,Z7369,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z4897,(R Z7511 u18 18),(R u67 Z173 67)⟩,⟨Z1360,Z5720,Z1360,Z1360⟩,⟨Z2207,(R Z6532 u89 89),Z2207,Z2207⟩,⟨(R u118 Z3202 118),(R Z7057 u89 89),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5097,(R Z7632 u123 123),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1533 32),Z6050,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2346,Z6744,Z2346,Z2346⟩,⟨Z3439,(R (R Z7170 u58 58) u123 123),Z3439,Z3439⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5254,(R Z7800 u58 58),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6238 u18 18),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2512 113),Z6848,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3680,(R Z7289 u74 74),Z3680,Z3680⟩⟩,⟨⟨Z1138,Z5527,Z1138,Z1138⟩,⟨Z2017,(R (R Z6390 u18 18) u58 58),Z2017,Z2017⟩,⟨(R (R Z2861 u52 52) u54 54),(R Z6950 u18 18),(R (R Z2861 u52 52) u54 54),(R (R Z2861 u52 52) u54 54)⟩,⟨Z3882,(R Z7402 u18 18),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4948,(R (R Z7543 u18 18) u58 58),(R (R Z295 u66 66) u69 69)⟩,⟨(R Z1411 u123 123),Z5819,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R u48 Z2247 48),Z6616,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3264,(R Z7083 u18 18),Z3264,Z3264⟩⟩,⟨⟨Z618,Z5136,(R Z7664 u58 58),Z618⟩,⟨(R u32 Z1578 32),(R Z6102 u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2386 112),Z6767,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3505,(R (R (R Z7204 u18 18) u74 74) u89 89),Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5294,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u116 Z1864 116),(R Z6281 u58 58),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z2674 116),Z6880,(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3721,(R Z7313 u18 18),Z3721,Z3721⟩⟩,⟨⟨Z1181,Z5563,Z1181,Z1181⟩,⟨(R u48 Z2041 48),Z6434,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2993 u114 114),(R Z6971 u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩,⟨Z4761,(R Z7423 u89 89),Z4761,Z4761⟩⟩⟩,⟨⟨⟨(R u67 Z343 67),Z5014,Z7571,(R u67 Z343 67)⟩,⟨(R u96 Z1458 96),Z5954,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2300,(R Z6696 u123 123),Z2300,Z2300⟩,⟨Z3325,(R Z7105 u123 123),Z3325,Z3325⟩⟩,⟨⟨Z671,Z5173,(R Z7704 u89 89),Z671⟩,⟨(R u32 Z1636 32),Z6138,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2429 112),(R (R Z6795 u18 18) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3559,(R Z7226 u74 74),Z3559,Z3559⟩⟩,⟨⟨(R u116 Z1028 116),Z5357,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u34 Z1931 34),(R Z6306 u89 89),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u118 Z2763 118),(R Z6901 u74 74),(R u118 Z2763 118),(R u118 Z2763 118)⟩,⟨Z3826,Z7335,Z3826,Z3826⟩⟩,⟨⟨(R u32 Z1206 32),Z5597,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6464,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u116 Z3092 116),Z7002,(R u116 Z3092 116),(R u116 Z3092 116)⟩,⟨Z4812,Z7457,Z4812,Z4812⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32859 ok32859)
