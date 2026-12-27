import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1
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
private def s37832 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 1107978974741299242) (lf 57349)) (node (lf 828759099802173604) (lf 8855148803294062952464) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1630279) (lf 9372081014206750490710) (lf 1630279) (lf 1630279)) (node (lf 133056612319394) (lf 9076689871766028861448) (lf 133056612319394) (lf 133056612319394))) (node (node (lf 24740152582149) (lf 3506557) (lf 1108016358136594536) (lf 24740152582149)) (node (lf 1071961176731410598) (lf 7600842271570151194654) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5436465227) (lf 88520618999828) (lf 5436465227) (lf 5436465227)) (node (lf 13577380161132323209264) (lf 891789699818504204) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 116560313417877) (lf 927831144039825438) (lf 116560313417877) (lf 116560313417877)) (node (lf 65425170161703) (lf 7822230230848925761582) (lf 65425170161703) (lf 65425170161703)) (node (lf 1761367) (lf 1157560355573907498) (lf 1761367) (lf 1761367)) (node (lf 140204578857147) (lf 945837292588253204) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 270361) (lf 1116992774085738550) (lf 270361) (lf 270361)) (node (lf 4094124077) (lf 9371846811632964010042) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956933029675210) (lf 6051162634893771505672) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293453) (lf 1125990074984333348) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483200005) (lf 3457357) (lf 945853786067976242) (lf 2483200005)) (node (lf 102816082649227) (lf 8043564121643404345360) (lf 102816082649227) (lf 102816082649227)) (node (lf 1035945575865442438) (lf 1157502079175065608) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7047028777) (lf 1107960283043627016) (lf 7047028777) (lf 7047028777))) (node (node (lf 112711552966797) (lf 837759150552727568) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879686313) (lf 7379481348182792060968) (lf 11879686313) (lf 11879686313)) (node (lf 1071978771065200842) (lf 1157540563961659428) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 8389599349) (lf 1125976880844800012) (lf 8389599349) (lf 8389599349))) (node (node (lf 1253401) (lf 954855490918711336) (lf 1253401) (lf 1253401)) (node (lf 16577388711) (lf 8855337970971087274030) (lf 16577388711) (lf 16577388711)) (node (lf 16577650899) (lf 1157562555134066738) (lf 16577650899) (lf 16577650899)) (node (lf 16980598973) (lf 747687705076613156) (lf 16980598973) (lf 16980598973))) (node (node (lf 2751766533) (lf 1117002669690388552) (lf 2751766533) (lf 2751766533)) (node (lf 12684992669) (lf 9372062984415078187066) (lf 12684992669) (lf 12684992669)) (node (lf 14832804045) (lf 7305577260705321746440) (lf 14832804045) (lf 14832804045)) (node (lf 3375389) (lf 891803992664358950) (lf 3375389) (lf 3375389)))) (node (node (node (lf 22541666230281) (lf 3440993) (lf 945864781184254022) (lf 22541666230281)) (node (lf 12684992683) (lf 9150539902853831098384) (lf 12684992683) (lf 12684992683)) (node (lf 50033081278475) (lf 88519813791752) (lf 50033081278475) (lf 50033081278475)) (node (lf 15772262573) (lf 6272631652368769122316) (lf 15772262573) (lf 15772262573))) (node (node (lf 1140957193) (lf 900809545872900120) (lf 1140957193) (lf 1140957193)) (node (lf 133603213631667) (lf 9297996775047603634216) (lf 133603213631667) (lf 133603213631667)) (node (lf 16174948559) (lf 1157533967026012198) (lf 16174948559) (lf 16174948559)) (node (lf 140204444672183) (lf 8781397857995132813332) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 12550660253) (lf 1080958479508570156) (lf 12550660253) (lf 12550660253)) (node (lf 16711622839) (lf 9371909855430677545006) (lf 16711622839) (lf 16711622839)) (node (lf 14564384969) (lf 1071967772794011722) (lf 14564384969) (lf 14564384969)) (node (lf 9445881521099734106334) (lf 7748434241857140441124) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1324087980348203014) (lf 1135023665269669972) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 12819325087) (lf 9298276015816687157320) (lf 12819325087) (lf 12819325087)) (node (lf 14967070927) (lf 738665113464373256) (lf 14967070927) (lf 14967070927)) (node (lf 3309863) (lf 1125991174495961126) (lf 3309863) (lf 3309863)))) (node (node (node (lf 900812294652502150) (lf 3539313) (lf 111058459885642) (lf 900812294652502150)) (node (lf 4228243499) (lf 7379454319987958022172) (lf 4228243499) (lf 4228243499)) (node (lf 1495245659191222284) (lf 141296640262156) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 1648379043718479918) (lf 6567806579146423091212) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 5570453523) (lf 900809546141335580) (lf 5570453523) (lf 5570453523)) (node (lf 103915996995749) (lf 9371909852132142661672) (lf 103915996995749) (lf 103915996995749)) (node (lf 133605092925651) (lf 801734202965245994) (lf 133605092925651) (lf 133605092925651)) (node (lf 113643749955258445145505848) (lf 801722104512135188) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10478164998020239958036) (lf 900818892459933748) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 11585104751533025091626) (lf 9150485880549023481910) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 12765696389844770185298) (lf 1157562557281550418) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3227907) (lf 909817292467552292) (lf 3227907) (lf 3227907))) (node (node (lf 57727112241189) (lf 6198790635077291409424) (lf 57727112241189) (lf 57727112241189)) (node (lf 1548473) (lf 9298140911126400680014) (lf 1548473) (lf 1548473)) (node (lf 1810649) (lf 7748398197666958622728) (lf 1810649) (lf 1810649)) (node (lf 3424565) (lf 909820590197129258) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 155655) (lf 3424585) (lf 7748524321546269409330) (lf 155655)) (node (lf 828759099802157192) (lf 6346436645261274316816) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1468216364308684806) (lf 9298276025712291807322) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 16577847527) (lf 909801899304763400) (lf 16577847527) (lf 16577847527))) (node (node (lf 42334217707533) (lf 3441023) (lf 1126035154961088616) (lf 42334217707533)) (node (lf 3288719401) (lf 9150368773764572102686) (lf 3288719401) (lf 3288719401)) (node (lf 7449731147) (lf 88520619098132) (lf 7449731147) (lf 7449731147)) (node (lf 16175194321) (lf 909804097522712588) (lf 16175194321) (lf 16175194321))) (node (node (lf 12282175623) (lf 1080953531370700830) (lf 12282175623) (lf 12282175623)) (node (lf 135802102669491) (lf 7379517380278345973806) (lf 135802102669491) (lf 135802102669491)) (node (lf 12618104422856315822162) (lf 1157533967831318578) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 138004481663163) (lf 81371645935636) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1319065) (lf 927843788759089210) (lf 1319065) (lf 1319065)) (node (lf 4094074909) (lf 9298086856935755857978) (lf 4094074909) (lf 4094074909)) (node (lf 8389369947) (lf 7305541231908302716936) (lf 8389369947) (lf 8389369947)) (node (lf 3408145) (lf 7453250308979743342630) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4764803079) (lf 3277139) (lf 1107983372787712050) (lf 4764803079)) (node (lf 8633913990596238000266) (lf 9371729694952907980816) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135754527527676485877768) (lf 738678858701897736) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66527500509225) (lf 6124985642184786214924) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 918828892453707914) (lf 963859940119330832) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16174686377) (lf 9150368779262130241576) (lf 16174686377) (lf 16174686377)) (node (lf 5436465229) (lf 141298250874916) (lf 5436465229) (lf 5436465229)) (node (lf 66528305913909) (lf 7305649324896429572116) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10330573028833030774804) (lf 1116985077504344104) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 3825655849) (lf 9371864819434403758126) (lf 3825655849) (lf 3825655849)) (node (lf 16577650887) (lf 108862456528966) (lf 16577650887) (lf 16577650887)) (node (lf 115457138711704186634747998) (lf 9224119724561060380708) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 10773132750418941878276) (lf 1135019267223158860) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 4228341815) (lf 9150512912042392404040) (lf 4228341815) (lf 4228341815)) (node (lf 14832738461) (lf 8781316786604770230280) (lf 14832738461) (lf 14832738461)) (node (lf 3490077) (lf 8781559997477323096102) (lf 3490077) (lf 3490077)))) (node (node (node (lf 79790579942186610048679940) (lf 3211631) (lf 1107994367903989830) (lf 79790579942186610048679940)) (node (lf 11879686285) (lf 9372026932528314974224) (lf 11879686285) (lf 11879686285)) (node (lf 1486237360290619402) (lf 725160913262510092) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16980222125) (lf 7748371178268217606156) (lf 16980222125) (lf 16980222125))) (node (node (lf 5435957257) (lf 963859940656201752) (lf 5435957257) (lf 5435957257)) (node (lf 1089973376620322978) (lf 8043681228427855724584) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14027432081) (lf 1157540564095877158) (lf 14027432081) (lf 14027432081)) (node (lf 140204310323383) (lf 6567806583544469602324) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 14698373277) (lf 837765199141748782) (lf 14698373277) (lf 14698373277)) (node (lf 12416524441) (lf 9371927869829187059758) (lf 12416524441) (lf 12416524441)) (node (lf 16711885013) (lf 1107996569813041226) (lf 16711885013) (lf 16711885013)) (node (lf 2105473) (lf 9076599815166644076580) (lf 2105473) (lf 2105473))) (node (node (lf 127005875314855) (lf 1135024764781297750) (lf 127005875314855) (lf 127005875314855)) (node (lf 17114325175) (lf 9298113888429124780108) (lf 17114325175) (lf 17114325175)) (node (lf 17114587351) (lf 6567788562548890320904) (lf 17114587351) (lf 17114587351)) (node (lf 3244331) (lf 801734199140040746) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2885787659) (lf 3277175) (lf 9076870052035007725642) (lf 2885787659)) (node (lf 91277957943850287122169894) (lf 7895990175650529263644) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1679563) (lf 141296640360460) (lf 1679563) (lf 1679563)) (node (lf 140203773485263) (lf 765688909446594572) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 46731190542357) (lf 963859940924637212) (lf 46731190542357) (lf 46731190542357)) (node (lf 6936804533563976614036) (lf 9371927866530652176424) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 133055538430163) (lf 945849391041364010) (lf 133055538430163) (lf 133055538430163)) (node (lf 1153058410315055288) (lf 7748524305053594992660) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12684861589) (lf 963869287243235380) (lf 12684861589) (lf 12684861589)) (node (lf 12685107371) (lf 9298122883533751631926) (lf 12685107371) (lf 12685107371)) (node (lf 14832853195) (lf 17247928424) (lf 14832853195) (lf 14832853195)) (node (lf 3318163) (lf 8781596025174830497828) (lf 3318163) (lf 3318163))) (node (node (lf 57727112224777) (lf 6198808649475800924176) (lf 57727112224777) (lf 57727112224777)) (node (lf 1515697) (lf 9372026966613175435342) (lf 1515697) (lf 1515697)) (node (lf 1777873) (lf 9076563770976462258184) (lf 1777873) (lf 1777873)) (node (lf 3391803) (lf 945849387216158762) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335431) (lf 3162443) (lf 9076689894855773044786) (lf 1335431)) (node (lf 1342104577880981547) (lf 7600833256674315042832) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 127007486189767) (lf 9372063014101892137072) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577781927) (lf 9076743914961557405704) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000833945388945089052676) (lf 734170311808974864) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7583703085) (lf 7600977379558972555294) (lf 7583703085) (lf 7583703085)) (node (lf 131405666967751) (lf 747687708901818404) (lf 131405666967751) (lf 131405666967751)) (node (lf 1153054011731607728) (lf 9224281840953506480140) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 14429708423) (lf 774711505823563816) (lf 14429708423) (lf 14429708423)) (node (lf 12819292339) (lf 9150404811357684154414) (lf 12819292339) (lf 12819292339)) (node (lf 14564384979) (lf 97867340251186) (lf 14564384979) (lf 14564384979)) (node (lf 9298289549712696230074) (lf 1107966880113393684) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1400995) (lf 1080966176089964602) (lf 1400995) (lf 1400995)) (node (lf 8389107741) (lf 9298122885732774887482) (lf 8389107741) (lf 8389107741)) (node (lf 6241820701) (lf 8781280757807751200776) (lf 6241820701) (lf 6241820701)) (node (lf 3522833) (lf 7305712385186817523750) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1122439) (lf 3359063) (lf 1107983372787810354) (lf 1122439)) (node (lf 33538124898341) (lf 7600977371862391160848) (lf 33538124898341) (lf 33538124898341)) (node (lf 13490512009) (lf 801729253485199368) (lf 13490512009) (lf 13490512009)) (node (lf 1925291) (lf 7453151215494289850380) (lf 1925291) (lf 1925291))) (node (node (lf 5301985297) (lf 734172511369134104) (lf 5301985297) (lf 5301985297)) (node (lf 32439150206995) (lf 7379517376979811090472) (lf 32439150206995) (lf 32439150206995)) (node (lf 5436448841) (lf 90168611471396) (lf 5436448841) (lf 5436448841)) (node (lf 69827109511255) (lf 8781388850795878055956) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12416393365) (lf 810742501865848876) (lf 12416393365) (lf 12416393365)) (node (lf 3825639449) (lf 9150512897748741242926) (lf 3825639449) (lf 3825639449)) (node (lf 5973401673) (lf 108862456627270) (lf 5973401673) (lf 5973401673)) (node (lf 115457138711701987074490430) (lf 7748398213060121411620) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 98967322140834) (lf 981897979403911246) (lf 98967322140834) (lf 98967322140834)) (node (lf 4228309039) (lf 9150548940839411433544) (lf 4228309039) (lf 4228309039)) (node (lf 8523604059) (lf 6125057697579801018376) (lf 8523604059) (lf 8523604059)) (node (lf 3440927) (lf 945847188998209574) (lf 3440927) (lf 3440927)))) (node (node (node (lf 110512261111943) (lf 3309935) (lf 9224444002425929318470) (lf 110512261111943)) (node (lf 12684992653) (lf 7379454317788934766616) (lf 12684992653) (lf 12684992653)) (node (lf 120410282221707) (lf 747686058225090572) (lf 120410282221707) (lf 120410282221707)) (node (lf 138554170245292) (lf 9076536751577721241612) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 114910844559497) (lf 1134996726496591896) (lf 114910844559497) (lf 114910844559497)) (node (lf 64325524299827) (lf 9371864816135868874792) (lf 64325524299827) (lf 64325524299827)) (node (lf 1728595) (lf 1071947981584711718) (lf 1728595) (lf 1728595)) (node (lf 9372063017957968363702) (lf 765693307493105684) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 14698373259) (lf 963865988708352046) (lf 14698373259) (lf 14698373259)) (node (lf 1531963) (lf 9372062977818008420398) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 141301337882706) (lf 16711884953) (lf 16711884953)) (node (lf 1056881) (lf 891802893152731172) (lf 1056881) (lf 1056881))) (node (node (lf 6715398561535624495238) (lf 1135026963804553306) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 516157) (lf 9372081008709192351820) (lf 516157) (lf 516157)) (node (lf 17114587295) (lf 747672311913824264) (lf 17114587295) (lf 17114587295)) (node (lf 3391789) (lf 7453376411968333201450) (lf 3391789) (lf 3391789)))) (node (node (node (lf 5033517067) (lf 3449251) (lf 115456506396754) (lf 5033517067)) (node (lf 105015105904807) (lf 9298113862040845713436) (lf 105015105904807) (lf 105015105904807)) (node (lf 1712333) (lf 747686058761961492) (lf 1712333) (lf 1712333)) (node (lf 9372026984762366017742) (lf 9224137725765430362124) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 83418980840616371454885892) (lf 1134996726765027356) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 846776247694688404) (lf 9298275998224501112872) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 12544308438262711230484) (lf 93467146256426) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 69827377979451) (lf 9076689878363098628116) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1302559) (lf 1135006073083625524) (lf 1302559) (lf 1302559)) (node (lf 138001528610995) (lf 9372026953419035902006) (lf 138001528610995) (lf 138001528610995)) (node (lf 14967070931) (lf 141304022384744) (lf 14967070931) (lf 14967070931)) (node (lf 3449251) (lf 1071946878650482724) (lf 3449251) (lf 3449251))) (node (node (lf 97318121824421) (lf 6198817656675055681552) (lf 97318121824421) (lf 97318121824421)) (node (lf 2105521) (lf 9372081013107238862932) (lf 2105521) (lf 2105521)) (node (lf 1712289) (lf 7748434226463977652232) (lf 1712289) (lf 1712289)) (node (lf 3408193) (lf 9224317886243199926314) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1409359877) (lf 3293515) (lf 8781560004074392862770) (lf 1409359877)) (node (lf 102816082665643) (lf 7527055287578597376016) (lf 102816082665643) (lf 102816082665643)) (node (lf 1035945575865450695) (lf 17247830049) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 7584161865) (lf 1125974681821446152) (lf 7584161865) (lf 7584161865))) (node (node (lf 112711552835723) (lf 774708755769425936) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879702701) (lf 9298086841542593069086) (lf 11879702701) (lf 11879702701)) (node (lf 131406606491847) (lf 909817295487451172) (lf 131406606491847) (lf 131406606491847)) (node (lf 16846315731) (lf 1107962482066784268) (lf 16846315731) (lf 16846315731))) (node (node (lf 117658348617862) (lf 837761900606865448) (lf 117658348617862) (lf 117658348617862)) (node (lf 16577388723) (lf 9150422825756193669166) (lf 16577388723) (lf 16577388723)) (node (lf 122609976631495) (lf 141299190497330) (lf 122609976631495) (lf 122609976631495)) (node (lf 114852675792889672658288700) (lf 6567788577942053109796) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 24741763391493) (lf 918844286085726280) (lf 24741763391493) (lf 24741763391493)) (node (lf 16980091067) (lf 9150666026733141884986) (lf 16980091067) (lf 16980091067)) (node (lf 14832853205) (lf 6051198663690790535176) (lf 14832853205) (lf 14832853205)) (node (lf 3424537) (lf 801732000922091558) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1630343) (lf 3539291) (lf 8781560015069509140550) (lf 1630343)) (node (lf 97318390292645) (lf 8043708236831480463376) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564270217) (lf 88519813693448) (lf 14564270217) (lf 14564270217)) (node (lf 16846250187) (lf 666609718449569804) (lf 16846250187) (lf 16846250187))) (node (node (lf 9961593097067841011718) (lf 783715955561054232) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 1378133375436873746) (lf 7600896320263237877800) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 5436416017) (lf 765703206922960934) (lf 5436416017) (lf 5436416017)) (node (lf 1684415537923153974) (lf 6272640663966070390804) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 119307280490633) (lf 918828892922937388) (lf 119307280490633) (lf 119307280490633)) (node (lf 8120639513) (lf 9298113871936450363438) (lf 8120639513) (lf 8120639513)) (node (lf 8120901705) (lf 945866983227408458) (lf 8120901705) (lf 8120901705)) (node (lf 140204578824415) (lf 9076563786369625047076) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 30239321546759) (lf 1144027565989544014) (lf 30239321546759) (lf 30239321546759)) (node (lf 8523341871) (lf 9298140907827865796680) (lf 8523341871) (lf 8523341871)) (node (lf 6376054815) (lf 7453223270889304653832) (lf 6376054815) (lf 6376054815)) (node (lf 3309861) (lf 1125991174495862822) (lf 3309861) (lf 3309861)))) (node (node (node (lf 110512261243017) (lf 3441009) (lf 8781596046065551425610) (lf 110512261243017)) (node (lf 3288719403) (lf 9372080980121890029592) (lf 3288719403) (lf 3288719403)) (node (lf 1053962173263995018) (lf 891801246301208588) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 69826572574767) (lf 7305658327697637818380) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 936845490254913672) (lf 774708756574732316) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 64324987297813) (lf 9298086847040151207976) (lf 64324987297813) (lf 64324987297813)) (node (lf 1522263958689046546) (lf 1107976778603741222) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 9372058511608756486326) (lf 9224137730163476873236) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 119859250954378) (lf 1135002774548742190) (lf 119859250954378) (lf 119859250954378)) (node (lf 34638576115755) (lf 9150566944242804670516) (lf 34638576115755) (lf 34638576115755)) (node (lf 67626206978131) (lf 141301337981010) (lf 67626206978131) (lf 67626206978131)) (node (lf 2105585) (lf 9224263839749136498724) (lf 2105585) (lf 2105585))) (node (node (lf 1384489) (lf 1144050655733727352) (lf 1384489) (lf 1384489)) (node (lf 1564857) (lf 9298122896727891165262) (lf 1564857) (lf 1564857)) (node (lf 1827033) (lf 9224119709167897591816) (lf 1827033) (lf 1827033)) (node (lf 3227955) (lf 891806192492920874) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1400971) (lf 3219847) (lf 1108000964973854802) (lf 1400971)) (node (lf 855780697969082534) (lf 7379454321087469649950) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 14832738445) (lf 801729254290505748) (lf 14832738445) (lf 14832738445)) (node (lf 9372026984762097385646) (lf 801717707270930444) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 117110136348821) (lf 810737553727979550) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424767508531) (lf 7895990184446622285868) (lf 65424767508531) (lf 65424767508531)) (node (lf 14295916693) (lf 93466273333281) (lf 14295916693) (lf 14295916693)) (node (lf 140204713140411) (lf 8781559987581718446100) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 14966841503) (lf 927841589735833654) (lf 14966841503) (lf 14966841503)) (node (lf 16845856947) (lf 8043681238323460374586) (lf 16845856947) (lf 16845856947)) (node (lf 138003407855819) (lf 141303753916532) (lf 138003407855819) (lf 138003407855819)) (node (lf 3178761) (lf 1071946879053185060) (lf 3178761) (lf 3178761))) (node (node (lf 101716168335497) (lf 7526983229984559317008) (lf 101716168335497) (lf 101716168335497)) (node (lf 14228750536) (lf 9150666042126304673878) (lf 14228750536) (lf 14228750536)) (node (lf 1892515) (lf 7453376393276635529224) (lf 1892515) (lf 1892515)) (node (lf 3522881) (lf 1125993373519118378) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90117) (lf 3260743) (lf 1125993373519216682) (lf 90117)) (node (lf 792726454291169416) (lf 9150296708473952649232) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 47834058006599) (lf 9150666044325327929434) (lf 47834058006599) (lf 47834058006599)) (node (lf 958569) (lf 9224263824355973709832) (lf 958569) (lf 958569))) (node (node (lf 42332338626565) (lf 3539325) (lf 1126030756914511976) (lf 42332338626565)) (node (lf 1071961176664260774) (lf 7895990176750040891422) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 61028197556295) (lf 141297177133076) (lf 61028197556295) (lf 61028197556295)) (node (lf 13577380161132323012656) (lf 9076689873965052117004) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 10671562887) (lf 954852741804097566) (lf 10671562887) (lf 10671562887)) (node (lf 11437512784544570728498) (lf 9150395804158429397038) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 65426915254343) (lf 1125993376136511530) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204578791611) (lf 945837293393559572) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 270353) (lf 1144014371850010678) (lf 270353) (lf 270353)) (node (lf 4094124061) (lf 8043708259921224646714) (lf 4094124061) (lf 4094124061)) (node (lf 1810525) (lf 6124949611188743929864) (lf 1810525) (lf 1810525)) (node (lf 3211535) (lf 9224480012531250675748) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1105927) (lf 3490125) (lf 9076743938051301589042) (lf 1105927)) (node (lf 6862972516324592599178) (lf 8855220860888101011472) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1646665) (lf 725160912994074632) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 1125974681821544456) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 774704907479523466) (lf 900809545336029200) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11879686289) (lf 7600842277067709333544) (lf 11879686289) (lf 11879686289)) (node (lf 1071978771065200838) (lf 90166933094433) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 68727597867093) (lf 6125057704176870785044) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 31337759285257) (lf 963862690173468712) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651925158) (lf 9150485876150976970798) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068487) (lf 909835987185123398) (lf 135804653068487) (lf 135804653068487)) (node (lf 1153060609606779068) (lf 8781397866791225835556) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 3557138469) (lf 954875282128011340) (lf 3557138469) (lf 3557138469)) (node (lf 16980091053) (lf 9372080998813587701818) (lf 16980091053) (lf 16980091053)) (node (lf 16980353237) (lf 7453151213295266594824) (lf 16980353237) (lf 16980353237)) (node (lf 3391773) (lf 8781541983078813581350) (lf 3391773) (lf 3391773)))) (node (node (node (lf 40133852274697) (lf 3490145) (lf 9076743949046417866822) (lf 40133852274697)) (node (lf 11611234445) (lf 9150566924451595370512) (lf 11611234445) (lf 11611234445)) (node (lf 12175256455500821782538) (lf 141296371925000) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16980517069) (lf 6567779557548658819084) (lf 16980517069) (lf 16980517069))) (node (node (lf 3288473613) (lf 918823944382414872) (lf 3288473613) (lf 3288473613)) (node (lf 837769598330101922) (lf 9371783751342576058408) (lf 837769598330101922) (lf 837769598330101922)) (node (lf 14027448465) (lf 909818394999078950) (lf 14027448465) (lf 14027448465)) (node (lf 136905775308983) (lf 747678909788897300) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14698143901) (lf 1116987276527599660) (lf 14698143901) (lf 14698143901)) (node (lf 12416622761) (lf 8855419035764380090414) (lf 12416622761) (lf 12416622761)) (node (lf 16711885015) (lf 1157555959674814538) (lf 16711885015) (lf 16711885015)) (node (lf 9445881521099733975230) (lf 801730900605157412) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 100617059377319) (lf 981902377450422358) (lf 100617059377319) (lf 100617059377319)) (node (lf 17114325179) (lf 9372062992111659581512) (lf 17114325179) (lf 17114325179)) (node (lf 17114587355) (lf 9076536749378697986056) (lf 17114587355) (lf 17114587355)) (node (lf 3326247) (lf 7305712387385840779306) (lf 3326247) (lf 3326247)))) (node (node (node (lf 900812294652559497) (lf 3211639) (lf 1107996566927245386) (lf 900812294652559497)) (node (lf 7449468971) (lf 6420241642551826022428) (lf 7449468971) (lf 7449468971)) (node (lf 14027432139) (lf 1071945231396356108) (lf 14027432139) (lf 14027432139)) (node (lf 1648386740299874350) (lf 7305676342096147333132) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1220629) (lf 918823944650850332) (lf 1220629) (lf 1220629)) (node (lf 99517816152213) (lf 8855419032465845207080) (lf 99517816152213) (lf 99517816152213)) (node (lf 133605361361107) (lf 891806195512819754) (lf 133605361361107) (lf 133605361361107)) (node (lf 113643749955257345633878072) (lf 801722105317441556) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10478164998020239958028) (lf 918833290969448500) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 103916399648939) (lf 7896134305132256542774) (lf 103916399648939) (lf 103916399648939)) (node (lf 12765696389844770185290) (lf 130852689133672) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3252619) (lf 9076707901557701165092) (lf 3252619) (lf 3252619))) (node (node (lf 57727649128487) (lf 6420151563962208682000) (lf 57727649128487) (lf 57727649128487)) (node (lf 1548465) (lf 9371927887421373104206) (lf 1548465) (lf 1548465)) (node (lf 1810641) (lf 765686710423339016) (lf 1810641) (lf 1810641)) (node (lf 3359031) (lf 8781559999676346351658) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 155659) (lf 3457353) (lf 891810589734125618) (lf 155659)) (node (lf 1400875) (lf 6420223621556246741008) (lf 1400875) (lf 1400875)) (node (lf 1468220762355195910) (lf 9372063002007264231514) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16040911047) (lf 9076707886164538376200) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217674757) (lf 3473791) (lf 1126035154961088628) (lf 42334217674757)) (node (lf 3288719377) (lf 9297942726354516951070) (lf 3288719377) (lf 3288719377)) (node (lf 7449731143) (lf 141297177231380) (lf 7449731143) (lf 7449731143)) (node (lf 16175194289) (lf 8781559983183671934988) (lf 16175194289) (lf 16175194289))) (node (node (lf 14429659271) (lf 1116982328389730334) (lf 14429659271) (lf 14429659271)) (node (lf 12416639143) (lf 7600878309163263246382) (lf 12416639143) (lf 12416639143)) (node (lf 12618104422856315822150) (lf 1157536166854606898) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 9372081034555501134042) (lf 1107966880113295380) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1319057) (lf 954865386523361338) (lf 1319057) (lf 1319057)) (node (lf 8389107765) (lf 9371873833230728282170) (lf 8389107765) (lf 8389107765)) (node (lf 6241869853) (lf 7453115184498247565320) (lf 6241869853) (lf 6241869853)) (node (lf 3440913) (lf 765703203097755686) (lf 3440913) (lf 3440913)))) (node (node (node (lf 319495) (lf 3293523) (lf 1125997771565629490) (lf 319495)) (node (lf 8633913991695749628042) (lf 7600869285471334072336) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12101532535098593320968) (lf 747686057956655112) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1958123) (lf 6272559594774731063308) (lf 1958123) (lf 1958123))) (node (node (lf 918828892453732493) (lf 1080953530431176720) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16174686353) (lf 9297942731852075089960) (lf 16174686353) (lf 16174686353)) (node (lf 5436465225) (lf 1157555957124677668) (lf 5436465225) (lf 5436465225)) (node (lf 8389566517) (lf 7453223277486374420500) (lf 8389566517) (lf 8389566517))) (node (node (lf 10330573028833030774792) (lf 1134999476013858856) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 3825655833) (lf 7896134300734210031662) (lf 3825655833) (lf 3825655833)) (node (lf 9076798002144061571270) (lf 141300532576326) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 115457138711704186634747966) (lf 6567806592340562624548) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 99517413531813) (lf 1144026466477916236) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228341807) (lf 9298086864632337252424) (lf 4228341807) (lf 4228341807)) (node (lf 16980353181) (lf 666607519426314248) (lf 16980353181) (lf 16980353181)) (node (lf 3522845) (lf 909818391979180070) (lf 3522845) (lf 3522845)))) (node (node (node (lf 79791760533807327459983364) (lf 3244399) (lf 1126008766681907270) (lf 79791760533807327459983364)) (node (lf 103915460010125) (lf 9372080975723843518480) (lf 103915460010125) (lf 103915460010125)) (node (lf 120410416455883) (lf 1157506477490077708) (lf 120410416455883) (lf 120410416455883)) (node (lf 138554573144268) (lf 738667311682322444) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 44533509398537) (lf 981874339165716504) (lf 44533509398537) (lf 44533509398537)) (node (lf 1482805) (lf 9150485872852442087464) (lf 1482805) (lf 1482805)) (node (lf 16174948553) (lf 91270270484518) (lf 16174948553) (lf 16174948553)) (node (lf 140204310192311) (lf 7305676346494193844244) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12550660235) (lf 900815593925050414) (lf 12550660235) (lf 12550660235)) (node (lf 16711622825) (lf 9150666020136072118318) (lf 16711622825) (lf 16711622825)) (node (lf 14564368537) (lf 1157560357721391178) (lf 14564368537) (lf 14564368537)) (node (lf 1056895) (lf 9224173767756588924964) (lf 1056895) (lf 1056895))) (node (node (lf 127004935774343) (lf 1144031964036055126) (lf 127004935774343) (lf 127004935774343)) (node (lf 12819226783) (lf 9371900864724097204300) (lf 12819226783) (lf 12819226783)) (node (lf 14967038111) (lf 7305658325498614562824) (lf 14967038111) (lf 14967038111)) (node (lf 3260715) (lf 8781451913285289263146) (lf 3260715) (lf 3260715)))) (node (node (node (lf 5033271307) (lf 3309943) (lf 1107996566927343690) (lf 5033271307)) (node (lf 97318524510375) (lf 7822338307344378200092) (lf 97318524510375) (lf 97318524510375)) (node (lf 13758980237) (lf 1107974028415385612) (lf 13758980237) (lf 13758980237)) (node (lf 140203773452463) (lf 8781415867995595816972) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46732801155093) (lf 981874339434151964) (lf 46732801155093) (lf 46732801155093)) (node (lf 846777897163571364) (lf 9150666016837537234984) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 133055538446547) (lf 1157540564364312618) (lf 133055538446547) (lf 133055538446547)) (node (lf 140754200232120) (lf 891794097059708948) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 12684861581) (lf 981883685752750132) (lf 12684861581) (lf 12684861581)) (node (lf 16845873339) (lf 9150566945342316298294) (lf 16845873339) (lf 16845873339)) (node (lf 16846135515) (lf 135247849914401) (lf 16846135515) (lf 16846135515)) (node (lf 3326211) (lf 945846089486581796) (lf 3326211) (lf 3326211))) (node (node (lf 57728185999369) (lf 6420169578360718196752) (lf 57728185999369) (lf 57728185999369)) (node (lf 1515681) (lf 9372062995410194464846) (lf 1515681) (lf 1515681)) (node (lf 2105561) (lf 9224137723566407106568) (lf 2105561) (lf 2105561)) (node (lf 3506491) (lf 8781596028473365381162) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335435) (lf 3195211) (lf 9224263847445717893170) (lf 1335435)) (node (lf 1342097980676988938) (lf 7895981161854204739600) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 113812943986823) (lf 9372081028500401651824) (lf 113812943986823) (lf 113812943986823)) (node (lf 15503777959) (lf 1071931485487693832) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000834017446539126980612) (lf 734172510832263184) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288670225) (lf 8043708244528061857822) (lf 3288670225) (lf 3288670225)) (node (lf 122609439695047) (lf 765702107411333156) (lf 122609439695047) (lf 122609439695047)) (node (lf 16846348531) (lf 945832894541742092) (lf 16846348531) (lf 16846348531))) (node (node (lf 14429905055) (lf 783718705078321192) (lf 14429905055) (lf 14429905055)) (node (lf 135802505322675) (lf 9297978763947629002798) (lf 135802505322675) (lf 135802505322675)) (node (lf 135804250415303) (lf 141299190399026) (lf 135804250415303) (lf 135804250415303)) (node (lf 9372076526007534436538) (lf 1125981278891311124) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1466531) (lf 1116994973108994106) (lf 1466531) (lf 1466531)) (node (lf 12685107381) (lf 9371909862027747311674) (lf 12685107381) (lf 12685107381)) (node (lf 8389369933) (lf 630578722407284744) (lf 8389369933) (lf 8389369933)) (node (lf 3277077) (lf 7748434242956652068902) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208302727) (lf 3424599) (lf 1125997771565727794) (lf 11208302727)) (node (lf 24741897609229) (lf 7896125277042280857616) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614601) (lf 891801246032773128) (lf 114912455614601) (lf 114912455614601)) (node (lf 16846282987) (lf 7748299120674179547148) (lf 16846282987) (lf 16846282987))) (node (node (lf 5301985287) (lf 734173610880778264) (lf 5301985287) (lf 5301985287)) (node (lf 32439284424723) (lf 8855256902879259574312) (lf 32439284424723) (lf 32439284424723)) (node (lf 7583965261) (lf 141298250973220) (lf 7583965261) (lf 7583965261)) (node (lf 69827109511223) (lf 738671710534139924) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 12416393353) (lf 819749701120606252) (lf 12416393353) (lf 12416393353)) (node (lf 8120639541) (lf 9298086850338686091310) (lf 8120639541) (lf 8120639541)) (node (lf 8120901719) (lf 141300532674630) (lf 8120901719) (lf 8120901719)) (node (lf 140204578889967) (lf 765702103586127908) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 98967590576290) (lf 1080977171206242382) (lf 98967590576290) (lf 98967590576290)) (node (lf 4228309023) (lf 9298122893429356281928) (lf 4228309023) (lf 4228309023)) (node (lf 6376087583) (lf 6272631650169745866760) (lf 6376087583) (lf 6376087583)) (node (lf 3490079) (lf 1071947978162110502) (lf 3490079) (lf 3490079)))) (node (node (node (lf 92919001391241) (lf 3342703) (lf 1107994367904088134) (lf 92919001391241)) (node (lf 6936768500368374268044) (lf 7600842268271616311320) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 120410416439435) (lf 1157516373094875148) (lf 120410416439435) (lf 120410416439435)) (node (lf 138554572898476) (lf 9224110704167666089996) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 792721505079361672) (lf 1144003925751349272) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 29140480991253) (lf 7896134297435675148328) (lf 29140480991253) (lf 29140480991253)) (node (lf 50033618231379) (lf 1157555957258895398) (lf 50033618231379) (lf 50033618231379)) (node (lf 9372063017957968232630) (lf 8781415872393642328084) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 102265185861770) (lf 981880387217866798) (lf 102265185861770) (lf 102265185861770)) (node (lf 33539064487979) (lf 9372080992216517935150) (lf 33539064487979) (lf 33539064487979)) (node (lf 9150562459341049888920) (lf 1071972170840522834) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 2105599) (lf 8781541981979301953572) (lf 2105599) (lf 2105599))) (node (node (lf 8486285992611741450374) (lf 1117024659922944112) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 499745) (lf 8043744299713359953998) (lf 499745) (lf 499745)) (node (lf 9371950412022486253726) (lf 8781397851398063046664) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3506477) (lf 7748524317148222898218) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1155211) (lf 3473785) (lf 1108000964973756498) (lf 1155211)) (node (lf 131403384971431) (lf 9372026939125384740892) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027432077) (lf 1157516373631746068) (lf 14027432077) (lf 14027432077)) (node (lf 9372026984762366017710) (lf 7453286323483111211020) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 99516339658901) (lf 756694358199435294) (lf 99516339658901) (lf 99516339658901)) (node (lf 846777897163456660) (lf 9372062974519473537064) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14564368595) (lf 141298653528106) (lf 14564368595) (lf 14564368595)) (node (lf 68727731871803) (lf 9224263830953043476500) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1288081174635479071) (lf 1144013272338382900) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 16845889723) (lf 9372062982216054931510) (lf 16845889723) (lf 16845889723)) (node (lf 138003676356811) (lf 141303217029230) (lf 138003676356811) (lf 138003676356811)) (node (lf 3482023) (lf 90167738957860) (lf 3482023) (lf 3482023))) (node (node (lf 101716168335525) (lf 6346391609265000529936) (lf 101716168335525) (lf 101716168335525)) (node (lf 2105505) (lf 9150566962934502342742) (lf 2105505) (lf 2105505)) (node (lf 9445732885817342951584) (lf 801715507442368520) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3440961) (lf 1071950177185366058) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 2483101701) (lf 3342667) (lf 909824989048946738) (lf 2483101701)) (node (lf 96218878664843) (lf 7600842263873569800208) (lf 96218878664843) (lf 96218878664843)) (node (lf 963883583378350214) (lf 141303216980001) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 7584161833) (lf 1071931485890396168) (lf 7584161833) (lf 7584161833))) (node (node (lf 95118293082253) (lf 783715955024183312) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702697) (lf 9371873817837565493278) (lf 11879702697) (lf 11879702697)) (node (lf 8781650092566125297862) (lf 945846087204503585) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846315699) (lf 1125976880844701708) (lf 16846315699) (lf 16846315699))) (node (node (lf 117659959279768) (lf 900812295390167080) (lf 117659959279768) (lf 117659959279768)) (node (lf 12819292327) (lf 9297996778346138517550) (lf 12819292327) (lf 12819292327)) (node (lf 14967038163) (lf 1107983372787269665) (lf 14967038163) (lf 14967038163)) (node (lf 14020102025499227422780) (lf 7305658340891777351716) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 3020234789) (lf 927851485340483656) (lf 3020234789) (lf 3020234789)) (node (lf 12685058221) (lf 9298239979323086733370) (lf 12685058221) (lf 12685058221)) (node (lf 14832853197) (lf 6124985639985762959368) (lf 14832853197) (lf 14832853197)) (node (lf 3473689) (lf 9076599816266155704358) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13356032135) (lf 3318163) (lf 909835984165224518) (lf 13356032135)) (node (lf 11879686315) (lf 9150512881256066826256) (lf 11879686315) (lf 11879686315)) (node (lf 972891882211819656) (lf 141296371826696) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16846250155) (lf 9076464693983683182604) (lf 16846250155) (lf 16846250155))) (node (node (lf 9961593105863934033926) (lf 810737553325326360) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 102816619602099) (lf 8043618178033072422952) (lf 102816619602099) (lf 102816619602099)) (node (lf 7583965201) (lf 1157518573862993958) (lf 7583965201) (lf 7583965201)) (node (lf 1684412239320891446) (lf 6567788569145960087572) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 119309428007061) (lf 927836092177694764) (lf 119309428007061) (lf 119309428007061)) (node (lf 12416639157) (lf 8855401021365870575662) (lf 12416639157) (lf 12416639157)) (node (lf 5973286937) (lf 1157540566511796298) (lf 5973286937) (lf 5973286937)) (node (lf 140204578824383) (lf 9224137738959569895460) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10846928735012546469894) (lf 981901277938794580) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 8523341855) (lf 9371927884122838220872) (lf 8523341855) (lf 8523341855)) (node (lf 6375989279) (lf 7748371176069194350600) (lf 6375989279) (lf 6375989279)) (node (lf 3211559) (lf 1071947978564812838) (lf 3211559) (lf 3211559)))) (node (node (node (lf 756688309946753158) (lf 3457393) (lf 945866980207509578) (lf 756688309946753158)) (node (lf 3288719399) (lf 6346391615862070296604) (lf 3288719399) (lf 3288719399)) (node (lf 1053962173398212746) (lf 909815644810723340) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 62129856700463) (lf 7453232280287582666764) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7674638256168252833928) (lf 783715955829489692) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 93091568025198314593222676) (lf 9371873823335123632168) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1522266157712302098) (lf 1157560355305472038) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 66528440393833) (lf 7305712375291212873748) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 119859250970762) (lf 1144009973803499566) (lf 119859250970762) (lf 119859250970762)) (node (lf 67624193450027) (lf 9372026952319524274228) (lf 67624193450027) (lf 67624193450027)) (node (lf 67626206978123) (lf 1108000964973576225) (lf 67626206978123) (lf 67626206978123)) (node (lf 3162371) (lf 7748542328248197529636) (lf 3162371) (lf 3162371))) (node (node (lf 26940786663461) (lf 1144052854756982908) (lf 26940786663461) (lf 26940786663461)) (node (lf 1564849) (lf 9371909873022863589454) (lf 1564849) (lf 1564849)) (node (lf 1827025) (lf 6567806576947399835656) (lf 1827025) (lf 1827025)) (node (lf 3277107) (lf 9076689890457726533674) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1663115) (lf 3375485) (lf 1126015363751772242) (lf 1663115)) (node (lf 8781505959783715651750) (lf 6420241643651337650206) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1679501) (lf 1157522970701611028) (lf 1679501) (lf 1679501)) (node (lf 9372022478413690945710) (lf 9076599801972504543244) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 98966516727957) (lf 819744752982736926) (lf 98966516727957) (lf 98966516727957)) (node (lf 65424767508519) (lf 9372026947921477763116) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564368533) (lf 93469293838378) (lf 14564368533) (lf 14564368533)) (node (lf 139105067229403) (lf 909808496374530068) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 1318945) (lf 963870386754863158) (lf 1318945) (lf 1318945)) (node (lf 16845856939) (lf 8855337977568157040698) (lf 16845856939) (lf 16845856939)) (node (lf 14698569931) (lf 141304022384756) (lf 14698569931) (lf 14698569931)) (node (lf 3211529) (lf 9076870031144286797860) (lf 3211529) (lf 3211529))) (node (node (lf 97318121808009) (lf 7600770206279531741200) (lf 97318121808009) (lf 97318121808009)) (node (lf 1671368) (lf 9372026971011221946454) (lf 1671368) (lf 1671368)) (node (lf 1990891) (lf 7748524298456525225992) (lf 1990891) (lf 1990891)) (node (lf 3547567) (lf 1071950177588068394) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 9224480015829785559082) (lf 155653)) (node (lf 828755251310133384) (lf 9297870661063897497616) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1468220762757857351) (lf 9298239996915272777818) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 860197) (lf 7748542312855034740744) (lf 860197) (lf 860197))) (node (node (lf 24740957921293) (lf 3359103) (lf 135247850012776) (lf 24740957921293)) (node (lf 1450033) (lf 8043564129339985739806) (lf 1450033) (lf 1450033)) (node (lf 5302214727) (lf 1071945231933227028) (lf 5302214727) (lf 5302214727)) (node (lf 111225898279995991730552880) (lf 9224263826554996965388) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 12282224793) (lf 963859941058854942) (lf 12282224793) (lf 12282224793)) (node (lf 101717107957927) (lf 9297969756748374245422) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232641470535) (lf 1157562554597195818) (lf 52232641470535) (lf 52232641470535)) (node (lf 140204578660539) (lf 9076743921558627172372) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1319071) (lf 900822190994817082) (lf 1319071) (lf 1319071)) (node (lf 8389107771) (lf 8855364999165921312826) (lf 8389107771) (lf 8389107771)) (node (lf 6241869909) (lf 6272523563778688778248) (lf 6241869909) (lf 6241869909)) (node (lf 3244303) (lf 6567806593440074252326) (lf 3244303) (lf 3244303)))) (node (node (node (lf 73735) (lf 3195219) (lf 1071954575231877170) (lf 73735)) (node (lf 8633913991695816810658) (lf 9150368766067990708240) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 57729796874311) (lf 1157506477221642248) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642281) (lf 9224479997138087886856) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 918820095555379338) (lf 918823943845543952) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16174686381) (lf 8043564134837543878696) (lf 16174686381) (lf 16174686381)) (node (lf 1071978770998051014) (lf 90170758856740) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 68727597867061) (lf 6272631656766815633428) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10330428900450345582600) (lf 981877088682983464) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1515577) (lf 9371846805035894243374) (lf 1515577) (lf 1515577)) (node (lf 14967038151) (lf 1157536168196784198) (lf 14967038151) (lf 14967038151)) (node (lf 2089087) (lf 747687705881919524) (lf 2089087) (lf 2089087))) (node (node (lf 3020201989) (lf 1080976071694614604) (lf 3020201989) (lf 3020201989)) (node (lf 16980091037) (lf 7896134315027861192776) (lf 16980091037) (lf 16980091037)) (node (lf 14832803997) (lf 7748299118475156291592) (lf 14832803997) (lf 14832803997)) (node (lf 3440925) (lf 891803993469665318) (lf 3440925) (lf 3440925)))) (node (node (node (lf 40134926016521) (lf 3514795) (lf 1071965570348154950) (lf 40134926016521)) (node (lf 97318390243469) (lf 9298140877041540218896) (lf 97318390243469) (lf 97318390243469)) (node (lf 1486230763086635018) (lf 1107974028146950152) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 16980517037) (lf 7305649320498383061004) (lf 16980517037) (lf 16980517037))) (node (node (lf 5435957261) (lf 927831143637172248) (lf 5435957261) (lf 5435957261)) (node (lf 1089971177462849698) (lf 7600959370658021179432) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 14027432137) (lf 1157536166049300518) (lf 14027432137) (lf 14027432137)) (node (lf 140204310421687) (lf 9076545763175022510100) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12550643851) (lf 810743601377476654) (lf 12550643851) (lf 12550643851)) (node (lf 12416622745) (lf 9150566940944269787182) (lf 12416622745) (lf 12416622745)) (node (lf 14564384921) (lf 111061479882826) (lf 14564384921) (lf 14564384921)) (node (lf 9445881521099197104318) (lf 8781451909986754379812) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 96218610196615) (lf 1080981569252753494) (lf 96218610196615) (lf 96218610196615)) (node (lf 12819292335) (lf 9372081006510169096264) (lf 12819292335) (lf 12819292335)) (node (lf 14967070879) (lf 9224110701968642834440) (lf 14967070879) (lf 14967070879)) (node (lf 3522857) (lf 7453286339975785627690) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1138699) (lf 3228023) (lf 1126010965705162826) (lf 1138699)) (node (lf 4228243495) (lf 7527055294175667142684) (lf 4228243495) (lf 4228243495)) (node (lf 14027432139) (lf 1157555955514064908) (lf 14027432139) (lf 14027432139)) (node (lf 140203907735759) (lf 7453250294686092181516) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 15944596496403) (lf 927831143905607708) (lf 15944596496403) (lf 15944596496403)) (node (lf 101716973625493) (lf 9150566937645734903848) (lf 101716973625493) (lf 101716973625493)) (node (lf 119861130461395) (lf 1157533967294447658) (lf 119861130461395) (lf 119861130461395)) (node (lf 136905775325369) (lf 9224173758960495902740) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 85837127663781805736230924) (lf 927840490224205876) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685107379) (lf 8855364996966898057270) (lf 12685107379) (lf 12685107379)) (node (lf 121510733439179) (lf 141303216980072) (lf 121510733439179) (lf 121510733439179)) (node (lf 3260675) (lf 9224281854147646013476) (lf 3260675) (lf 3260675))) (node (node (lf 31338833174537) (lf 7600743184681767469072) (lf 31338833174537) (lf 31338833174537)) (node (lf 1548449) (lf 9150666037728258162766) (lf 1548449) (lf 1548449)) (node (lf 2105565) (lf 8781415865796572561416) (lf 2105565) (lf 2105565)) (node (lf 3506487) (lf 909820591002435626) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1161938600137375748) (lf 3490121) (lf 8781541989675883348018) (lf 1161938600137375748)) (node (lf 32438747504683) (lf 8043537100045640073232) (lf 32438747504683) (lf 32438747504683)) (node (lf 1468220762757849094) (lf 9372081016405773746266) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 16040911015) (lf 945830695518486536) (lf 16040911015) (lf 16040911015))) (node (node (lf 42334217805837) (lf 3506559) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703087) (lf 9371729702649489375262) (lf 7583703087) (lf 7583703087)) (node (lf 114912858300615) (lf 1107974028952256532) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507191877809) (lf 909804098328018956) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14429905049) (lf 1134996726899245086) (lf 14429905049) (lf 14429905049)) (node (lf 16577405111) (lf 7896026214343152943150) (lf 16577405111) (lf 16577405111)) (node (lf 119311441748167) (lf 945853789087875122) (lf 119311441748167) (lf 119311441748167)) (node (lf 9372081034555501134010) (lf 1125981278891212820) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1351843) (lf 963872585778118714) (lf 1351843) (lf 1351843)) (node (lf 4094009373) (lf 8043744288718243676218) (lf 4094009373) (lf 4094009373)) (node (lf 6241820749) (lf 7748263089678137262088) (lf 6241820749) (lf 6241820749)) (node (lf 3457297) (lf 765703203903062054) (lf 3457297) (lf 3457297)))) (node (node (node (lf 581639) (lf 3342675) (lf 1071954575634579506) (lf 581639)) (node (lf 1417261) (lf 7600959357463881646096) (lf 1417261) (lf 1417261)) (node (lf 14027399367) (lf 1157516372826439688) (lf 14027399367) (lf 14027399367)) (node (lf 2056427) (lf 6567707499954620760076) (lf 2056427) (lf 2056427))) (node (node (lf 3154370577) (lf 1116982327450206224) (lf 3154370577) (lf 3154370577)) (node (lf 1466419) (lf 9371729708147047514152) (lf 1466419) (lf 1466419)) (node (lf 7583965263) (lf 90167738400801) (lf 7583965263) (lf 7583965263)) (node (lf 68727329169461) (lf 7748371182666264117268) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 84628054252200188107194376) (lf 1144006675268616232) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8120639543) (lf 8043708253324154880046) (lf 8120639543) (lf 8120639543)) (node (lf 1777753) (lf 1071965573770756166) (lf 1777753) (lf 1777753)) (node (lf 115457138711704186634616894) (lf 7305676355290286866468) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 810742502202319010) (lf 954876381639639118) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 4228341791) (lf 9371873840927309676616) (lf 4228341791) (lf 4228341791)) (node (lf 6376087639) (lf 9076464691784659927048) (lf 6376087639) (lf 6376087639)) (node (lf 3359007) (lf 945847188192903206) (lf 3359007) (lf 3359007)))) (node (node (node (lf 79791760605864921497911300) (lf 3260783) (lf 1071965570750857286) (lf 79791760605864921497911300)) (node (lf 12684992677) (lf 6420178589958019465240) (lf 12684992677) (lf 12684992677)) (node (lf 113813212455051) (lf 738678858970333196) (lf 113813212455051) (lf 113813212455051)) (node (lf 138554573144236) (lf 8781388846397831544844) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 82209907429036952849055752) (lf 1080953530968047640) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 31339638579221) (lf 9298059825442386935848) (lf 31339638579221) (lf 31339638579221)) (node (lf 14027399313) (lf 141298385092646) (lf 14027399313) (lf 14027399313)) (node (lf 135805189939383) (lf 7453250299084138692628) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14698143883) (lf 927837191689322542) (lf 14698143883) (lf 14698143883)) (node (lf 16711622809) (lf 9372026949020989390894) (lf 16711622809) (lf 16711622809)) (node (lf 16711885001) (lf 1157562556744679498) (lf 16711885001) (lf 16711885001)) (node (lf 1056893) (lf 7453376408669798318116) (lf 1056893) (lf 1056893))) (node (node (lf 100617059360903) (lf 1080983768276009050) (lf 100617059360903) (lf 100617059360903)) (node (lf 17114325167) (lf 9372026965513663807564) (lf 17114325167) (lf 17114325167)) (node (lf 17114587343) (lf 7453232278088559411208) (lf 17114587343) (lf 17114587343)) (node (lf 3309867) (lf 801734199945347114) (lf 3309867) (lf 3309867)))) (node (node (node (lf 352267) (lf 3408249) (lf 1126010965705261130) (lf 352267)) (node (lf 131403519221931) (lf 9298077833243826683932) (lf 131403519221931) (lf 131403519221931)) (node (lf 14832738507) (lf 738678859507204116) (lf 14832738507) (lf 14832738507)) (node (lf 131407143362735) (lf 765688910251900940) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 46732801187861) (lf 1080953531236483100) (lf 46732801187861) (lf 46732801187861)) (node (lf 846777897163571348) (lf 9298239969427482083368) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1744981) (lf 93465468026913) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 8781541973183208931348) (lf 2056315) (lf 2056315))) (node (node (lf 14832345229) (lf 1080962877555081268) (lf 14832345229) (lf 14832345229)) (node (lf 105015911276715) (lf 9298140897932261146678) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245066955) (lf 135248588226664) (lf 122610245066955) (lf 122610245066955)) (node (lf 3350935) (lf 9076743930354720194596) (lf 3350935) (lf 3350935))) (node (node (lf 89464347826477860678582280) (lf 7600761199080276983824) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 2105529) (lf 9372081009808703979598) (lf 2105529) (lf 2105529)) (node (lf 1777825) (lf 7305712368694143107080) (lf 1777825) (lf 1777825)) (node (lf 3350935) (lf 945849388021465130) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 10872766598) (lf 3244363) (lf 7748542335944778924082) (lf 10872766598)) (node (lf 1342104577746755594) (lf 6715398548333900709904) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 118210990497927) (lf 9372081032898448162936) (lf 118210990497927) (lf 118210990497927)) (node (lf 1108016365720617126) (lf 74774576168968) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 95117487743115) (lf 734173610343907344) (lf 95117487743115) (lf 95117487743115)) (node (lf 7583703081) (lf 8855364983772758523934) (lf 7583703081) (lf 7583703081)) (node (lf 131405532717255) (lf 801730904430362660) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880275) (lf 945832895347048460) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429905031) (lf 810740302842593320) (lf 14429905031) (lf 14429905031)) (node (lf 12282388647) (lf 7600896323561772761134) (lf 12282388647) (lf 12282388647)) (node (lf 14564384967) (lf 1157555958064201778) (lf 14564384967) (lf 14564384967)) (node (lf 68727732084797) (lf 9224480003735157653524) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1351717) (lf 1135009371618508858) (lf 1351717) (lf 1351717)) (node (lf 12685107373) (lf 8855419042361449857082) (lf 12685107373) (lf 12685107373)) (node (lf 6241755165) (lf 9076428662987640897544) (lf 6241755165) (lf 6241755165)) (node (lf 3375385) (lf 801732000116785190) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355786375) (lf 3359067) (lf 7748542346939895201862) (lf 13355786375)) (node (lf 90671650296583557193433100) (lf 9371864802941729341456) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 119310502125705) (lf 1157533965012746248) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943819) (lf 666609717644263436) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301985311) (lf 756694357796782104) (lf 5301985311) (lf 5301985311)) (node (lf 1378131176279400466) (lf 9150404808059149271080) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 5436448785) (lf 1107975676205760545) (lf 5436448785) (lf 5436448785)) (node (lf 66528440148023) (lf 9076536755975767752724) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14563877001) (lf 837764099630121004) (lf 14563877001) (lf 14563877001)) (node (lf 3825541145) (lf 9371873826633658515502) (lf 3825541145) (lf 3825541145)) (node (lf 5973401625) (lf 1157560357452955718) (lf 5973401625) (lf 5973401625)) (node (lf 140204578889951) (lf 8781415881189735350308) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1368103) (lf 1117005968225271886) (lf 1368103) (lf 1368103)) (node (lf 8523341879) (lf 9371909869724328706120) (lf 8523341879) (lf 8523341879)) (node (lf 6376054863) (lf 6567779555349635563528) (lf 6376054863) (lf 6376054863)) (node (lf 3522847) (lf 91267250585638) (lf 3522847) (lf 3522847)))) (node (node (node (lf 110511187435657) (lf 3375473) (lf 1126008766682005574) (lf 110511187435657)) (node (lf 1433647) (lf 9371864807339775852568) (lf 1433647) (lf 1433647)) (node (lf 1053962173398221003) (lf 765700456734605324) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1957999) (lf 6272640659568023879692) (lf 1957999) (lf 1957999))) (node (node (lf 936836693155217544) (lf 734173611149213724) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 64324987412517) (lf 8855364989270316662824) (lf 64324987412517) (lf 64324987412517)) (node (lf 50033618214931) (lf 91270270582822) (lf 50033618214931) (lf 50033618214931)) (node (lf 9150697582724241866934) (lf 765693308298412052) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 119857371906186) (lf 1080959579020197934) (lf 119857371906186) (lf 119857371906186)) (node (lf 67624059232307) (lf 9371864822732938641460) (lf 67624059232307) (lf 67624059232307)) (node (lf 1794139) (lf 1157555960211685458) (lf 1794139) (lf 1794139)) (node (lf 2105597) (lf 891802893958037540) (lf 2105597) (lf 2105597))) (node (node (lf 8486322021408760414342) (lf 1144046257687216240) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 96718788214909369626001440) (lf 8855401038958056620110) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 106390194915959185433296928) (lf 747672312719130632) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3359023) (lf 891806191687614506) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11476770955) (lf 3506553) (lf 1126015363751673938) (lf 11476770955)) (node (lf 131404458746027) (lf 9372080982320913285148) (lf 131404458746027) (lf 131404458746027)) (node (lf 14027432077) (lf 765700457271476244) (lf 14027432077) (lf 14027432077)) (node (lf 8855513644349823500462) (lf 7748434228663000907788) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117108525703317) (lf 774708756708950046) (lf 117108525703317) (lf 117108525703317)) (node (lf 1499191) (lf 9372080988917983051816) (lf 1499191) (lf 1499191)) (node (lf 119311307530389) (lf 1071950180607967274) (lf 119311307530389) (lf 119311307530389)) (node (lf 69827243499579) (lf 7748542319452104507412) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1564831) (lf 900819991971561526) (lf 1564831) (lf 1564831)) (node (lf 12550824107) (lf 9372080996614564446262) (lf 12550824107) (lf 12550824107)) (node (lf 14967070923) (lf 1157560360137310318) (lf 14967070923) (lf 14967070923)) (node (lf 3514795) (lf 1107975676206317604) (lf 3514795) (lf 3514795))) (node (node (lf 92919941079177) (lf 6420178585559972954128) (lf 92919941079177) (lf 92919941079177)) (node (lf 9445588753034933305504) (lf 9298140915524447191126) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1925351) (lf 8781451894593591590920) (lf 1925351) (lf 1925351)) (node (lf 3473729) (lf 93466273841194) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1409392645) (lf 3375437) (lf 9076707909254282559538) (lf 1409392645)) (node (lf 102815948431499) (lf 7822203192758487072784) (lf 102815948431499) (lf 102815948431499)) (node (lf 1035941177416278150) (lf 141303753916449) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8121032777) (lf 9076870015751124008968) (lf 8121032777) (lf 8121032777))) (node (node (lf 112710479126669) (lf 810737552788455440) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702673) (lf 9372026940224896368670) (lf 11879702673) (lf 11879702673)) (node (lf 999913480378728646) (lf 945846092506480676) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 16309182643) (lf 9076870017950147264524) (lf 16309182643) (lf 16309182643))) (node (node (lf 117659959230598) (lf 918826693899681832) (lf 117659959230598) (lf 117659959230598)) (node (lf 135802505322663) (lf 9371783754641110941742) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116164807) (lf 1107983375673507890) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020102025498824769596) (lf 7453232293481722200100) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 29139809902597) (lf 963880282359513160) (lf 29139809902597) (lf 29139809902597)) (node (lf 12685058205) (lf 9372026955618059157562) (lf 12685058205) (lf 12685058205)) (node (lf 16980353243) (lf 6272559592575707807752) (lf 16980353243) (lf 16980353243)) (node (lf 3490073) (lf 9224173768856100552742) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1122313) (lf 3375457) (lf 9224281872839343685702) (lf 1122313)) (node (lf 95119232770189) (lf 9298086833846011674640) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 1071945231127920648) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 9224038646573628030988) (lf 15772246187) (lf 15772246187))) (node (node (lf 9961593105864873558022) (lf 819744752580083736) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 133602945179827) (lf 8855274917277769089064) (lf 133602945179827) (lf 133602945179827)) (node (lf 14027448525) (lf 1157522971909570598) (lf 14027448525) (lf 14027448525)) (node (lf 1684415537855774774) (lf 7305658332095684329492) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 7969822190145161560200) (lf 954857689941966892) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12416639145) (lf 9150548926545760272430) (lf 12416639145) (lf 12416639145)) (node (lf 8120901657) (lf 111061479784522) (lf 8120901657) (lf 8120901657)) (node (lf 140204578693311) (lf 7305712384087305895972) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1324083581899038726) (lf 1080980469741125716) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 12819325111) (lf 9298239987019668127816) (lf 12819325111) (lf 12819325111)) (node (lf 8523603999) (lf 738665112659066888) (lf 8523603999) (lf 8523603999)) (node (lf 3227943) (lf 9076870032243798425638) (lf 3227943) (lf 3227943)))) (node (node (node (lf 900803498022609030) (lf 3482023) (lf 9076743951245441122378) (lf 900803498022609030)) (node (lf 3154468903) (lf 6420178592157042720796) (lf 3154468903) (lf 3154468903)) (node (lf 1679437) (lf 945844441829752844) (lf 1679437) (lf 1679437)) (node (lf 69826438094895) (lf 747674510937079820) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 3422724115) (lf 810737553593761820) (lf 3422724115) (lf 3422724115)) (node (lf 101716973740197) (lf 8855401018067335692328) (lf 101716973740197) (lf 101716973740197)) (node (lf 1522266157846519826) (lf 1125991177113255974) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 66528440295481) (lf 7453286327881157722132) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1286173) (lf 819754099167117364) (lf 1286173) (lf 1286173)) (node (lf 67623924949035) (lf 9372080995515052818484) (lf 67623924949035) (lf 67623924949035)) (node (lf 67626341195851) (lf 1108000965712068690) (lf 67626341195851) (lf 67626341195851)) (node (lf 3195139) (lf 909817291662245924) (lf 3195139) (lf 3195139))) (node (node (lf 31338833174565) (lf 5756068777307456864272) (lf 31338833174565) (lf 31338833174565)) (node (lf 1564833) (lf 8855419053356566134862) (lf 1564833) (lf 1564833)) (node (lf 2105567) (lf 7305676339897124077576) (lf 2105567) (lf 2105567)) (node (lf 3309875) (lf 9224263843047671382058) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13624500363) (lf 3391869) (lf 9224480037820018114642) (lf 13624500363)) (node (lf 1071953480082866342) (lf 6715398556030482104350) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 14832738445) (lf 909815645347594260) (lf 14832738445) (lf 14832738445)) (node (lf 1974385) (lf 7453376395475658784780) (lf 1974385) (lf 1974385))) (node (node (lf 116558702772373) (lf 837759151492251678) (lf 116558702772373) (lf 116558702772373)) (node (lf 34638307680295) (lf 9372080991117006307372) (lf 34638307680295) (lf 34638307680295)) (node (lf 14832803989) (lf 141298653626410) (lf 14832803989) (lf 14832803989)) (node (lf 139105067229371) (lf 9076707892761608142868) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 270367) (lf 981884785264377910) (lf 270367) (lf 270367)) (node (lf 9224227824150620029098) (lf 9150485882748046737466) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16846119123) (lf 1157562559697469558) (lf 16846119123) (lf 16846119123)) (node (lf 3178765) (lf 9224443983734231646244) (lf 3178765) (lf 3178765))) (node (node (lf 101716168319113) (lf 7895918111459421437968) (lf 101716168319113) (lf 101716168319113)) (node (lf 1736904) (lf 9298276023513268551766) (lf 1736904) (lf 1736904)) (node (lf 1925283) (lf 891787499989942280) (lf 1925283) (lf 1925283)) (node (lf 3162439) (lf 9076870034442821681194) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 90119) (lf 3342663) (lf 7453376416366379712562) (lf 90119)) (node (lf 828759099802173576) (lf 9371657637358869921808) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 12027664488512367419398) (lf 9372026973210245202010) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 958501) (lf 909801898499457032) (lf 958501) (lf 958501))) (node (node (lf 42333143965709) (lf 3383707) (lf 137447141703784) (lf 42333143965709)) (node (lf 3288719405) (lf 8855220868584682405918) (lf 3288719405) (lf 3288719405)) (node (lf 6375989323) (lf 1157555956050935828) (lf 6375989323) (lf 6375989323)) (node (lf 13577380161131920359472) (lf 7748542315054057996300) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 14429708441) (lf 981874339568369694) (lf 14429708441) (lf 14429708441)) (node (lf 12416639155) (lf 9371756733043346669614) (lf 12416639155) (lf 12416639155)) (node (lf 65426781003847) (lf 891810593559330866) (lf 65426781003847) (lf 65426781003847)) (node (lf 138005018534075) (lf 1071938082557460500) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 1319069) (lf 918836589504331834) (lf 1319069) (lf 1319069)) (node (lf 4094074925) (lf 9150512904345811009594) (lf 4094074925) (lf 4094074925)) (node (lf 6241869901) (lf 6567671468958578475016) (lf 6241869901) (lf 6241869901)) (node (lf 3293455) (lf 7305676356389798494246) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2617319431) (lf 3227987) (lf 97864320352306) (lf 2617319431)) (node (lf 8633859947400709554314) (lf 9297942718657935556624) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259986953) (lf 738665108095639560) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129453998121) (lf 6051198665889813790732) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 918828891648401546) (lf 927831143100301328) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11879653521) (lf 8855220874082240544808) (lf 11879653521) (lf 11879653521)) (node (lf 1712209) (lf 90168611373092) (lf 1712209) (lf 1712209)) (node (lf 8121131061) (lf 6567779561946705330196) (lf 8121131061) (lf 8121131061))) (node (node (lf 10330573015638421438472) (lf 1080956280485314600) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 3825655861) (lf 7600977388355065577518) (lf 3825655861) (lf 3825655861)) (node (lf 16577716439) (lf 1157540566243360838) (lf 16577716439) (lf 16577716439)) (node (lf 69827243729007) (lf 9076545771971115532324) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 3557072901) (lf 1117004868713644108) (lf 3557072901) (lf 3557072901)) (node (lf 1564735) (lf 8855365006862502707272) (lf 1564735) (lf 1564735)) (node (lf 16980353229) (lf 666607518621007880) (lf 16980353229) (lf 16980353229)) (node (lf 3473693) (lf 909818391173873702) (lf 3473693) (lf 3473693)))) (node (node (node (lf 40134926082057) (lf 3539297) (lf 108859436630086) (lf 40134926082057)) (node (lf 11879686309) (lf 9371927853336512643088) (lf 11879686309) (lf 11879686309)) (node (lf 1486237360156401674) (lf 1157560353292206088) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 16174915757) (lf 7453223273088327909388) (lf 16174915757) (lf 16174915757))) (node (node (lf 3288473609) (lf 954852741401444376) (lf 3288473609) (lf 3288473609)) (node (lf 1089973376486105250) (lf 7896107275837910876200) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 16174948557) (lf 945847192018108454) (lf 16174948557) (lf 16174948557)) (node (lf 135805995245751) (lf 9224119715764967358484) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14698127499) (lf 819750800632234030) (lf 14698127499) (lf 14698127499)) (node (lf 16711622837) (lf 9298140893534214635566) (lf 16711622837) (lf 16711622837)) (node (lf 14564368585) (lf 141300801110090) (lf 14564368585) (lf 14564368585)) (node (lf 9445881518900173848766) (lf 801730901410463780) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 100616656707719) (lf 1117010366271782998) (lf 100616656707719) (lf 100616656707719)) (node (lf 12819292319) (lf 9371873843126332932172) (lf 12819292319) (lf 12819292319)) (node (lf 14967038159) (lf 6272640657369000624136) (lf 14967038159) (lf 14967038159)) (node (lf 3195179) (lf 7748434245155675324458) (lf 3195179) (lf 3195179)))) (node (node (node (lf 106507) (lf 3252619) (lf 1071967769774112842) (lf 106507)) (node (lf 7449468967) (lf 7600842270470639566876) (lf 7449468967) (lf 7449468967)) (node (lf 14832738507) (lf 88520082227212) (lf 14832738507) (lf 14832738507)) (node (lf 132507191861423) (lf 7748398199865981878284) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 29139004497941) (lf 954852741669879836) (lf 29139004497941) (lf 29139004497941)) (node (lf 103915996881045) (lf 9298140890235679752232) (lf 103915996881045) (lf 103915996881045)) (node (lf 133055269994707) (lf 909820594022334506) (lf 133055269994707) (lf 133055269994707)) (node (lf 140754200477912) (lf 7453376399873705295892) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 10537312397) (lf 954862087988478004) (lf 10537312397) (lf 10537312397)) (node (lf 138001394393267) (lf 9150512902146787754038) (lf 138001394393267) (lf 138001394393267)) (node (lf 138003542139091) (lf 10805477480) (lf 138003542139091) (lf 138003542139091)) (node (lf 3293443) (lf 945846088681275428) (lf 3293443) (lf 3293443))) (node (node (lf 57727112241161) (lf 5829873768000938803216) (lf 57727112241161) (lf 57727112241161)) (node (lf 2105533) (lf 9298239990318203011150) (lf 2105533) (lf 2105533)) (node (lf 1810593) (lf 765686711228645384) (lf 1810593) (lf 1810593)) (node (lf 3359035) (lf 9076707904856236048426) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138823) (lf 3539273) (lf 891810590539431986) (lf 1138823)) (node (lf 10994520702001000833034) (lf 6420241635954756255760) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 118211393167559) (lf 9298276037806919712880) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577781959) (lf 945830696323792904) (lf 16577781959) (lf 16577781959))) (node (node (lf 80999653353768227677749252) (lf 3539327) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288702993) (lf 7600959365160463040542) (lf 3288702993) (lf 3288702993)) (node (lf 131405666967755) (lf 1157560354097512468) (lf 131405666967755) (lf 131405666967755)) (node (lf 16174948529) (lf 9076707888363561631756) (lf 16174948529) (lf 16174948529))) (node (node (lf 12282224775) (lf 1144003926154002462) (lf 12282224775) (lf 12282224775)) (node (lf 105015642841255) (lf 8855256906177794457646) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804250415315) (lf 1157540564901183538) (lf 135804250415315) (lf 135804250415315)) (node (lf 9372081034554964132026) (lf 1071938082960162836) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1368227) (lf 981886984287633466) (lf 1368227) (lf 1368227)) (node (lf 8389107757) (lf 9150548933142830039098) (lf 8389107757) (lf 8389107757)) (node (lf 8389369941) (lf 630578721601978376) (lf 8389369941) (lf 8389369941)) (node (lf 3490065) (lf 9076563787469136674854) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4765048839) (lf 3391829) (lf 9076870038840868192306) (lf 4765048839)) (node (lf 26941055131661) (lf 7896107262643771342864) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564270279) (lf 765700456466169864) (lf 14564270279) (lf 14564270279)) (node (lf 1925323) (lf 7305577262904345001996) (lf 1925323) (lf 1925323))) (node (node (lf 5301854225) (lf 1144003925214478352) (lf 5301854225) (lf 5301854225)) (node (lf 32439284441139) (lf 7379508369780556333096) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465169) (lf 90170758955044) (lf 5436465169) (lf 5436465169)) (node (lf 2023543) (lf 738671709728833556) (lf 2023543) (lf 2023543))) (node (node (lf 10268876937) (lf 783720904101576748) (lf 10268876937) (lf 10268876937)) (node (lf 3825639465) (lf 8855364992568851546158) (lf 3825639465) (lf 3825639465)) (node (lf 5973401685) (lf 1157555959406379078) (lf 5973401685) (lf 5973401685)) (node (lf 115457138711704186097745982) (lf 7453250307880231714852) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 94569275629730) (lf 963883580894396494) (lf 94569275629730) (lf 94569275629730)) (node (lf 8523341883) (lf 8855401035659521736776) (lf 8523341883) (lf 8523341883)) (node (lf 6376087631) (lf 9224038644374604775432) (lf 6376087631) (lf 6376087631)) (node (lf 3408159) (lf 8781596026274342125606) (lf 3408159) (lf 3408159)))) (node (node (node (lf 110510650499207) (lf 3285391) (lf 9076870049835984470086) (lf 110510650499207)) (node (lf 11611185293) (lf 7600770210677578252312) (lf 11611185293) (lf 11611185293)) (node (lf 129207314784459) (lf 1157515273583230988) (lf 129207314784459) (lf 129207314784459)) (node (lf 131957100478636) (lf 738667312487628812) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 97316510998665) (lf 1116982327987077144) (lf 97316510998665) (lf 97316510998665)) (node (lf 33538661834789) (lf 9371846801737359360040) (lf 33538661834789) (lf 33538661834789)) (node (lf 16174948497) (lf 1071947978161569825) (lf 16174948497) (lf 16174948497)) (node (lf 9372063017957968363734) (lf 7748398204264028389396) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 14698373279) (lf 954858789453594670) (lf 14698373279) (lf 14698373279)) (node (lf 9150418326558640242840) (lf 9298276001523035996206) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564270233) (lf 115459526295634) (lf 14564270233) (lf 14564270233)) (node (lf 1056889) (lf 7748524313849688014884) (lf 1056889) (lf 1056889))) (node (node (lf 127005875364007) (lf 1117012565295038554) (lf 127005875364007) (lf 127005875364007)) (node (lf 17114325151) (lf 9372062994310682837068) (lf 17114325151) (lf 17114325151)) (node (lf 14966972575) (lf 7748380183268449107976) (lf 14966972575) (lf 14966972575)) (node (lf 3326251) (lf 9076599818465178959914) (lf 3326251) (lf 3326251)))) (node (node (node (lf 614411) (lf 3424633) (lf 1071972167417921618) (lf 614411)) (node (lf 131403519221927) (lf 9371864809538799108124) (lf 131403519221927) (lf 131403519221927)) (node (lf 13758980237) (lf 1157515274120101908) (lf 13758980237) (lf 13758980237)) (node (lf 140203773255855) (lf 9076563773175485513740) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 83418980840614172431630340) (lf 1116982328255512604) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 828761849185206420) (lf 9372026945722454507560) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 64327135158293) (lf 93469293740074) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827377979483) (lf 891794097865015316) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 8117414157133615890572) (lf 1116991674574110772) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12819325107) (lf 9150666024534118629430) (lf 12819325107) (lf 12819325107)) (node (lf 138003676356819) (lf 141303753916520) (lf 138003676356819) (lf 138003676356819)) (node (lf 3416479) (lf 9224317882944665042980) (lf 3416479) (lf 3416479))) (node (node (lf 89464347826477860678565896) (lf 7895909104260166680592) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1450145) (lf 9372026969911710318676) (lf 1450145) (lf 1450145)) (node (lf 2105553) (lf 7453286321284087955464) (lf 2105553) (lf 2105553)) (node (lf 3375425) (lf 9076743933653255077930) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 872488965) (lf 3260747) (lf 909824988243640370) (lf 872488965)) (node (lf 1342104577880973322) (lf 7379481334988652527632) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 127007083520135) (lf 93469293944874) (lf 127007083520135) (lf 127007083520135)) (node (lf 8121098345) (lf 1107960283043528712) (lf 8121098345) (lf 8121098345))) (node (node (lf 112709673787531) (lf 756694357259911184) (lf 112709673787531) (lf 112709673787531)) (node (lf 7583703057) (lf 9150512888952648220702) (lf 7583703057) (lf 7583703057)) (node (lf 131406606491851) (lf 1157533966891794468) (lf 131406606491851) (lf 131406606491851)) (node (lf 16577880243) (lf 76973599424524) (lf 16577880243) (lf 16577880243))) (node (node (lf 100066162573446) (lf 819747502097350696) (lf 100066162573446) (lf 100066162573446)) (node (lf 135801968418983) (lf 8043618181331607306286) (lf 135801968418983) (lf 135801968418983)) (node (lf 16577667287) (lf 97867340349490) (lf 16577667287) (lf 16577667287)) (node (lf 68727731888189) (lf 6272640672762163413028) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 29140078370853) (lf 1144016570873266234) (lf 29140078370853) (lf 29140078370853)) (node (lf 12685107357) (lf 9150566947541339553850) (lf 12685107357) (lf 12685107357)) (node (lf 8389369885) (lf 9224002615577585745928) (lf 8389369885) (lf 8389369885)) (node (lf 3408153) (lf 8781451911086266007590) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1368199) (lf 3391835) (lf 909835983359918150) (lf 1368199)) (node (lf 11068316686594672459788) (lf 7896134284241535614992) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027399305) (lf 909815644542287880) (lf 14027399305) (lf 14027399305)) (node (lf 16040943787) (lf 8781316788803793485836) (lf 16040943787) (lf 16040943787))) (node (node (lf 9961448981879765155846) (lf 774708756306296856) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 1378133375302656018) (lf 7379535391378320605224) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 7583965257) (lf 1157562554194542628) (lf 7583965257) (lf 7583965257)) (node (lf 69826975031351) (lf 9224110708565712601108) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14564139161) (lf 900814494413422636) (lf 14564139161) (lf 14564139161)) (node (lf 8120639529) (lf 9150539919346505515054) (lf 8120639529) (lf 8120639529)) (node (lf 8120901717) (lf 1157562556476244038) (lf 8120901717) (lf 8120901717)) (node (lf 140204578889919) (lf 765702104391434276) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 30239724216359) (lf 1135020366734786638) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228243487) (lf 8855419050058031251528) (lf 4228243487) (lf 4228243487)) (node (lf 8523604055) (lf 7305649318299359805448) (lf 8523604055) (lf 8523604055)) (node (lf 3195173) (lf 1107976775717945382) (lf 3195173) (lf 3195173)))) (node (node (node (lf 110512261177481) (lf 3408241) (lf 945866979402203210) (lf 110512261177481)) (node (lf 26941189349415) (lf 9372026936926361485336) (lf 26941189349415) (lf 26941189349415)) (node (lf 1053955576194228362) (lf 801729253753634828) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 69826572574799) (lf 6567788564747913576460) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 936845490254913676) (lf 756694358065217564) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 64324987412501) (lf 9150512894450206359592) (lf 64324987412501) (lf 64324987412501)) (node (lf 1522266157846528083) (lf 141298385190950) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9372063017957162926262) (lf 9076563777573532024852) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 119859250970780) (lf 1116988376039227438) (lf 119859250970780) (lf 119859250970780)) (node (lf 67624059232299) (lf 9298086853637220974644) (lf 67624059232299) (lf 67624059232299)) (node (lf 51133398278219) (lf 115459526393938) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105593) (lf 9076689887159191650340) (lf 2105593) (lf 2105593))) (node (node (lf 8486322024707295297670) (lf 1135043456478969976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1564861) (lf 9150548944137946316878) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 9076545756577952743432) (lf 1827037) (lf 1827037)) (node (lf 3195187) (lf 8781541985277836836906) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13624254603) (lf 3187075) (lf 1071972167820623954) (lf 13624254603)) (node (lf 131404458746023) (lf 6420223629252828135454) (lf 131404458746023) (lf 131404458746023)) (node (lf 1810637) (lf 1157518572655034388) (lf 1810637) (lf 1810637)) (node (lf 9372026984762365821102) (lf 801717706465624076) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 117110136316053) (lf 783715955963707422) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339772796967) (lf 7527055302971760164908) (lf 31339772796967) (lf 31339772796967)) (node (lf 14832804051) (lf 1157555957527330858) (lf 14832804051) (lf 14832804051)) (node (lf 140204713140443) (lf 909808495569223700) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1826975) (lf 918834390481076278) (lf 1826975) (lf 1826975)) (node (lf 138001260109995) (lf 7896107285733515526202) (lf 138001260109995) (lf 138001260109995)) (node (lf 16846151899) (lf 1157562559160598638) (lf 16846151899) (lf 16846151899)) (node (lf 3547567) (lf 1125990074984235044) (lf 3547567) (lf 3547567))) (node (node (lf 97318121824393) (lf 7379409277394614468624) (lf 97318121824393) (lf 97318121824393)) (node (lf 14295867593) (lf 9371927891819419615318) (lf 14295867593) (lf 14295867593)) (node (lf 1990887) (lf 801715508247674888) (lf 1990887) (lf 1990887)) (node (lf 3506497) (lf 1107978974741200938) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 2483134469) (lf 3391821) (lf 945853785262669874) (lf 2483134469)) (node (lf 129205167038635) (lf 7895990169053459496976) (lf 129205167038635) (lf 129205167038635)) (node (lf 1035945575462789254) (lf 725156514947497992) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 8121032745) (lf 9224443968341068857352) (lf 8121032745) (lf 8121032745))) (node (node (lf 112711552868493) (lf 819744752043212816) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686383) (lf 9372080983420424912926) (lf 16174686383) (lf 16174686383)) (node (lf 1071971074416656582) (lf 945846090358997028) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1126035163082014898) (lf 1107962482066882572) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 117659959279750) (lf 927833893154439208) (lf 117659959279750) (lf 117659959279750)) (node (lf 16577454263) (lf 7600959373956556062766) (lf 16577454263) (lf 16577454263)) (node (lf 14430134471) (lf 1157560356110778418) (lf 14430134471) (lf 14430134471)) (node (lf 16980599005) (lf 7748380198661611896868) (lf 16980599005) (lf 16980599005))) (node (node (lf 3557105701) (lf 1080973872671359048) (lf 3557105701) (lf 3557105701)) (node (lf 16980091061) (lf 9298276008120105762874) (lf 16980091061) (lf 16980091061)) (node (lf 14832853149) (lf 6567707497755597504520) (lf 14832853149) (lf 14832853149)) (node (lf 3522841) (lf 7748524314949199642662) (lf 3522841) (lf 3522841)))) (node (node (node (lf 40133315338245) (lf 3408225) (lf 945864780378947654) (lf 40133315338245)) (node (lf 11611234469) (lf 9371873810140984098832) (lf 11611234469) (lf 11611234469)) (node (lf 50033081294923) (lf 1157555955245629448) (lf 50033081294923) (lf 50033081294923)) (node (lf 16980467885) (lf 6125057699778824273932) (lf 16980467885) (lf 16980467885))) (node (node (lf 1187857) (lf 837759151089598488) (lf 1187857) (lf 1187857)) (node (lf 133603213615283) (lf 9150422822457658785832) (lf 133603213615283) (lf 133603213615283)) (node (lf 14027448521) (lf 891803996489564198) (lf 14027448521) (lf 14027448521)) (node (lf 140204444672215) (lf 747678908983590932) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10671595659) (lf 963864889196724268) (lf 10671595659) (lf 10671595659)) (node (lf 12416639129) (lf 9298122879135705120814) (lf 12416639129) (lf 12416639129)) (node (lf 14564384981) (lf 141300801011786) (lf 14564384981) (lf 14564384981)) (node (lf 140204310388959) (lf 7453286336677250744356) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1324087979945549830) (lf 1117009266760155220) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 12819325103) (lf 9372026963314640552008) (lf 12819325103) (lf 12819325103)) (node (lf 14967070935) (lf 8781388844198808289288) (lf 14967070935) (lf 14967070935)) (node (lf 3260711) (lf 1107976775718043686) (lf 3260711) (lf 3260711)))) (node (node (node (lf 900812294115631238) (lf 3506545) (lf 1071967769371410506) (lf 900812294115631238)) (node (lf 61026049810471) (lf 7600770212876601507868) (lf 61026049810471) (lf 61026049810471)) (node (lf 12249052440094493458444) (lf 1157540562351046668) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1648386740367253550) (lf 747674511742386188) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 5570207763) (lf 819744752848519196) (lf 5570207763) (lf 5570207763)) (node (lf 101716973740181) (lf 9150548923247225389096) (lf 101716973740181) (lf 101716973740181)) (node (lf 120410953392339) (lf 1157562554328760358) (lf 120410953392339) (lf 120410953392339)) (node (lf 113643749955258445950812216) (lf 7748434233061047418900) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10478164982626875768844) (lf 837768497676632116) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 11585104751533025091634) (lf 8855337975369133785142) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 67626072694859) (lf 1157560358258262098) (lf 67626072694859) (lf 67626072694859)) (node (lf 3219847) (lf 8781559996377811468324) (lf 3219847) (lf 3219847))) (node (node (lf 22542605918217) (lf 5829855753602429288464) (lf 22542605918217) (lf 22542605918217)) (node (lf 2105535) (lf 9150566958536455831630) (lf 2105535) (lf 2105535)) (node (lf 1826977) (lf 7453250292487068925960) (lf 1826977) (lf 1826977)) (node (lf 3326259) (lf 7748542331546732412970) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1155085) (lf 3416479) (lf 130849669234792) (lf 1155085)) (node (lf 1071961176731410602) (lf 7379481342685233922078) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 1695823) (lf 945844442366623764) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323209296) (lf 891789699013197836) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 116560313385109) (lf 900809546275553310) (lf 116560313385109) (lf 116560313385109)) (node (lf 65424633258023) (lf 7600869301964008489006) (lf 65424633258023) (lf 65424633258023)) (node (lf 990910679573217428) (lf 1107978977626996778) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 139105067032763) (lf 9224281845351552991252) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 270365) (lf 1080963977066709046) (lf 270365) (lf 270365)) (node (lf 4094124085) (lf 9298059835337991585850) (lf 4094124085) (lf 4094124085)) (node (lf 16846119115) (lf 5460866824533992112136) (lf 16846119115) (lf 16846119115)) (node (lf 3244301) (lf 1107975676206415908) (lf 3244301) (lf 3244301))) (node (node (lf 6789194545579406164104) (lf 8043492064049366286352) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1736908) (lf 9372062999808240975958) (lf 1736908) (lf 1736908)) (node (lf 1990819) (lf 891787500795248648) (lf 1990819) (lf 1990819)) (node (lf 3211591) (lf 9224443987032766529578) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p37832 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47f61f883e7237a094a8fdc87310ba202a8fcc7770f8947de8f28014a3eb00e400a51f380f600528f8c29709761a1a8f7c38b0e3947b61c885970dc61c745bac86d16e721fc43e4b718ea61d5c5b9875516e22dd48f5c6a11ad12dc63a9875716e61d645b851e99ae234fc2af8d50991f323c36d8c82a3cf036405246799af633f41ae8d188cef19e42fa8676a3cb17ac1f983ed006204f28f1c597072205843d4877511021c728f0c0790029477e34c9116a3bb064c34d83790591476e0378444a3b334dc2418d76a3af0d748eac0e121bd1d8e3b191d38eb21d54315864aa3a30df40ad51cf89ba20a60068829109e1d928e6c1510029472e3048670a3931d643aa87530c6619c42fb870ca38b0de40a951c18c16108243bc22d23651de643b8778a22f1d543a9857d0e15321e3e1911708151f261f883df007609e23b1d1bd0eb21d5467b8d4300e2192c32985f50bf618b41168d7704261f243b188272382471464380df1aaa472401c84851a5d47262428d2f238f147c21051c58eae1d4c1ff84ed09f235542af84d70a021b3c6ba85071a5e470e01c8420a3831d643aa864b0c5a35dc67b80710ca608b410987c90ec6209c3b091c107fe13b427c91bf1aa947066b987550eb2194c32585fd0bea321c3038cab049e319400e800d00460fc41ef827f005600946698c3f03ea074a8dfc55f09b546f63ac87550c62192a8ddc7530b9a17ca8dcc58b0b5a46d28dbc74f0a6616b42ea51b5a306059236bc5dd0ea61b5a0a2c145002946be2a091aea36701cc05351b1897a0fea8d1c1870b3e468a8d7c4bf081e10ea8d6c29b0386081a8d5c885110e21ea8d4c187072e0ef41fa51a781ea0ff2847c3e907b2423a526c0b1015e29328d2c7ff0815468e2e085f2a343151c27f519d897e46728cfc54707fd46762e0919b231e46342a385f2a33716642cd83fea333112c24e4a4f949e02b452941bb84ba06ea8cbc7f107a9463e25f918f0be546562a783fca327153c547c54b07f929fe54780b1015e29fa547ca8f015a2c7a8bfd17f07a946460c78014a31f10bc24e518d88960ffa209c41300291b5e24e84a30c6a19ca369c6d30bee1b5a8c5c0730145462634986cea30f0d7415c51858eee211a437c77110dd460e2ea87a310fe20fa8c0c46b0939210e3ba88430ba9208e25f841308751f4e2ec849c846f164c11b84610fa62114411517f8fde45f64438884a2f7081c01d843aa2f30dc4187869b059145de316864e989f0a841cd81ab189b313c62683f4a2eb0a841cd81ab04a545ce0d58208a2e3059416d87a510e21f828b7c6930c0145b631d8600a2d706ac8b4c39b05d5459e3098600a2cb0e6c15083f4a2c718b430051618c1a09dc39d867a98e731c463983f4a2bf1cec339515d997232ec1fa515b831a0b940f981b0a2b3213c3e5515788ba111a8aac2e301f531de63a8c7707e9454e22290bf04291e0e3c188791025440e88187baa2a32054413514f817a451c400514d8c16180289cc3912271452e31b9142a29302f43de914790ce1e128a2c63d08b5450e30486008ebf1ffc3af8813088945060c9863b22811f9e44387e6a2830ddc115513f8c66180289ec7850ec61ef40de513b8e961cc289cc74d0b2e0f540b287f1226f21fc3d151358ea21a14899c3d510b621743fa513189f213a2897c6970c0120c64438830a25b42fc862512ba1921f1a55fc7590eaa1d4c5f6865917cd2af62f783f307e2027c06b4ab78eb21d5c55f8ab70c462af286cc69521b1443e8878408900b20ec40251298892449e85f8216a24b01b412e821697f310ec1fe47cf8eb21d5c5fc476d8eda1f3a891c6031ab144863e68769801a1d9e3b48766a23f42cc204511d8eda1f0a88dc7c32233103488bc76d100d44563ff840ca22721e43c150d5a1aa0702888c1bd221f201441d87c0a21b108c1fd510b8ffe1d7c409844896df1d643ab86270c522dba884c4dd220f44142064bf98c4e18a45fc51058ffe440e43c8824902b219c40a510185fe0ae287fc69b0c0143863ac875521c143a63ac875521d12d9632e865916c934ce2fb8d3309ba140487f82b90fae1d7c3dd90da96e3185c5b850ff8eae1d4c17a82ff0da635e2699c5f90bee1d5c3a9882510561d7c3b487ff0fba0ae417a82ff1af2183c3698d331ad21404017840b084e43dc62150fd8c06359287dc2ff0a0e437a87cc43b21ef00c400a50f58062081a879c6a50d4643c615b90efa1ba136a876c83b105543ae4278828a1d308fc32650e780721072872c02f037d438e12f8212a1c311a432550df89ba0ae486ec82b10761f7286dc02b04ce070286cc7570ea6435e29086cea1ab1eec3af87d7057108760c88015043a06ca869d0990fad434616a82b68efb21dc3be50cf909e1f6a866c00d102a432e4338760a19342640de50c78d6e2d42862c071088d430e35a8beaa18342f422450bf8f9a42f641d8818a17732cc0f08d68a173120c85bc449216b1034859d0a7102514763ab87530a3a1b3a858c22d042542be2f785dd215b00e428f84a1084142ae84d8216a1531f3410b50a790f21ffa852c8670f91428e5f1865917b942862fd909f8a3e13aa84ec1c121371f1c84cc8790f75425e241840ca12b1d643a982730ce5424e01781c0a12303841908cc8a11f063c0c88278a11b12dc14a86270d09) (ReplayFast.packedGroup 6 0x1d54609859702fe032c3a48293066e0cb45778b710f1204140978a9d0b72175406480c518410a4e43687530eb2031c5ad87571822042c5fd8533107e1d54609859702fe032c3a48293245604bc36f86b516e2041454e85b90baa1e940648c2085271fc40bf87550ea61d6460983910e920a4c1ea883f0f1247941f983ed0bd604f405f87530eb2275402f80150ea61d5c3ac8c110a661d54609859702fe1d242f785dd0fc22a742dc85d5096a12bc3ba8be9089a10c424e47e18eb21d4c0828b710752052c5ce478987e60fb42f5813d23ca1d4c3ab8759182214cc41f87551826165c0bf89d50e9201645df84b90baa46dc2dc8c07153a0b6e0a680148527032c3ac875313aa0a4c147828b15de2bec5a69175043647dc097917282171d4c3ac87f10eaa304c1c8817f0eae30443a48107021a042c54e8b71065a0ecc1ea87530eb2031c5ad80cb0bde0fcc1f8877101961d643a989d505260a3c1458aef15f62d348ba821b0029031e3f887970eaa1d4c3ac8c13072205fc065875718221d242f783f307e20ccc51a8a5705b614cc5fd8107021a2a745b883b307aa035c52480c30ea61d643ab8c1105b614e45df853317f61e5c51a8a5706661fc43aa8c13072205fc0658749020e043454e8b7107660f5414980c715de016461042db8ea61d643ab8c110f2e28d452b83330eaa304c35282cb10da1e240bf89d50e9217ac1f983ed0dc60b6c07180ed027a47945f7803d002a1f845378a49236a323c06651b58eb21d4c25a84b90eea0fdc5df4c8f81961d643a983f107ce0f7c147828b15f62d3410d8253241609e2537c05300aa2f3a3f0c3f30ea61d643ab8c110f2e28d452b83330eaa304c352874910da1b7c3f8839102fe032c2f783f10f4a2fec083810d153a2dc41d983d501861dc23d2c83f0eaa1d4c3ac8c130b2e05fc065875718221d242f783f307e21ad45b88105153a16e42ea80c50ee3035c52442db8ea61d5c3ac8c1106661d5460986a50e9221b43718797146a295c6458a6f0ea61d5c3ac8c1106661d5460986a505960e442cb817f02ba032c2f783f307e20fb409780db1492021c3ba8c8f179e08240ca82db0fc21dc43d28160991f0fdc0804a6f8ea61d5c3ac8c1106661d5460986a50722165c06583f107da312c537812f032a308410481e915dd28d6199817f0a7a039c09447f3991e322a3ccc7570ea6184418b86970da11e2e4388798838b1fcc1ea40cb819648a2081c7590ea60fc41ef825d04f22d32065c0cb0bde0fcc1f8803101b1032e01880cb0eb217bc1f883ed0206081c0e281cb0dae032c3a9875914922fa43c580b116991e2e3ac875307e20f7c0e28279050218dc338410387e20fb451a40cb8ea61d64524800f0196295c0c0807f13aa2bbc020829300622f1c8da87710f1603342578be90826040a8dac0410ea61d5c3ac8c11067214f40c08799025544e60c0812d019a1e64438878a82132fbc07c8b5a82071d4c3ac85ef07e20fcc06c8a490bba12bc25a8be923021dd2065c07f0eaa1d4c3ac8c130eae30443a485ef07e60fc491491e5020600c4084810b244a038c54e8b710da62fec06c8a7302fa0cb41d985330b721ad45248597072244e48da80cb188d48ae3aa87530eb2304c3ab8c110d461a945f780f716b548a63ac875313aa2f2a913c26319a51f8e44387e2a44b1d543a9875918261d5c60891e501ea2fbc35187530eae1d64608810902162dc43698bfb0d6a35e28c1d18302c5488e43a9221908a1e725e6c6271799487e0c68014a43b34ac69f84831ac9486e1c88164a3df1d643a984b309522fa28b8c6a523dd2f3e3ac8753179e188c8b84bcf8eb21d4c5e78bbea2e70fc41f69172a4331d643aa864ca42f1e6443888408ee71dcc3c648398eee20e290ac48317d5484e42a87ad910e1eb2908c4ed07fd218e43c8862a41f04fc08b520d827e0462905c1f52129482626c90dd056948063ab87532401481e3ab87530c1e1b42902c1910029480629486cea3fb00bc0df80e123cf1efc86782b4a3af04bc08e517b8abe475a8b8c62915dd42560c681b0979f18945674bcd808a30ea5e3c7590eae1d4c6088a5715de2efc314804718752d561be815296530c843694ad19a8e157c6bd4a6f82fe45c252ac637212901462f785eb07e20fb4028917a946b00ec10349ab85fe2dc23bac7550ea61d5c5e78bd10d4226ac3ba87550eb2194c3a98757179e2f3452a81ab15a126ae3ba87550eb2194c3a989ab0eae2f3c5e885ef07e60fc45aa86a518d2295411f91d3036229bc0fa80db1886030451a4a6f9ae633f43a983f107be09ec66b825f165129563aa875923fa194a3bac07f0eaa1d64329824f23ce00f452a82430ea62f343a485ef0bba0fc41ef864b23a618bc9008a6f013628d40c18297097603343c7827f09421dd45948bc710be196c3414bcb80e6005252ac7570ea62f3c3aa8bd107da0f9c35286a316aa2f2c17980e301f203dc5378a5502fe165c1c881650a7a0ce409692038f4621fc3cb51e78eae1d4c5e7875517a2480c35291e716a9480e3aa87590ca6093c3ab8753179e2f341f883ed04122b4656886251ad148063a9875517a21d240bf859707221c7444087750f52058a8ffc77310b5479e3a9875517a21d5c5e786a317960fb43ac8653049e0f9c17980f90bde0fcc1f8807323cd)) (q (ReplayFast.packedGroup 6 0x31c3a483f107be2f1425b86230a7210a4406884510be1e8c525805f052e07d43428ccd0caa099c3f847a38eaa1d4c3f089db07e617bc1f887a301ad1e463c687e10eaa1d4c4ed83f30bde0fc43c88a4b01b2035c21887a387f6025c00a47918f1a1e4421887550ea61e4401e80c709761e342008757182a1d245e286230a7210a4406884510be47c23cec4310f191e463ce87908a3b1a5428e47918ea61d541f983ed0bd604f452c8195018e17941f3816f0f5229d407480e717e22d743c88085010e2bf45e881ab07ee1e8a3c8c7550ea61d5c60a80c707da0f7c610879100822f1457a83f7189e08d23c6c5ef0f1a17ac21d879d0ea61d542f783f107e61e3406c8a4b0eae30540638bc50c4630ec0608c608f53312c0608c248f3f11ac03b80a48f2314f425d82970306188c02180cd08561e443fd880e8f3b1f843d4478d8eaa1d4c3ab8c15018e00f43cf86230c4a2f1457a8a4900b2015c52c8a4b03020ce429e84bb0f1a1d4c3aa80c70eae30543cf8623178a189457a80571496016452c8a49007a0fcc2f283e700fe1f140fa882f0caa1e74071816f14ea02140738afd03562d723cec0c709761d543a98757182a296429e833903021d24096879d108a217c34147c580fe031c3a987550eae30543cf8623178a189457a80571496016452c85ef0fc2276c2ee83f107da08043e287f310b6005407e91f3093a04fc3d28bec90b701fc3aa875313b60fc41f383f717a2022457e91e104a51fce3aa87530eae30541f683e70fe6322c1798c6f0f322d7416a8c7a8f8b1d543a983f30bca0fb41f380e302de0bcc53a80e716b91e7e3cf8a49018e1d543a9874907e617bc2ee83f11a5621f43e28685097612b42598a4b17da2f448c080d68f8b1e7c6b48a49007a1d543a98757182a0fb41f3885b10c221743fd87c514ae296402c8af5066e07bc0ca812f14df320c17982d916b9295e3cd8c190eaa1d4c3ab8c15067214f40954a49818e1d543a98295052e2bd402b8a4a8f3f00f43aa87530eae30540638749178a12dc29c879f14b234ac215880d108a217c43e8685211a0a5c57a8053149521f63aa87530bde177432a848b09462fb2417c5ef0bba0fc41ef882e8f3f031c3aa8753178a12dc01e8757182a14e40c0833902561e7c3fd880f08551f8601887e0905f128c14087d08fc300e43f047f185022d4a3f0c0c70eaa1d4c3ab8c150fc22f1431185ef0bba34ac3f88d3f093a12145f647f18ea61d542f783f107e6036452580c70eae30543f08bc50c4630ec06083fb08d631823f0c5ef0bd600c401c843a8fa31d543a98bed01622d4a3c7c85f108a1e3a3d4c0730f511e36066878d10ba1e6c09547a98eaa1d4c4ed80148f4b02bc54f47a395ea2f345e2478982fe478a3bbc51f02311dd621883fa8ee322043b7c8450f511c763aa8753052513c63bb87b4896b44cc34344af8862017a226c0c70eae1d4c5d08625158505160db8ccc8213128420e40cb999a35bc17f8d12818f032c01887530eb2031c539810913aa1d546098015028a051c5ce8c070de635ec149c62d0e1d032e08480cb18d21d4c3ac85ef07e20fcc06580db149204240608c4282130f9c06585e507e61d4c3ac80c714e605bc3aa8c130eae304435186a5021108d63ac87550ca505968de917482c3113c1fd410384a61932064c3910b2e1c645ba86de818f1d543a9875918260e442cb817f0eae30443a483ed07ce031c3b787a310fa03248b88b5b02c20bca064c0c70ede207c3aa87530eb2304c2cb80cb0bde17741f983f10192040c0b287750c96474c3178431093647bc23080870ee105963ac87530eaa304c3ab8c110722031c3b7887d0b2e1d2438e86a317de0fdc081416181c60582081c0c70ede21f43aa87530eb2304c2cb875718221d240b2810322e22d6a0b2c0c9019617bc1f983f10062035c02f410381920654063876f0fa21d4c3ac81ab03ea2bec3aa87530eb2304c1c880cb0bde0fcc1f880d7149202141478c53046a082c081410b86321b4a064c0c70ede1e8c3aa87530eb2304c2cb817f01961d5c60885ef07e60fc406d8a4901922fbc14986a516b6042c90d808515f606ac2268bbf178e03dc0b2444d81961d4c3ac85ef07e20fcc06d8a490eaa304c2cb817f018e1dbc3d1810b2436021c3ba80c907ee2fba085c7590ea603245f785ef07e20fcc06580db1492207c3d187551826165c08583f70eea021c25a846085271d643a980c70ede21f43aa8c130722165c3a4871c82171d4c3ac83f307da17ac071813d14ae039c5ad85ef07e2032c06d8a49177e2f1c08581ab010a2bea11bc17f02c105963a987590bde0fc41f980cb01b629242f583ed027a30940218a5681931d4c3ac882f0eaa304c2cb875718221a8c29b84f10eb21d4c2f583f307da038c07480c882171d4c3ac85ef07e20fcc06580db14921d5460983910b2e05fc2f583ed02ca30840718043019304f452b40c78eaa1d4c3ac8c13072205fc0658757182217bc1f983f10f2e031c5ad80c914ae14f419c812b025200f407480db17de2924020804315de2efc085819503562bec042828f07ee1dd425a823682170fc41f68208819321b406587530eae1d6460887490bde0fcc1f8810b17f614cc0648a4901b629bc0298aef066e31843d286e081931d4c3ab87591822042c5fd8533107e) (q (ReplayFast.packedGroup 6 0x2b8e3ac8757176e300c3148ae2954f1d643ab8aa6989744643ef4767801a1d9c3e04c258c4a2df25d1c02f174530861ef83ed06461d546bb8cd31aea34546aa82ff0a0e2dc45b486f118331bbc8ea49ab87be0fb41918d2f1a6e34d466089ab1a1130564008c138e4e3046433884b0cc52d963ac8b64961b1d643a98b0d16552d9686a8b6516e1303e12a90d496c72d8c3598bd695bf1f3c56f4add8eb22b72606c315023d301e3018cd69733276c6b74ab59a2634ac6b780cb156a35425bdcaf317592bb657987590eae2bb43788ab7173218a45bd4aed8eb21d5c3aa8aec979f20142064add95ba1f3c5d74af38eae1d4c0638bcf15e6189c5e14b238c4a189c5914aab8bea1d643aa8d2b199a00bc20687ff10f21f1c5df8210954b1d543a98aad15561bbc5524aa796962a9c3148b20980320ec41584dc963b17dc58dc57b09d526ae39389aa95c31d5c3a980c717fe18945704b198bea438258bc1510eae1d543a98d13199a1e341ae8b1d16362c643778b170af6354407090f31a652fee2fc85f705912fc62068b6f801a1ffc43c875c96c317d43ac87550ea62c7458d86ef162e112c3254b5f90f24692558c7590eae2ac45b78b5f0c4a2d825f7c7c10f7620ec43c882b0f8e13740058216956b141c8ea4ab38c322b2a558c7590eae2acc55a862315612fb63058be982a217e42f785eb21f12f8e3068bd182a217e41f883ed21ee081a5e6c6f116d12f1e37886ef22512c562f785dd0936487456acd1306ba2c52562cad515ae188c5624af38eae1d4c5e78af2978b1c9c33149db8eae1d4c4ed4b1f8eb21d5c5988b2f0c462c7a586cbdb0cb22f524edc9db178a1acc3588b0c978b1d4c3ab89db16e21ad45a04bbf845a1932424c87910912eb61f683df0646032c5b84ba3a23607025cec62315bd2e2e17f8d0e97132fd43788bf695db303c576862917792e0e37a86f302592d763ab87550c3a18845784b5b8eae1d4c063861b0c2e2bca5a6ca9d17c61bc45f04a9d8eaa1d4c5c18b8b0dde2e22546c87908461ffc204481980e2454a0a8ca9d0bea1d643aa864d00f22a7c40c8b4d00f6350c1318d4d15860fc41f985ef00e6035c1ef827f00ca1d4c11682130f8e21e43ff815116b6352c3938b3514522d4c057814b15192d6e03c8a9f10322d346a1826315860fc41ef827f0eb21d5c308860f1a7e3314692802b09161024597862316612d4e3a9812d16921bcc58e415180f635341f883f30bde01cc06b87590eaa05440a68d4716b62d4c59986f116292d6e3ab8753025a1a845a84b538cae288c0578a86969b01e403d8a72903317d43ac87550c9a01e421e8a73153e01942fa87590eaa08b4325845d169a476c40c883b0f9a084c1318afa969b01e421e8a7309122bea57ec6031ae52bee87e8d7295eb35c4577c6031af52b0e2f785dd14e61282542c6031a8d28c617a81c0944344b410a4a198cba196c06349f9943228c405a89f893ff2a144ff80b514412a1605780b115092a7e67e860319e52a762fb85f50eaa1d4c38681510e1529d623d864a94e717d42f785dd14b2182c24e4a6f963e2eb432c8ba6945b29fc5164785817a0034865878494b31d643a983f107be19dc338860d04f11a1e3a882950c4e1a1a52bc2a301ad292e2e187469493172429549db9622431c59e487d8cbe189435c485ba136084241cc4cf05560362417c4bd2331203e262859b0be51a163a88684901b133406b480b851a1a0a3f9c5a30e451fc60c3816e8fc30e4438d47d18a82171c25f85f28f6b18ac33d4461896211822b0c1730ac220e43da47a58c920ffa3d1c53502511e7616a82d91db51e6e2ea921702511e46349870c8f1b359412f8ccc8a3b321c0df438389fe0ff211ac60f0a3906c62188208825b04b43aa87530eae305406382350c4a2bd40d883f107da1e7410442359ad206c43038ca8825b06c43c684010eaa1d4c3ab8c15018e2f1425b86230a7208d4214880b10ba1e6c60c838301c61e4452c833902591e463a987550362031c3ab8c15178a188c11a8383025e30ea1c1cd6919521d543a983ed07ce29ba11ac7550ea62f140d883f30bde0fc41f6803d01b2292c022820915e906c63f087550ea61d5c60a89db018e0fcc2f783f10f46036452587f103622f1431180c1179631820d8c383046a1f843aa875313b61e4400a87f10bde0fc41f987a301b2292c3ab8c15018e0fb41038af5036206bc31280f707fe030404c8c6087071f843aa875313b61e4400a87f1018e17bc1f883f30f46036452584bb0306038c3c68757182a1d243d2840f180214cc3e8813f0296053453a8ba3181a0e0c06091b88fa308d43f087550ea6276c3c880150fe217bc1f883f30f4603645258757182a031c54f811f018202b45a981c315ea06c40d7862501ee318404c83fe8f4b1e3430982350ea61d542f783f107e61e8c06c8a4b0fc22fb421081070f4908d63f087550ea6276c3c880150fe217bc1f883f30f460364525878d14b2010c0208bc515ea1fcc406840f0fa2070c9078234901b483411ac0fd01f60fdc8b982348fe71d4c3aa85ef07e20fcc3d180d914961fc40208af507da081a3f8c7a30f1a310c3aa87530eae305406383f107da30ec31286db15ea311c103852916511f1631890e88f5318f487047a38f3a00f43c684010fc21d543a98757182a) (ReplayFast.packedGroup 6 0xa042ee85ef0946042c3aa875317d22f4453c8aa11a5635946b88d131aa2122c0708b3516661bbc26e8825005a2eda550c757154129e60a885f507be0fc430482810bf208ac113888504ce20ac6b286cd17a522161ef83f1050217742f784a30eb21d5c6698ccd15ca29bc57983550cb231ea415c5dd0bde182425181510bea099c6b28ab1036e0d541f980b1016a115c22d8abd029e27c21aac7590eae2b120a2c61502160f7c1f683230bd6177429585f70bea1d543a983f1028a09e45398a59043a1c341aa8a77145e1cc412e89db16c20d7468f4731975e34021aac10b028a0fc41ef827907da0c8c2f585dd0a5620ac5bb8bd117d22f4a10ec5f70bea1d543a983e707be0df42bf870a828b195408583df07da0c8c0a885f90bee17d43aa87530e9205142ac8a2f043a08ac386866d14ee2fa45e88b7b15622bb435b85b7076a307469a8d1f0e620bdc44288870fde29e42018aa506aa1bc41ea829515992a963ab8c25156d29e657687570eaa2b643788ab90c4a2e1a53bcd37173a35f210ec37b043928be5d88cda843b05142ac821d0caa042c1ef83ed064617d43ac87550e922fa45e88b7b15621adc2db83b5183a35f4398888d108a1ecc0b98c870eae2a9c5528b23029e29da0a2c5eb0bba14ac08583df07da0c8c10e882b0cda28bc8e4875517d22f445bd8bd3028a35c40658bcc945f0dec1a8810b17d22f440a2482b8eb21d4c4ed86771a6a336c6b7847f005a28ba212c0e121a9087632a810b07be0fb419181510bf217d43ac875304aa19dc113822b06f620ac5f4821d16f6156455884250d6e336a2accd2b1ade141c6a844258b6e0ee43a485dd156206dc35b8c1d1a6a357c3988d7d110a22344438845107a1ecc0b9842502de20bc0a7910d14f105be3ab816e884b1d5c3aa86ef0ab22b345788425236d20ae1a8810b17d2051410ec3f107da080410381ab006208720a2c3df07da0c8c2f585dd0a561d545bd8bd31ae2032c55a86ef16d1042e0a2860910561edc08585010d9a2fec5e8835115522b8c572ccc10916334a571c5f50bba17bc251815107e6116c2aa85f900562b8c6728d2b1a4e2fbc0de81e721ee30d2571c02b02a217e42458cf71aaa35945f781bd15bf079c87b8c3e95531edc1ef83f1050217742f784a30eb21d5c5978b31154618945558cf2821705143ab8753021520ae1ef83f1028a18241408c4e87e70fcc56f8d2e828b05144158aa90c292b261bc870c9553336c680825d07e20f7c13c87571ade2fb45e88aa1954e2c8c5548623154128be3ac875716762cf42068625222120ae0a885f90bea0fc41ef8c53028a28bc6be87571ade2fb45e88375156505be5718ae50c462b220a2c5eb0bba14ac2fa87590eaa0fc41ef816f04f205143db89db05ea20ac56e8baf176201b486d8b2b8f7621e43e38bbf042520ae4ed82f50bba17bc25181510bea1d643ab87550ea62cac59d8b41167e2cf432b8cd31a5e355401581c1090a1f046a1883b08b620ac2aa84d70d4635ca3dbc7b704ba099c67b47b7a44e32ea0a2c16f0bd6177429585f90bea29cc52c847f17da051417a8bd1174a2ebc5d8825d005607043dd88790f8e1edc0d7825d00da42c23dbc5f50eb21d543db864c976333042838cc8975f33ac2838ce4974b2f4c567cd2b199a2ddc5d1414597da0fc41ef827913b62f8c5bb8ab1159e05125bbccf304ba333256bc40d158f429c3e347b78bea1d643aa83f107ce094c237864a87e712242458d2482df1edc2fa81510bf217dc1f985e507ce313c5638ad704520b1c11e82e3002a05bc087815295af17e410c82bb03652b1e2fc85f706ea0b22517c5f70bea1d543a987cf86ee1c323dbc1510bf217d43db837504511ede1f883ed07be313c14082010cda195412a85eb0bba14ac0a885f90bee17d43ab87550bca08b410c91c917f60bd45f682c7059634cc2aa858108ae2af451787b70f9e33046958d37192e2bcc0f086b1156e1bc457847cf87e20fb410087570806141c6b08d511992328457681e10c462b5a3dbc3f107da08043e78d2b199a3544654802d03821f043dd883b10f220ac3db84dd000a06a430390ba945f0fc41f682010eae28bc5bb8507198234ac5638c9696ef0fc41f682010eae35446648ca1158f2bcc0f08c6e945f1d643ab87550ea62e945da8baf17662ec45638b77145e12b43128337052a0ebc1c28183226934ce0a885f902b6043c00a4b9d8a0e358256ecd2f0a0e35523e7c75715ba1f3c5ce4adf890a350a567c75715e61acc35b8ade828b1d5c3a98d3315e605145674d338d661adc5d84b6b8e4e334c68a8d551a860bfc5b54cab8c0635e2647c60519552ba63ab8753018e302c3128ae896d72dc43ab87550abe2db45b586f10d6247525cac7590eaa031c60286f117292eae22e83fa95b32b643138baa954b1d5c5524c8b881a19844258800990f08643264ab395662bb25e9c75715662b72552caa516462a9a537c7590ea629ba5c9c7550ea62f645ed86ef17a52e46017910f21252e263aa875317122e0c5c986ef1721305660a840c98233044400484b90ce212a627c1510bea17e46274b8d8eb21d4c6ba8d4b1abe120c2af8b8c990743342244ab38c2e186c5594c7b8c522f925c6d0a316592e263aa875317122e32637c6b11595314e1408c4f86ea08aa5dbc8792229)))) (q (q (ReplayFast.packedGroup 6 0x345417f8d74828b18c40a281b50f9e1b5e0c883f107be01e4140822a828b06d43e783f107be0dd414081b50f9e0dec2f585dd0a5626ac610807906a2051436b91450aaa053c55a848b036a26ac2f585dd0a56308436b83df07da0c8c1f8811f0062099c1038ae28daf032c3ac85ef0dad05160da85eb0bba14ac4d58c21005e0f7c1f683230bde126c0a28d611a4235f417f80e116c905162f285dd0b0206d461083df07da0c8c5c68b6b13b62dc450c8a5902892a9e06080ba954343a464b4a9b8c0618148748cb2952f180c68c4a8986f61c3a53cc409084e43dc6234a73995635ba52cc50717151f3e06586370ea61d6433885ef0bba438424e47c3819618023c3d149038119b641d878683970c6436841518eaa1d4c34d87ce8197032c0a885f9039619b23ddc7c308921fb440d466d97a2032a0e5c1cb0029105e54480af1449087654d80ad147d05be54b80ad1475042e3ab87530216430c5b8410b8d621adc5b340cb8bde17741f883e707be05bc065860d0c26128c13f8417043a0df4085866d154233cc5538ad51ae1105e2fb85f50eaa1d4c56480cb0cda0fc40b783df0c1a09fc30985dd0bde128c308875302162a846b28aa71ade35c43938b348217032c306816f021633cc1318d6482172ac4065c16f02160fc41f683df04f2105c52c80cb0c16183c28f87b706462e6210ec10b0bee17d488b40cb81961edc2ee85ef09460fc41ef8279021605442fa87550ea62cfc1f987bb1669032e1f883df04f21d643a983ed0c1219dc10e8ccd16ee34ac065832308fe2e8c28089da94b3105c0b783f107be09e42fa87590eaa2964305860f0f6e33346798d6f005601b45b182f51656070252cc41702de042c0a885f50bde177452c84a3167e17742f784a30ea60fc41ef82790f6e0fcc59a87550f772ccc3dd8ccc94b3042c20b816f07e20f7c13c85f90bee1d643a9867714e633cc5bb847f163a14045678aab05ea0d44164421d87e20f7c13c87590ea6182433b8a731a02336c68f821d162e09746be835d16c1105e1f883df02de09e40a885f914b2182c3db841694b3042c1f883df02de09e40a885f50bde177452c84a30f6e2d045714a5994b20fc41ef816f04f218246808cdb04ba2ae252cc6af07e20f7c0b7827902a217e42fa8a7914b21edc20b861494f305bc58c8ac282df29e40b747618ec20032559c46b08ad2ac6085866d0c2617742f7860d094605442fa8b4106a919b630981510bf217bc2f58ab682df20ac08585f507be0fc40b782810c122ac43058d351ade19b40a88bed06aa12145624ab1821617d41ef83f102de0a0430586090cda09540a8875707da2acc1918ab11a562eb40658adf090a2cfc69f4adf96762e8a558c3df07e205bc140860907da2acc191810b0bea182c336815115be0d5455882ff1a12121459f8d0a95bf0f7c1f8816f17da0a02559c5f5156643a465486071ad12ace08583df07e205bc140860b0cda05442fc85f70bea0dd459f82c917d20d545598aed17a52ace579810b0bea477c3ab86b115be2acc69b4adf8eae1d5424284031a9a2df43788bc0959b1b6c35d43558eb20d5456686290c4a2e9a566c7590eae2f943138ba882df042c0a885f515be05bc305860f19b635bc6ba8267154210445718489158b2cfc6a5416f95be17bc2ee816f158a336c30484a315ca2b8c6664ac582de2b7c0a885f502161d543a985ef0bba2b142518b3f07e62cd45718b330f770fcc08585f523be00ac3ab87530c2a34ac6b28d711a7e1bbc0378449102621e43ff87bb081a436c28082f50da52b163048ab91add05be0b7882b980e33320b7cadf02a217d42fc822b044e042c2f785dd04ce313c0b786150946359441586cd17d22c741f98ac4905718545f4882a82df042c2fa91df0eb21d543a985ef0bba0fb41ef86090cee35bc6be8323093a15ec5f48b7b156206dc0b786ef16ba2b3258ac1e7037d2b7e56f8b1496c7042c28f89da96830fcc59fc57b08b52cf658587570ea62cd43598b3096771ac45b34b1582a217d42f785dd0eb21d4c35786150cee127408585f90af611641138b151676044400a4b3b821617dc27481510bca0f9c0aa80a109f21fc258bc10b0bee17d43aa87530af21c2a58acb1d02152bc620686bb100621a6427886895db045400a4ae38eb21d5c5518b310c4a2cba085c10b15bf05442fc91f4882f2a8420b801495b300d400a4ac595be0d5255ccbe915412ade21d8aa980660052553cd2b09163592552cb6317b5042e0858a7982a217e44fec0370029221656e8d74884b02c405a89fc828b1d5c3aa875317b62f5c5ec8b0d1aea34546aa8d770d663062085c5f70bea1d5c3aa87530bde17741f883df0216051430484a3050210943db88850e1a0d4410e83f317d22f445548b1f0a0234ac6668d131aa21b4c01680e105ea4352442c1450c1210943db83df07e20a0408583e706fa2fa45e88aa11aca35c46798b17162910963a98757028a29e428086d305ea05442fa83df07e2182414085f904560d440858be917a222145508d2b199a344c6a8802d084922160a2810b17a22fa43a9875714f2140436982f502a217d41ef83f10c120a042fc822b06a2221401582671a2a35546b280e105721f5c43c87bb15be06fa53cc1510bea0f7c1f881450c120a042fc822b06f60f7c1f881450c12) (ReplayFast.packedGroup 6 0x1b820b1c17f02c5057e0bf815e8e5b1d2c396472f8e961cba394c74b0e511cae3a5872a8dbf1d3c36f40cd83060332340c7510d0119fe3a8867e824f06040934129830204a2092c181024904ae0c0812a8e331d3438c471b8e9a1c6a341c7510d051eae3fd87aa8f6721143d9476b8fda1daa3efc7ed0fbd1e0641d878090432174410483390e220ca404c871101120de43f8836903f21fc40f47e990fe1fa241ac88710691e4e42787928eff219c3bf477b90f21dea2eac8470ba920f642085d48fef20fc2ea47f5907a17521eac7f707a91d6e3fa83d4801b1d6c006476b8ed600323aec75d00191a1e3ac80cb0ea619c20b9c17d02e512de25b8686905f17044174a4b8ea6292a3f9c7550fe5295e0c58a56901b062c4064aab8ea247c2552c039238d2a860659200953b063c8bc4a89868645aa53bca19157d036e0c580da81ab062c06a40d38316034a06cc18b01b1035e0c580d694b3032c86c422583220892111c19104451a463ac869094ab1d44846413d831204f20e8c18f03a1074e0c781d2910b18bc87046eb8eae1baa164c193059107560c781d483af063c0eb47478ea61d1a374c7570dd11b9e3ab86e6835f06340d741ad831a06b20d9c18d03650b160c982c48587064c16142c783260b1a114c191045108ae0c8822a844f064411347458ea61d123a1c7530e851d063a987408e471d54391483980ea2ae2415c18b10711ffe03e91448ff3183452a47ef8062475a3edc2b90a3a08523eac3d50baa46143fc47cf8fde0f52387c3d50ff61fe22acc2b9042e14768ac87da893f141c2af849f000e002422484a5a2a2137224fc5070abe127c0059108893f141c2af90b687e7038487d4283894a176c24f427d84fa0f6c1414221910e1f520e5c02f0a39051607084d8821718c40858d2b0c0a2a82085c0cb0eae1d4c085814502a31a5486b41458216051406587570eaa1d4c0a881cb0c761a4c3c8870b0da21b3c1a8855505ea14041908cbd23aa33220e5c10b02a205143e780cb0eae1d4c0e585fb0c7a1b4436785010642337c65e8cc9198a0fcc848802d0ab1072e08581510f9e064406585ef0bba128c0e58a590e1e140401b832103ae2a6c6b88d131aa20384016848b221215542af8a9d1a7e088422d470f8396042c3ab8753165115662af91088397051454d8ccc82a3032c0e5410b82a22aac0854151821618f403e85590f9e1c3c22d87ff0afe05446bb47ff828a20aa387c5dd0f9e17bc2514151891629da085c5590f9e064406585ef0bba126c08583f302a235c46a6802d1109054631d87a8821705440a28559154a17bc3e785dd093606443aa87530bd614ac1f98a770c7601e41bd870f04561554544810b1ade352c037802d0ffd2a260e680148fff1ffc2244a778bd6177429587590eae35f46b88a7702162f5c5868bd50c4a070c56941518ab21f3c0c880cb1aee18ec3d487cf1aea18ec0a88d150eaa1d4c56e8d5501c200b41f991090aaa2a22552c5ef0f9e177424d8191019617ac1f683df19a6336c6628cdf090618ec0a88323021614ac3d4c6990c01042e08587570ea62a922acc7a90ab12b5601b8c0c94f300b485b45598f9e15640a285ef0bba126c5618a789593064434e8375062a0b2255cc1910c62090c1144a798eae1d4c6668cdb198a1c9c2418ab917d515662ac87cf1aca29e4555c63d00fa1f3c2f785dd155529e63e78d430bde177424d802d07e622163ff91db08ba46f23ffc7590eae204c43c87ff0812187430c8be48f8706443e145598c62221453c80370ab22b1603e9204956300b4245910894f317ac2ee852b028a0fc41f68ccd19b628bc3938ae121d208022acc8850bd6177429586ed0f9e06443ab87530bde17941f883ed09361604558855900f229e43938507018e34ec2418beb21d2189456d90f7041129e66af8d4b0906157c016806f221629e2558c5ef0f9e177424d83f31725221655885eb0bba14ac0a287cf19a634546ba8885158a2b223b2c76500192b3e01b811e9593355407086ed0eae1d4c2f285dd0b02350c5c4855f06a22fcc5fb86b321bd2ac65618ab0958b01f40c889fc9587064401b91e0956317ac2ee852b028a333466d8a2f15622ae636d8cd6956f1b6c6b94ab18eae1d543a98bfd17fe1bc41ba8b8e828b1ea40a24355822e1b1c08c4145828a032c3e787570ea62ac41aa85fb0c761b443678d4d1a6e35dc17a850123b22ad61338ba28daf0dec3c843558f9e06d41aa86d68f231d543a9879086ab2ac40da87cf06f635346b891d906a92ac63188ab5028a032c86c8ab106a217942ee86ed0b0217bc3e7849b0eae1d5454d8d131a7e354490e80e10abe2f845ef90f31ad12ac62f285dd0dda16042f787cf09360fcc54eca9d17062ac21aac0790bde1f3c2ee849b032217ac1f883ed21d2080487c8354956b032c0a281cb8d2e1d5c3a981ca9357031c3ac875513552ac63aa875316990516318814493572e143788be6828b051403c87cf0bde17744d58aab89462cfa4d5c1b507be0fb40a280cb0322180434e832323be1f3c3ab85ef0bba126c4d58d4d1a4235f46b88d7b23b20bfc36d8b66935717bc3e785dd093606d40a291df01960644300869d135629645558a9b1add2aae0da83df07da0c8c3ab87530e4e2eb45b882ff1a32342c36d921494b31f3c54d8d6493b7)) (q (ReplayFast.packedGroup 6 0x35d42508abd0f6e06d401d8d2f08421404552810d02260c546aa8d15044209a450d89f5144e28944f18a231452120424383bb0a7a105c55b867e882f215442f917d10861cbc2c486f123a909a66a687550eb217ec325864d0bde10f42ee84a1157a1edc0da8051019634bc01d8421021a044c1108c1b0eae1d4c3a484170902121c05a89df1402281c5018a0507720ce429e8268882f35343aa87590bf6192c32685ef087a17742508abd0f6e06d402880cb1a5e00ec210810d0226088418a8d15154a3554070806f045a11743ab875313f628ec4f28a3f067214f420b879502562b7453a8c64882f0eec2de828b8f5a05ca134c28d1016215442f886122fa1c5a110cc1b045a11743ac87570eaa1d4c3a4883f082e02c410e816f07720a2c0568339152a2a6425d868310aa2184110870f04d20e1440c441798361d643ab87550e922a042408487082e02bc19c853d150e2a2c14b868310be4884421812b0b2e030452e80a118c92a063ac87570eaa1d4c3a48b35165e2ccc59884bb052e1a0c42a885f10c245f454083390a7a16f41dd87178e1e210c38b872e8f6f014401c8d4d0eaa1d642fd864b0c9a2af42f7843d0bba128402880cb07e20fb420e8a7518ca2c7c21887c5187e081c61d87b70182282a53ac7590eaa17ec53a4b1f991e3592586c55f15c52bf6563821280a322140288a77950a34fa537c7590eaa17f453a810280a335340288d65145f353457e4731901647fc44545eb88760fea028c48900a1040e3ac875507e20f9c0c685fd020501462f785eb1a9a1774442849b163e29bc21d810b01961d643aa83f107ce2f94028862d0c96193423d8253031a180434c86930a562c34398825f145e26ae0fa8b2080a32f942f785eb1a9a1774442849b163e29bc21d810b019629dc0288b210f6d01466828cf314de1d5c3a980511356031c30b8bea94ef098c5f249ab94ee1d6432c86ef136626ac8e68bdc97cb17bc6a685dd110a126c3ac8757165e2cc430b87570bde35342ee888509362cc43aa91eb16652c7e44285ef1a9a177424d87570eaa108c695848317ca2c7c59991eb16612f960858be504c633ca695cd2b17cb17bc6a685dd110a126c5f24b4b94321d643ab87531696195c5a84be58eb21d5c30c861d169628645f250a38c5e2ace03b8ab2964300cc0e94a6f8eb21d4c5378a191642195c592509d80d2084a848c06906ba1f6a846c02916dd30ee61f8d6503ce334a616d08d18760784616508d83be07a46664d4d81961d643a9862b0ce534ee31586709a6f18bc22b4d358cde1d1a699c00f01ae035415380609a5f00ec0eb4d2784fa09fc01d829b03a9349602c83490279347e21783fc9a131a642be84e896df2dbc2044d01878a33de19f832295e709545794ceb89061112672c1af212a08b4165851c99b7151409e4c6f81c231ba664cb73232d2e7689082148a07140c5ce4cc585fe2e8c660c501197b15f45f04cbb831a18025b1c22d16c532861cd829907e9325e305841c98bf317c62e83f498f718cc13b915e98df0bfc15a4c5388ba1dd2627c431040d311e295811886cf1a6c1708366986b0b2c84a4c2590d21efa443c02d110d30862838b989683037c5a04c1d898210725a0c027168130668bf872e965306cc163822d165130361a18206980f038406f8eba97ff2ed440d4bfd85ea0ae25fdc76d10a52fde867876497e712445d84bef8e221c341e48a4a97db0d043744887890a221a28ec2150a3a0ada5f4c45d07fd221e443840897cf117486245618b6615822b7c1e11b1d159e2b3856f0be52f8e2d1871097c31a642754ae395c613725efc4830ebe425a5edc42307f12f66224915109b52f5e00c8dc08e4b1c9435e4bd582aa061c0b685f297a713bc26c4bd1a14a2ca25e6d15108912efe33687cc976f20a426c4bb58eda084a5d9c43107f92ec6216841c975f098c1094bab890610125d4c7b307a9211643488448fd71ecc3f54ba784ba00ac0e04ba5a13a084a5cec30105f61f525ccc02f08152e4e06f8e2c971f0ff41fd853f0b4217ca5c6c35102a52e2e097806097130c8c5c3c33f02312e162118b7d89da0ff25bdc6bb0c5206fa5bbc35122492dc61a882f505912dae34d81930c6645325b4c25d04252d9e27684d696cb109c2054b6383b206ba5b0c02d090a42d42224b5f87f60ffc21184ed081644140a24b5d804a1da25a6c7690fba0ad25a0c0190ed50d9e1b382c696770dac59d4b3f8992036259dc37307e92cae17381b28b5716ac1d287f08e731ce43384b2986a20852436c86d16e61c6258ec60d04de07c40e94b1988f20ffa58bc6330c1a063c87f40938182024a579c2f503ad2bb617a91dc95cb140423f842095c745448624ae18a7e0ff256fc0e109de0b5c9044add804a030400b87610efe024a56dc69b062a0b22569c31523b92afe01c818d17952ae634d8379058d293e10a82b7149b08b416581b2910f111443fc423175521e65af875c908f00b4423487180e6059c0ac4867886200d402e485d8d360b22427c0391795211e242840c80ab015406c48458d7a137439285550e2515860be856081931d3406448418e9a47b23b1c47f0ec520fe5268a4e8e63042c398480b8ea2202a41dc19321ed1e8e0c087a288c3163423047e18e9a1f823fdc74f22e11fb61a191648dc71d3c37146e18e9e) (q (ReplayFast.packedGroup 6 0x1d5406386f1177904b6442805104aa1d643aa86b90c2e031c0968bbc8d73221402882550eae1d543a98bc1178604b637781650e4e04b4862410387e20f7c01d8280812701443ac8755190e1c72028c6b900a218bc04980cb0eb21d54300864b08de040a35cc0510c5e024c3e146ab84ce00ac0de46a7806a107a028c093019601440c886310c01105e318824300ea089a110c927125a1964489421592b6195c4aa416580e22f1a096c45d0ec5042686087cc80a3024c06583e707be29bc300862d02120df40968051042a105c0b28cfd1a321c9c06387570ea6088220bca2f0259088630b835d1741085604980cb14de18043168d7b02cb180c096405180a232ac096405180a2024c550412d80a2024c0658a6f0c0218b41f383df02120df43ab87531a7e344c6798d71025a35bc11a92070d9e354417a850122f504b66898d7106ba35346b287570ea61abc3938ba1025a35a2084c0510126032c53786010c5a35343ab87530bca17740848d2f0da205946b28d3f19e635bc6b8878d0e4e42bc2c08d510abe2d220b2c0cb02121d5c3a980930da232ac517805101960424697809314de1804316860302ca1a9c3db4165821228bc06580511a5e105a084c05101262a846a68afb00a2024c0658a6f0c0218b46a687570ea617bc2ee8a7702120594301812d1ade35c45a5872709422faa0b2cd791ad21d5c3a98d7b0e4e031c30b861916962f0c2098bea82131224084412d8c061a846b78d710e4e04b2084c06505ea024c0658a6f0c0218b43ac87550d561174329822d02ca180c13481091ae221ac43290bd214a11245c1821482cb0bd404980cb14de18043168d791ad21d643aa865300ca181467e8d7b19661c9c1278b5b0442059443290a516511aae03284451026218c0848d791ad20884353c7271af5088606386170d7104263018d6f1ae21c9c09686a10d71024e11081090126098c134467f80e21112134c6070c0609a465440938442042450c87550eb217ec325845d0c9a0144065846908f6351c6b48c6900d6111440888170efa43ac33f8cd71a5e024c01d83fd083e13b428084e11ab20c540a28d18812731a4116845d0862310c00b80928cff097c240ca9b19f9042633f87550eb217ec325805108d2032c240803b1a9a17bc2ee81090eaa1d642fd864b08d2351c23d8c6900d6014406584810076074c326822d08ba0fc41f684311886082400b87c519fa084c3e68781012519fe0658051090200ec0e98d2f0eb21d542fd864d0c961d5c35386970d8e2a2420f83f70cfe2d3c58286a9167119fe38a867e8d4f1d543ac85fb0c9611a402880cb090234bc6a686a7062a1aaa33fc67f166d1aae06585ef0bba42b434f46a78eaa1d642fd80510196120401d81d30c9a1a6c54487570eaa1aac5a786a716091aae35087570d562c0a38ac6a30d5a2c0a240c7550eb217ec325805109021c543a4823500a21d4c2f285dd08d216045a491e90f6f1d5c3a98b51018e0fc41f687b68e931d5c3a9848116a2031c02883f107da1d243db8d6e8e931c543ab875309022d4406387550eb217ec325805107e20fb42348749175a1ede3128623155a313c59247498ea617942ee869d0b022d243a48ad11ab11d263ab875316a204b435286db160e35c415f8b528903120438ac7550eb217ec325846907da1a6c1ef8693064608846a687570e2a34646bc8cd71ad20bfc5888617161d1c561f683df06461c543018ccc8e2b1d5c38a8d0b1a9634fc17f86db16211c562f785dd0e2a12842448b3c8e6301e41bd822a89032bd411084810d2e1c9c53947158c0635ba240c0510196120438a803908421d543ac85fb0c9635342f785dd0f6d120611080510eb21d5c3aa880b0a52147c2408b11161e2c4c32b87491616103c3988b089017014401c87550eb217ec3258d4d019617bc2ee84210f6f11a4250448184421d543ac85fb0c9601442f285dd0a52147c24087b70e4e1d242348d4b0b02157c5a347b799be35f417f8d208e9308843aa87590bf6192c3ab85e50bba1c9c37784690b0235bc5a2861716851cc63118d708e2f019c04947158d8e147c34f468180ce2b7233fc6a5160112066af87271ac1105e1f883ed07ce0f7c180c26704c6457217dc375045509a63e28cf28443353411088851a8508866a68c1b00a2032c3ab87530e9217942ee843d04420bd46978cd304d21a5c34d8d751aee35cc17d869d0b0235542af8301082e031c0968b4918160a3438a86db0e1e218434044178d661d5c3aa8c090de22e5c15f86ab16b109a666982f50eae1d4c4ed85290da5088621e80511a9a1d643ab85e50bba088435782350d261a5c6aa8d770b0234546b9855f082e120433f83b90e2e1bc413491d5180616dc25d873122751c5e1dc86af0eb21d545b68c050d8e12ec5fa880b0b6e21548be913a8cff03843ab8753025a302c35286a321de0ad2240cd4d00a2088411a8d550d2635dc2af85e5087a17742c087590eaa17ec326864b0ea6120455e8a46890301443aa87590bf6192c326843d0442353411a8d550d2635dc2af84810d2e34546b985e50bba16043ab8269157a290a240c5e5046a177434985810eaa2af4522426981c209a220bc0e10eae1d543a98b49168a2d1c134c6f121e5088621e8d4d18361d643aa85fb0c9a192c02880cb0eae1d4c3a485ef0bba) (ReplayFast.packedGroup 6 0x2a0630487330d9d29de09082f5023929d62bc845894e71a6c1634a6f8ece06fa361c6c317d92976290869509cd29661a586ea948f039c3d14a4587520c9c8cb4a438b2e023451fc1630ee21c6a517c3330d4a1b7a514c5c907921b2c3a14a2388d234da50cc551069a04f2503c5410a9e0472502c0390a521082501c5510dd5280609c843900b927ee349914293eb11ec1fd49df80ea089c1df822893b7166c2d084e8910b02a405282a301b101460288ca090cb01445c7485580a22f522b3c0510acd20660288b3a901f014440747d180a21f4240bc05123391fe602891a28fdb01443f647e580a246a22f9c051231d0fd602885f285e301441fa42ef85e20f8417744058a0e10123e4c691053e1f1611d82268f8700b420447b78aaa11fc22d47918f661f92108cb6304211e360c891e08ec70eec397475985ea140456f47578d2602623aad17d0e5d1d4e27f83fe8e9315f40aa473182921c3238ec0af015a185a36bc5fd0bfe1ae6385814f0e191a1e31d837b045119e6204861d90fe19fa30cc4f907fd17be31d87308bcb14a419145dd80f2056a2acc315022d12be03a80a6890300ec0ea444d80e6059c05443f1a1d6136a1f6c06d01750f9e0b3810087bf01ec2bd845884d32efc05e423580fa08a210dc07d0455070e21181b1890a00b488f91da82ff00ec20f40cb847a06ba063c03303ea018204cc19122d9024e0bf838d011a460a028c88514ee014404c8a9e80a301440d880930eb21d5c1f883ed0f8a1fe410086210c3a18645754051818e032c0d8809919e61fe4666802b0f8a0fc41f68201195201bc315847f00a209543ac875523a6193422e8abd0386204c84c81bd185a00d42574099836218ac06380cb08fe014412a87590eaa474c04c864c843301c4893867e8363031c2f780cb110a1774250410383c206f2065c093084601440658749020610720a8c20100bd042e0fa81ae818f01441f883df0216054204cc22d08ba185a049c09300a21d643aa8d69018e0264318821b0c9902660498d69018e221469f87590eaa0fc41f38cf30d0e0864315874923a60264326847f08ba318412981b123b5086610c805082a31e343b140c7910a024c69f805104aa1d643aa81510216031c67982350c56474c326845d08f608b433f8c61217e427211ac10b04330fc41ef827e82a305441058268838722142228d3e8363024c028825501961d643ab87550ea6204c40d88490eda4274116864d035e17ec315862d038635946b886d1178a35ba0a8c0510f9229bc00a40c7910a11fc3a4921c8127180c0a884810c62221406382350126042c3e283f107da35ec10c81b10899120638e8150846b042c11a85e50bba1b5c2c04151910a2a14063848102a21ae43c8805104aa0fc41ef87b70cf21f0c2ac844d1017070c13c455985ea3414038855901c229646b047c38d721e4406587590eae1d543a986d10da61a54280864b08ba2bbc3018d5919fa03845864679818e12040a886b90f220ab430186788f6f031c24081510d721e4444285e50bba29642c046b9855a032c3ab87550ea60f9c1ef835106fa1a4c38586cf0da215542be850105ea475489141518902031c06583e707be054435c837d0f33064c897478180e244a235cc379152d0546063805107e20f7c0a8827b0f322a5a0a8c0c709021e443c08151110a01443ab87530bca17743a487b70d0e08d40e187990b02343c3698d0b0abe103c35c47b78e921e3644285ef0bba12723c0cd210f321a1a0a8c791110a032c3ab87530bca177422681510b01120602883f107be18ac13f441381c243c2063c413018e1e04316860309011e06038820b0c5a014412a87590eaa0fc41ef864d0c9608b422e82130f9a42f433f847f0ec71d2413f40c78826031c02882550eb21d543b1862b0e9211fc90c864b045a11743c08d050c2f01c430b4763818e1d8c68287818f8a181465b476380a20fc41ef820b04fd1d2606587590ea634ea38ac37b1071104e4428a84825b076461a40c787ce0f7c376812d0826082c063835106fa1c541058a6f00a209541f883df00e2085c30187cd217a1d243b191d304fd1d8e065845d0c824314300855f0d3a35623a4c7590eaa194c326845d07ee17ec86285550abe13a46ac4715910a29da363c62b0c01031e30180c68c2f2ffc22240c7910a014412a80cb0eb21d543a98d471af201c406387271ae618ac33891d308fe1174222864d103608b45da40c7818e185c10586ed110a01443ab87530bca17741f883df17421b1c1ae858104f2180c5ad8d1903861bbe34e82c8889b1bbc22640998eb21d5432680990c951a1e02883f107be09e2209c12d00a21c540c8810b0c62486410d8413002a1a1c081444d889a2e0c574471d8c6201443ac8755190d1bbe3ac87570eaa1c745c186ef17362e7c3128ac08e3b1d545ca871d0c4a2b9c3788aba8e3b1d5c3aa8c090de22e5a38ac60319f91b1e3ab875318162e0c5d0421980a21d643aa86310e2a193410c86c68e2b1bb4442805101961d643aa85e50bba064431886010c9a086435c858109c60ff2363cb830eaa1d4c36346b98eaa1d4c5bc8bbb0de22ee2096c6030c0a35e40968cb30f8a33f2096c6030d721c54028825500e2449c0964715910a351a363cb810dde2dfa35cc7570eaa1d4c35c861717821bc45e146b98eb2))))) (q (q (q (ReplayFast.packedGroup 6 0xb460e4d158c6e3452690c6331a4129d631c8a7495031a4c54050ef805e06f22eec3750bb931ee3068c7a85f701e417d47e18b2e1f82865c63d219542de01b90b681430e8405050e98a9235323bbc0390eed2cf63098b3c99fb0f3c67e417f8c2605fa573c07915cd29662a68a58a1c30d3450146c38a861b0a343c0790d0d086e31e821a9a4b153c69250df8d3a0b1a86cc5550a0213aa86bc23f0365435626180d6a19701f422c50c7831e459a861c4bf07f52ad62458ab4a183183401b826f03ad42fe0a58116a177212c3de50b78c220c840eb50b58d2e0c6416250b18a72188c370459d8b3a1c8a857c29904f1325612781ae8eb70dfc193875a90170a6c1e2880a8e130fa41f18c94843f1c2410f837ca15b0ce4370501987020a3c38744b5852e12ec25a4d7d847e08926bdc50716bd2cb63218670963f1c441498693163d2a4e0c2818702ad28e60c58185152628e40568b2c9af318243634d7787de0f7413c860d04fd35d614b86829ae71dc40b14d718e4e1af26b7c62f00ee11bc22c44a5894a111a6b4c48904c6185a6b2cb730e351d8e2de87628fc71f3c3f183029ac320f441985088ee71dcc3ad4bab862e47725c0c46b17022aca3afc48307fa0ffc211845d0ebe2eaa335c3cd0cd60a04308874686cb0d94163436386c60b1a5b4c06d16d1357e1a280f71ab3152c09e4d5584c6198268dc5a3074a03d43f84cb59a360b5465a4d5180c2036259dc63d1675028605085a89a9b0d1c3754d4b8546036a6a3c46908b1350e07091ce9a7f00bc3b54d3b8052103269bc41f097e108269ac3a30532094a134c269042d34be22c84bd08b52a861278c6508f6193c55086508d4f10c43534d2b804a344e2448c82846b0dd411a4cfd8ba21d0a666c59b07fa13145ca4c5f858e0cec1644aef877a06cc5779094950f12f434c89db0d322f8454384e8960713d428884e4889f288c2e08458800f01942f38187030a177c58184d1000e160467e8ccd06f6054a1f8d10d0811001e62f8b030aaa113c23f8d1309da112c005800707f6108c20483f11005344e8c6844e98bf344c695806518be00ec8c84d2b889e112c6954d13889e112c689818b030e01940528c5e9a27113c22580651a56344c57385e587d606141ee81890072045c2f281189a57062c0c380650149348639991ca889f0194227846908ad346617a811a9a2b18341398674889f062c0c380650c7a113c0528d1380ce01b462a4d0f822e046c01c852a9a1706140c480370642045a62fc06718b12c0e67e8b0300ce317a682c42300b933f665b8b0298bf0fac1f283ef07ba15ec62f4cf38316061c0514b039606337e037806d19cd2c0e0c5806f00ce316c23d8b0299af062c0c380a499a7064c5e54ccd99a633323bbc18503121dda669c07100d2316a666cc5500d6339a65bc18b030e1e7a3d0c23702e61eb43d04cb382521e2c0e24ca583ce3292655c0dd169932a65fb82b89943062c0c481d90082018c60f47038e061d1264ac2bb05d1323e19f81d4990f0d0c19d81d498d317ec1cd839f0ca1319612781b28b3f054c2cf87f094af016c03084cd14ad3186016848517e1313e19d90949887018402d8541099a0fd261fc29709761a1261dc5410a5530d619e91ac985b00c408f4c1d805600946e54c1b88d60fea605c5470a7e107a604c5d70bc61282602c24d048e0bc2122c24504960bc2601c3c90b921b2c3a34bff885e107a5fac39f0fe52e0e2078b8307f616841fe4bed969630743484667853e199c5a58a9a97d72d2c34884cf00bd2f96308916e97bb1de40264bd9806e0c6c0eb4bd589da03f25e3c0d303e22f0e15181ae9783183401981f5021626ac58e909504ee277c0284bbd899a03625ddc5c109452ee6400840893bf00cc06383452129031e02d880d018d08f611e84890916401a11ed019090a4032065c23d044e08a44ef80ca976b15345d6c54907f92e8631e83c5077a086a5cfc3cd163d2e6e2e68b9787921d0a5cac5bf07ea2e3e2a08ae097071f442e383fd0a7e0fd25c0c3ff08b20fec2a385c10b3212fc1fa4b598c7a2cec3ff841d08422c262df8b08969f08fc32840cb847a032c5a78b5903652dfe2af8bd896f301e41144b5987262d625b6c637044d2d6e305867496b30a6c17845a98b521fc25a9c5a50fe12d460d98343035d07f60fe9094969f08f4065834303652a6e01d8a9a9697132c3484b49873e2a5a5a3c1f5168b06bc1cd9094968714a408e4b3d8076108259dc07d08ad2ce62af84dc966f12f42504b298da21b642a186ea964b17343a24b1f8b9a34d2589c349022d2c4601981f903a12c3e3098d2e961b09ac15482a503a6003c1134b098a82203a583c48908912136434884c95eb184c01d81d315ea08aa582c3211e912c0e12184ae9603119c21783f495f701f431e86130076086c0e98af5844e0ef4577c33d15d12bae2e785d10cf508d631e823495d30a841ca82f095bb062c0c4803315b915660c281890ab12b9e0c2818706ea054a56ec1f500b52b460c3818922a928163078a04958301b43b54abd830a061c0a94abb992a18146884ab7830e062407e4aad8d3a139a550c39f0c862a7e3f983fe8b4f1934327839f0b4e1c8a333c4c10cce0a7c3484a9b8c26107254bc5f50ca21934545c4c70d212a260188bca950f14fc542c5c707e9) (ReplayFast.packedGroup 6 0x1a74274529d984a4a725a7c631169d4ad603e863d044d297652e8521063242d46168d5f02354aa6182803722a24ad49544b378b822cda95dc813257321245e252b788fe288a95ac30725670d1408b52b1878e0b22420c6a510810cbe1bf832ea55f1a7416252ad899e1a42955c69705914aa62fb82c4865f0cbc3e752a7806e0c540e852a58d2e452a14fc3c5053e0bc239cc60b09321ce2951c0390a2a04f408b52a18c9e192c3f9c3a30fe54a7e2fb85f508b213a427585a1253b14fc54251458c664512846c42721194a6e2cc853f0b7e0fd294cc4c308394a2694483fca52f059c0525295878e0c8a949c551069a1ba2948c18f031a3c5c3028f8aa51f0df41e08154a51b2c2423387d108b54a2e2e48712a5130ffc58484e8a50f17041fa528592c225942018968a507054c2e281589f5f09741318fae9553063c554528180ce490293bc29924ed3f2e12e82671f952a9e1338aa6a4ff451c55352278f821f7491381c0a4fb183c7ba527b80ce3902063c033018d48de03d923694f301bc53c51a3805a468a25ac7510969452e0c8914aa49b18bc92649ab806626aa8acc03522b115e631c857893bf0fa44ef4ccd999a0ffa89dc0312275485631c9214a3ef03748fb51838c1a460a89ac18f2269461631d9184889f18bc22751e580f647928d4c07b2351090603c8240a1f7183c87d4559806e156293cc189030e03f4638527782b649d61e58280a4e71d7484c8ba6a4e3059c0a9526f868a0baa936c0bd0aaa0d44934526b8aaa056a934c17102b5499e2ba845aa4cb09cc30681d297cb063c5f2426d84da0bc2065c0750195498e0c69162a4c30bfc5d3525f8c0e3f3292ec121023543764018807219e447463790dd2201496e01784d9220a102a8f2c63923c946a631c91a89cf740748518e7aa4b318443ab52578a0e1f6426c8825105a42643ef90dd18dd495615c90dd85960abc84a885b83b243923ecc50721ba4402108c85b05960adc3eb87d92132429410881bc90b742540d981d9045a216c0de52538f821aaa120c63104820da41145251854e0362927c5c90e8148de3179236a49b090c41c8d6f08de1bfc328524b867a0c8a924c3cf0e8d491e030805d054e0802922c45d248708b432752418ece436a91fc2ff21b548f60158ac08dfb1bf43284b15804e2c5291dc23f035d47a630791e8a473098c10b5237891a124c1fa846d0ad2116243bc0bf10ed32a6038835d195120c62af835d0f01142e418850aa46b01c4224520780560d740369206a4670bb486b52318abe34ae0378d2aa45f169c0d9522d8f8206fa915c5c90e891ea631987a8a34b01b48d249ab95ba26aa57ac2730c6e2bd2914c4f1111d45be31c916ea44f0ae412a8351043548960b68884a43b11fc502521b84be084c5b181bca27f1a6c89f49ab968e26ac0fa810b03aa425414c83c5190e0bc290ccc8700a1485e1e18746a42b18ec3198fe2a41f08b4111520d85ae3d528f6c1e1005647b28d2c02b234919be1e6866f164944ee185913aa40f4484892520586a20ae2900c267017947ee1c982ec981f105c6078838a3ef0b5c15a51f184aa47be17a8b0e88531b848fd842888fb11d423e51ed8ece1aaa8f5c25d020547a62918499084147962bf8458a34b1da48d24c0f86a2303a8f1c3c504f143c687881c08a27144c20f51e183ce06f28efc4ef09b547661a086ea94f3121453c51d786ba085a88fd11f0889475640d8ceaa3a71ccc389487b90f61c6a8e4c05b101a018252ac2d31c7107b652a81ed23f221828e3c2d505a63b5243dc87b106a158a8dec0670ed146e613990b6a36f479c0df51b5a22602e28a7c02d229e10228d6c255037946a62bf845aa34b1f345b451a384c6322e2458c8aa33b15542095107a20e13628ccc55523a9465e283840aa323076402d518f83a6075c19e8208a31b3d0c0f38f18a30b0ddc114518384e6075a8c0c507081911f623e83f4a2ff140459e517b884611fc54d5179854a0aac0534b3f81462cfc054517385d60e7407e5165873a0e6c8b283e3073a0e6c06c80a2a2e30e4c175516d878a1bba8b5c31923b9437686e84d8a2cf0f140284a4b94961c328b2c0a90992028a8afc3bd05e14566219805ca2ab0ef41df8b0ea2a700dc0978131021a07540eb829b04112a1622d8d2f1509454601b830b162607528a4c3bf03ad4516399870aa28700cc89dc1f903a944d60198bcaa25f06240c380faa25b0a7406c5129872a02aa893c3cd0e89448e24e85c10b8e0812128c25104920bc288cc54500c1445e39986d0a22b0c541625111862e0b12612c5990b421162543cc25159929d628884e68f6f10343db84dc8af315e453a8a8708b543fe2aa8204a1fb0dd416350fb8a5243ce01c841ea1e30d4412a822aa1870a7c13c50ad9052136a443c06f110d031e0fa80c6896b060c25a4c6180de3182134c06d04d1024e2ca809290ab01cc42a475b87521d6a80cc18320312e0603b8b8093bf07d44ef4bc7978e2f0656e8bc0948b0dfc5224b01885a2c0257acaf5161d2d860378b60989f12f4861421f872a087a523c33d189d113e234844e944301c45104717802e1c5a4fdc63313f5290e1988a46871f0e3c5214afb95f62c3a3c4c74d0f1135f63188d7c9aeb14f485644bb897635d26a3c62f1a8d081634e84ea840708141f48202983b)) (q (ReplayFast.packedGroup 6 0x2bf65108cc2957b0de42be8a9294bf185c107822d14bd2ad612e8cf494bf003c03281850312046452f8501198632e46688cbf108e0c0457e4a999532348c2448d2c953312142458d4094bf06140c4811702320bd42808a2119ea2ad46714a2196d220fe84d8ba68937185c00781850312045c0c28cd70c2e1a7453e800f0312046428082f5107e185c032800f041e335c0c6822d17961904510849b14be076484a82bb15262a5626f83fe94bf44340e5449b8bbe17c424d8cc3197232146684a218bbe17c424d8ce31a46321469649ff94e6340a41fc69d13fd1ed601781850312429c84c840d2126140468c46178f6a185c661825d19be08b410987b50c2e330c12e820f1a461f1c84c90ef03b220fc5aa8c36907f062c0c48b748f6b083c2f88cd7031a17b441f8617045a1ed42aa8a2106a22af251ec55502a920fe22e883e8f6b06140c381548e3706140c38a67015a297a30bc20f0bbe17c424e83dd215e185c66b83eb07ca0fbc673915d19c62c2c3da8ce3090a096c132818d0bda17c438d883fa1f20fea38dccef0c56061c0c589ed182e17b42ef83eb030a05ec1ee86490c8e28f433b86750722165c30487430dd233fc376816f0e361b7466447b59616121432a85df030a061c1ee8189107e02b452f8c6318aa18ac0438a910c92191c54c86770cea1ed454a4c638316061c0c48c62961712140c581870312294c50d8b0b18c7029422e81b10846010c6178b2780620172585c18b1436061c53386550bbe0f7462a862b010e2c9c3248647166619dc33a8b2f0f6b0e442cb860909761d0c42b86ed1ac9185e1078cd70bbe0fac0c5818707ca17c41f783dd0312126c13d824f0c2e339c67a915d19c63154244826714ce286c0608087185e1ed468281b08c2f335c12785df0be2083c24d8cdf07de0f7413d822d0316061c5858617190a34b46688c63090a09746504c858c2e12246424ca194ce021c50d4c8587de0f7413d818b030e0624180821314ce294c50d87c7010e429c84c8c5118b243bc65084230f852c2e2ef85f10936062c62d8d231986350424582671436030461b8031243d185e30b8d691a591ed61f783dd04f6177c2f8849b07d6062c1f2818919ce33d48ae8ce30912099c0d8803114a6286c0218c2e8583182c89f420f8bca083c66b83dd19be42bc1608cc319a2182c1ee8ad107ca0fbc1f58c73031a177c3158a7d227e1e6434e874319ba331c66a87b501be13bc23f8b7e8583179466b8ad1041e08b40c2818900721ddc08b8abf058233d46428d5318c6037c00e91a4858306342ef85e70c1644fc53e858105822a4a53ec62b197528565858a15015e29f26a7cd570c06353a98cc2072129340e2ef83e50bce0f741be858115252d560f38d3c94e706140c383e507ba1d245aa420f8bbe17c432a84a1140a083a4ffccbb19ad083e18085df0be219542508cdf07de0f7413d822d030a062401c8777022e179417a9319023214045398351263627fc1bc820f21b6330c663855f19b9083e3de87bf214a21a41078cff1ae2340a98dc5df0bce0de42c04a738bbe179c5498a730b014c6617a830119be335c116818b031206ac02d931904261f1c3e69099217a0aec86d8a9319861554583430187d60f941f783dd06014c662ef85f10caa12841f783dd04f60fac1f28ce7185e4574244826714714c5e2f685f1087528e60c5818914a6286c0208aa293ff062c0c289ff14710426084821299af4c5c1f783e504a601cc66b531787de0f9423d825293fb063c4fe5315891610328a2c2cb225d29fe349914493ef062c0c289f6945b097487749f794fe28b450b80b513ed28b60c5818514594c4e2aa835115254c466a98d6919d1311e2f685df030a17c442a4617890a35a430b825d19a11c1e38385ed0bbe06140c38189006e431c3a48d0b188d4c3e9868b191a3e0fd2986c4fb09fa0fd25a1c039168504ee09d80fea6170a841034a59976a29646a69094a613168427f530783e60b7484a53058bc610ea958c5f703920b125e1d2fb03ae0f2c178406383f62f0c03143c18d3a0f049585303a12a2ba40d953018b86081297fc611062e4bea97ec48b0cc54bee0ea829b03ad4be62a2854b09cd4bde2a2811ea2231a5c88852c7806e4b1a97ac53f0b460fd2979c3d907ae0bca8d5c39f0e451bc62db86f10e5a46ac38c48378062045a3fbc43f0b0e1fdc41b8562a3f347e4447407780ee0052977d2ed25de0052978c5f50c954bbe45b820d11714bb645f8014a5d71fc42d485a507fd4ba61d08252a5cf0a8c12952e5828e0052971c8fd00292dd6018805a8dc72dd437152e180621e3211cc23925bf07ec0d7522d805648b48dec02b23794b6e1d082f105424b6a96ec5a509fd33e623883fa99db33e43018ceca5b70a8c02d52d98c2626aa96bc52119794b5615d8205257a03e4969c11302ad4b461ce87f0a59f01a400e875ca2bf0cec8af518584be06f28b3c62b0d16169a8a0c33b230a459c8a041a383460ada5bdc8632132429c017850705fe2dec610430986120b7c162427784ee2f6252bc031025e295a966c0e1002e46921eac5bb07aa1ecc0b952cb864200dc0ea52c9836606bc16581d9236d4b1e88a83150bee0752962d2af21be42540d9830706222ba2136c27504d94b0e31b860d161a19ca960c037022d4afe15481aea57b) (q (ReplayFast.packedGroup 6 0x2a4c274869906f905160e587770bbe17c42f28189030a003c08c811705ea0ab4290802d13ba10f424e84850a02062c02e807300f20ff40a284df09f22a4c1a889f318463124060870716c127ce28080dd18960ae24eec0650bda177c0c285f107fa137c27c885500f6316c63e8d45003a03745fb91f68eb3121442390b30885190623483fa8bcb0fbc15681cb14e606140c381550af617941f58191002a00dc01881ff0eee177c2f8849d0bda0f740c483fd07f6138c26f811b0646452c14086410c8e1bac4fb8a990eb228f42138cca8eb30fbc1ee82810bbe17c424e8a99147a28e42138a408c8318c411345e587d60f941fe84f92465072e0e58d4e882744f405d41cb839600c401b8023001e28d407083eb030a061c1f7815302aa0d442aa8007082644bc2f28c230c824c646364641a1a2006c5fb45e585ae27ca209c2ad07d6061c1f2818905960bb45ea84128397179451a875913fe06140c48117064206140c4811705ea046428089dd00ca01cc03d807914a2072c93c864118e129461f783dd04f203845288c51198630ac00b8c6094a310042ef85f1093a083c070802f14a2298461b8c1f155f1c6c5b04a6187d60f941f783dd0036005c9648c4c94a303846a187690aaa1f749028a92946b27fc6858cd50bca10042f681850be2062451a843b006220dc08c82f50a02072a51ac5e513fe342c35782ad19aa17b41f5818707ca0fbc0c486eb1ace2afc6208207084e079c5308a51159614f419c86df10ea488451a8129155e038c1764abf831606245934a5f8906447a4ffc5e508020ab42f685df030a06244ff4a5b83be06f24fbc3ef07ba0a044fb4a4184ce358a51ec3eb07de081c61c8c2b187a099c5518b23165d28462458c3c93ff343c2f685df07d606141ee81890a560c8c01b811893bb06140c3815302aa0d448cc464189da451432045e59a9e03840c281870312179407e912f09da0b2c320800f13ba140408d82f5056a1f748768a3d09b527760708185030e136441687df171a0ada320c0e1030a062408b811905ea140490445e58c82353c07082ad030a06244ff82d305ae32bc6988abf00721794633811702322b7400e82f50a0231044ee84d9105a1f7c15c83511526155400380251a8527760c58187031203ac07680c113b927fe6a780e10bda177c0c58185030e17c40c489f31a6200e408b811905ea140415a87dd21da13742aa815510aa219c0328c671882005c5ae49f3830a061c2778759001e054c0aa835123391d660c28189022e1d6408c49e797ee0ada0e5c18b0312016c02e81d90846072a431c01d0ed51c6e0c581850e36218c4f3808d13e602d450749e7831606140c389eb016a279a431c185030e0224057808714b51c6e38380870e351c1e0c58187142202344f6420f90c61c1c66b89ff10c6083c383861119ae290434a8a7c9483218c10787070c22335c681869714f927fe0c689fa893730dc24d8d2290c7083c38383ef07ba09fc85b47db8d26498a383c20f0ab20512320cc810c06322230bc48904c62f1210fc60d14f905160a2820f13fe06140c383dd02a6055410f87068937126c69e414599ae003c10781450c2e2b740c281892582046417a85010fb6190461b8d3d0936348c309877703a634e40d5912f1a8a2b7c63e47db801e06240c281190a02083c96082f519ae2b746178cef0936338c309877703a633a40d5912f19f62b7c63a4641801e06240c28119041e4b0417a8cd7028a185c66f85ed0bbe179c3208d030a56184c31681d3035644bc27f8501045a0ff41ff840f08ba191c5ad931101c22b8c98987da8c83083c66b85ed15ba17c43bb843b07fa13e41fe800f0312061408c92c107d60f9417690950392063427083fb0c821802366cd290c0634c20a2ccdf041e08b40c2818904aa1b340a287c72582218c3bb821319c5218e66b81450fae185c17a880b212a0b2c15a80e11a9d0516007820f030a06248898863028a3524960811905ea14046a28acd1a79051636682550c2e003c66f8cd7041e2b741168185031205146718c2f0eee0464012807319d2140462a80e10182005c34080bb087e350a0a2c25519be08b41098d7707de0f7413f8617001e335c1078185031229044058119028a42541f583e505d9051628087cd21da335c0c3818901fa13b40a28d4f09c229f2520c18503124b02366c00f030a062408c850104aa337c66b820f15ba08b436687c71482084c6734a41805a08b424288471002451c05d8213185e03040398c548d9b429c56e802d108e102c61b84271a79185e66f822d19c2185c12a82130f8e218c0078189030a0464280820f25820bd468e8d17159a344230bcd1d19ae083c56e8c31001e17b41f5818b0bce1ba4688849b1a0e184c3bb81d300e634340d58c57225e030427f8d1718f213bc36d8a40893717b42ef85f10802109c24e843b13ed0d563bd875c841f083c30b800f19ae0fac0c283dd0312045c08c83230a420d5436692631a05083e24d8cd7041e185c00781890316297c02d81ab0bda177c0c28189023242d42954a5f99ae083c24d8ad10bda17c42f384ff17f1126e24d8a5f0c12185c032800f041e08b41f5818507ca0fbc1ee8189022e046417a850115fa339c8ae8ce319fe33bc015848515e21b6c67d4afd95fa288465f8a79108e15544008bd11525) (ReplayFast.packedGroup 6 0x62c0c285f107de0624018883710ce046402d849d0a02202c1008559155e341a181c1cb015627ca180c48504ba44943da87c6839702ac10781b3035e001c5498145030a062418081170576072a180c3eb07de00dc87a416183be3292055c007030a061c03d8154800f02ac2bd84070ab206140c480070a02046c08c8319007205846638cd90a0e32fa0b0c189030a101c0038501023200e4007811b06320bd40558161196e0c0467f850719c50c060c481850a0204640188039001e046c18c82f50ab2061c12e815306a20aec897883f0a0e424c6228c6b191a1f0400b80df237905866748ba70f7a42940c2818716ee054a08ac0c10466283a003c4070ab202ac00385550bda177c0c28189022a0bd408d8d0f022e20dc2948023196e05846638c511856005c1808803100e43ac3b580df16ce49e2180ccbf004605bc98a8cd082c3101c05581890bda177c0c2811505ea343c41b811b0a52045c011869705920d440b08c2f18660c04206816f14210c0640090a5224905862038559015606242f685df030a045417a8d0f106e046c29483ef07ba09e465b818b0be205846718c5904ba0304180843b142d0c060c583ef07ba09e40c489e307d6011c1038a0a82c3101c05581890bda177c0c2811505ea343c08b802302c210345cc848b084e05bc6b14161880e0bd40c485ed0bbe0614687869705920d4405583ef07ba156413c8117196e008c35780070316201c88e8301018205842138cef04ba43bc02389e286032004852912518a9058640091470ffa1de40a280170182012c0268335036e02dc05d85bb076605cc3c88302822b101c2ac80ab030a062408a8319168620dc0b0416f8c6a18243cc41618bda17c421d83ef07ba09e41fd8161089618240b78301156a33420b7c18b030a28520b0c1610f310456055818b030e1e7c1f783dd080e156413c811502dd0b0601191f2822b02ac1f283ef04a6101c5688193022a47cc0078a22822b06242f685df030a101c68780ab0ab2064c2aa847f08a6005441d8023007204541608425174609742058ce8884b062c2f28ce288172e8c884825d01be31d2160c3eb07ca0fbc1ee8cc718e632fc06f910882df06242f685df030a101c68783ef07ba156413c80ab0326062c0c3816f18a20b042258453002a20ec08a8c2b018227bc509808d14650b062ac8193031606142058451002a20ec08a8c2b058203042128a3682df06242f685df030a101c68780ab032605bc8f9440b831606140c3871b13f2102c57b808514c9102e05680b1152105be1f783dd080e156413c80ab031606140c38039006204540b78c55185e0b04060842513de284c51b808d089628ca160c18b030e29a450f808515f105be0c58185030e09745348a83143e2be4057808517463162055c4070ab2001c2aa85ed0bbe06140c385e707de0f740c4820f015616048e291dd001e01cc17a8319023209e4295850102de110c276840b09da15541f5818b07ca0fbc1ee8189058233a426b802b0936209463b909915a206fc64981df10ce30ba160c5550582317426b9103174d0b062aa87590582135a3acc49b144231fc1198ad119390b060c985f107de209c40a90c508ba0b0431686cd8d22193a205c3ef07ba09e46638cb918a2135c41388150815110e2aa8443198e32e4366927888872adc1f783dd04f2126c22146cd81be2fa4571449b800e1554015849b19d2315406f801d239d126e0038555174e1f0485e90ed218a112423f871b18ba037c26e4443800e15541f583e507de0f7463b8c49174e1f0485e840ba18a112423f871a82df34e46738cc3174e1f0487684dd09ae037c2768ab718f902ae0c284070ab21ddc0558d231986339c1f783dd031209e40b785010816045c17a8ba70f8220145cc8423157e126a205c407041e1ddc05583ef07ba156413c8cc319ce09740b784df0a02348c2aa818b030e0624007803119e62adc61b8c5b13ba03044f189eb01d228720b7c18503120464018849a81571ddc10784070ab2001c2aa83eb031606141f285f107de0f740c4816f19c645748918279090a02ac2218759102614048539099023604643e182f5006243946178045008e2792055c18b030e117438d80ab18a90876409881b21321db45d3912503770bd41a886ee82df0fbc1ee84070ab209e410785df07ba061452e8abd0e8617c43bb91230ab215542f683eb0316061c0c481bb02a60d44205811b231620ec17a86cd107e12143c0825d043a336435886e902dd20fe65f8707907e4492366c18b14f232fc2f2cc59186609740608a1e88171ddc0c281870be206242808a79197e00ac892825d0f8e1f3484c81c1217a0bd4862883708ba1c6c4428c58837706143bb85590312003c08c81170a02137c17a83fd07fe108c2aa85ed031617c40c4845d218a204c40d840b087646440dd440b800200242f241bba132429c0dd840b197d179691e8c61197d101e0a281cb9a22180c68b4145828a072c3bb86cc828b072c15683eb031606141f283dd03121c1c018883700b604642908323031e2aa40e48145152601e42f2837d09c2458a0a2c1cb0af6072c0a28707006206240c288370232140415683eb07ba14841918aa915ba15540328423080e27ce64c86051a79101e01684852216101a4eeca7918f91c1e0e581450eee4c5a2f2c3e507ba)))) (q (q (ReplayFast.packedGroup 6 0x244c0cb892e985f245c0238974985716fc0aa4c2980220472612c5cb0a55308e3028dfc983f03ac07388e6982f22d40db88b8980b172c41b4bf786b216f45fb4b75831e064c19e8b7497f3063c0c9924a97ef0d745edc17324521cb25eac5b90b7a272a5e8c6a906661b7a5e1c193031a03cc1744ba9877a33da5ccc01302b52abe009819303220efc5574b95a18619c25acc5ff16b12e3651883fc9707037416991b697030cfc5bac3c906452db60c8818d1e722d9e303900096b70a6c13c4b598a8e15042734b2d8bfe17f42fc8b2d0e152d561c780110bf2107c64b85c7092312441fa4b2f88f60ffa593c011031e064c08c8d01023d2c2e2ff80110bf2146421085c109d52c060ef801b02292bde119801f22424272577c18f031a00f40208203122928fe07680eb116123964eb89c10d5225c243dc193031a0bba410c18d031e080a3d3c9271252188c48d476f936a100c4d0458387320df21c7c5fd1602168c2d08b270ca217f40098b01184a16942d185a10b320e3c2f185d70b0617fc1ca8b0b0c962bdc376870b00fe28fc577876f11ca23c4471843f0b5e0e2c43d476f947e2c042d185a1071e160c1c481630f4e1dbc41088810fc226a44db843f0952117a51fcb010b4a168c2cc838f0b062744475838b147d2c9e0098b010b4a16640ac4af58cca2c92573c1e11da10e3e5808ae70bfa16842d185a50b32237457a8651072a0e3a3fdc18d03220a843fd4b23831a06443fdc39504a51b8e19987fb0d4a1b8a1c7c38f1617004c0c98191251d2c260c78191053209ea1c7cae712c625c41c885830dda0dac1c787e11262220457b876f00fe058a580c47707fd2b9e23b8ae695fb004c0c9819107264a3a57dc01302a526564ca89930d46262a57cc085010e24e2573cae707fd2bde2fe818d0322192c152825295eb004c0ac4aef8cca1282574c5af09521fda573c5e30bae064c0c68a3105dd2b8e0c9818d07c60fa41744433802210ca56fc18d031e080c48888b7128624f40c9893101fe1aa40758a831d6607a47844add9816347a568cdd11c2e0bfc6f94acb866e18943704abf87c60fa41764abd89f228d255dc57d23ba4b5455c42db806e063c34a83210a42047c16d84ea956f17041fa4095801e04bc52b809500b52ad62e0859909e60fd43d091b08ab3046408f854b0ab1297652e85210e3a053c1024aaf82aa0e5c1be4a9980e201a472d4a9386ea0b22548c48925761122542c12f023107e60fb81f905e12a0e5418db51b820b5c6cc4a83950637dc16c8d9e95070b541698daa94f738546de82d51be529ce18b82c894d31a4c31991d294cb171c1fd8a63897a203a530c2f5230d294629f852a948300ac12e8268886717e4219929922b128d651a84e6947b0ffc1fe845d038528e625f84cb1a4126664cc8600800f001c9624a35800e4a22519c007243109b6003826c9463001c9864a1f800e4bd214fc007053d2876003930e942f001c94e4a15800e2a12509c007253d28460039140941f001c94d4a0d800e457a504c007260527fe003928c93f3001c5e149f7800e4b6a23ec00708f927ce0038af493df001c91b40cb800e032a2bcc0070af10946003825093d7001c5c04245800e09124f4c0071809278e0038c4293c3001c58449dd800e33324edc00715dd22160038b8290cb001c5744855800e2e5241fc007160120660038b58902f001c57d4051800e0142407c00710c9159e00385668fdb001c40c47d1800e203a3dac0070fa11e8600388168f3f001c8dd4799800e1fb22f9c0070be50fd600383f485e3001c1784791885a118c1fd4777800e124c24a83f50b46192c3acc651054a2d2a252c55f09491c968ee869b06f20bd439287128e3b0c6495543b58e960ed40e2471b813e352a2f8c247257d17b642590a50916098c6aa82130cfa490a2f3c06f090a17960168b6e8bbf141c5b0458b8232156619f813c89373f043018fb88823001c218851f0836107c2fb841107fa427c4ed84bd09e64a1a229c62d17c9114623483fe8887183c367441188220fea212c48523b5102e007805c880f11a4317864a87df28c416443eb86a2279a1f2c6971af10d5631a835487bb1da4854435580f6115a181c62b22990b060c882c0860349fc3b0420f8042473a0e5c62f0ca1062e26d840909da2f6a0c4c27316d9061e1198212830b00b43b4417b8d261b520b0c3550099001e2038ae7000d051623f87c2824700e45624115805e1d9c87740ab80622b12003c145000e04540558c4718ad02ae00385ed0bbe06142f888550246001c54981850312003c08b82bb225e0bd40328559022a072c1f583e507de0f746288c55189a312401080ab18b21ddc62e80df005649ca055c1150156316c62a800715260d4418041238ab20454055820f000e2a4c1a8812319e631646288c5b06023152091c19323e9045620581cb0156083c00383eb031606140bd818707ca0fbc1ee8189084a09e40ff8115182e45746178c9303be030450689e913c227c45058a090b160e342d9828704ca1e840b98123175104561f781cb07d6102c21281ff07ba09e418180ab041e062c08a8c91185209740608161141504560c58185030e08cc08a8c2b04ba283c53d8a63010e1c7208ac18b022a181412e8cca884b072c0a285591575102e18181cb0156083c0a285df07d6) (q (ReplayFast.packedGroup 6 0x118c23383fd09e60fd428c849308312c2e23185ff161613ac41f880e958f2ebc2458ac70f8533be6b790a30b8211bc3208c4f07fe151c8cd83f499d30a6c0ff83d904f1339e14d827907b2081a671c25f213928ce19d832307ae0baa15dc2bb057a2fba0e7c31106da0b0a0e6c1cd039e28ca240c6130901338603c82278c6208fc91d8229044e06cc5a8829b1871337e17f8b1499bb04fc08380fc99b3182c87391c3085e14941fa4cd7808e0c3436a4cd58cda0fb2668c3fb07fa12f45184ccd87ee04bc43380630992025c06b4c6998d206ca42dc2f510b5332e5ec831b07964b025c5c031171533268b980fe998f0e741754cc38222056a65fc3e307d20baa65dc12f01fa03fc0b4813f05d60cec41b44358a2a10d48794cb989f2342265bc2c9058617ec3cc8228995f0c545874ca5858e317c0284ca18d3601e4508d1dd142243f25dec29d17792f462db8bd08f2b0a2c3ca4c9d85520cf41784c99806247ca64bd26304a5324e1ec83d701ea1fc4544813c9923133402780d88f3706042c880e90f3532363a5837f0dea3062644c34903fd32161b8871307920b220b1c5970722058a195c043065614ec0954c8187ae0f8c13f4c7f879a1d0a63ec4f707fd31e63258d350c9d31de01381df05fe2e0a639c2ff169931c621886a70a4a203a432c3bd10c931ae33f80712199316e1548b4a8a9315243754bd18d621cb229bc53717a1134e26985ad1ac1316626283f48e37132438d4c4d872e44a2259c4b30d051fe625e87f89893075c1e583d7190e075408b811f0a8a312417981f502793126171915298730e4c1df82f0985f06cc84a82c3256245244324c298076184c0e98481212a06bc519c3c5146527ce03c89f2984f288c6a387a10c81305e27983f4963f18f48d485ef0afe0dec58f4ba5801e115c3d084589563120c12f87808dcf01c45d245eb8a0e2ac2111c3e307ae08a4111863705010d0624582670825011e1a085f90bfe011c2f585d90b9a171c36c86e695df153425f83f48bd7011c1c78bb5189e0fd21a6cc39189a2242023c38f00220d041a680470bd60fd42a1811c8bd70d041a685ea947328e40f0907f05aa409251ccfbb05aa3e5a39fc5fd0bf21cfc33849b98c0637024d8c94d136619644dc49858bfa004c22d81931362312411e478b8022004c97745eb80220d2e08b85cb023904962918420808f17ac1a3834d024a1e2c45d8aef008e22742668960824b261462c834d068e0d2c3f18125211e22e24c2c34d068e0d2c3f18125068217a4008818f0bfa06442fc83e907b2133426588b904f619c437386bf023922e644e8965016225123f1c01100b61334030478b8f161f8c266834d06820d2c2f582d10bd200440c78013032606340c883e107b21b9c6288a39055e0df4450804125d91f8e3c5834d06820d2c2f582d10bd2063c0c9818d07c20f643738c51055e064c0c887e3008e30e44c284cf1a420df23f1c0110026064c0c888c125da01141be8891099e34823c5c34d06820d2c2f582d1031e06340c883e907b209ec0f183b50f161f8c60b88b91182196c02288cd099e224260bc0471872252c267865b133d1f8e462804713351e2e0c89291031a063c1da84cd04c61b9645c804111350ed67d981e91e450b4645e8c2f0082133444f41e3982e06dc02380411296133444d412580220d041a6811d0bd20b442f58341024a078a168c6bf0dcd078e4c1818f031a30cc37281b7211e256a092c18d03262a0c07185e90bd6063c2fe819106820d3419283e907b21b9c53d8c330dca07840f18c271b8236cc16881250fc631b48e54125831e064432a827b04be22e44a383b50f160492372cdd505aa36c22f5c5eb0dca1b9a3f1cdbf18e637d2372c341069a150c61445eb8fc60d1c1a58915069a22d40088193031a06441a0832507c20fa437285eb18b6130c25f84c1097a129c02d88971236249c62e8a830a760a5c12980e300fe44e22f5c6e506960e3c0088013032606441a683e107b231c42f58061099a0fd463586e5071e31c41a68011069617ac03084cd07ea0d042ff85f90a4e1b622f5cc710dca1f8c1a3834b122a0e3c0c9818d06820d341f48a83185203ec63a83f501b6148c04e85ea98eb132426683fa98e70b5470d4c7186961b941c78341069a0fa41ec8c290d7e31d463385cb07ea31b626384cb07f5319e00881168fc70d2c1a688b503020d1c48a8341122e0c941f083e907b231b4633891f18e21abc63984cd098a132c44b891d124e0a5c3a88c750d7e248c29a8c7712320abc1d4837f0fc531de0c9819106fa1c143768ae9124931d644b891f031e17f40c891cb04f602c44894c73916a246c0218c59112d31c65da86e698db2ed4373834d06820d2c5da838f07ea00f445a83e107d20f6463685230876246c02180d9112d31b61c783f50bfe004c0c981910bf21b64635c7350b8617448e84c67898612fc44b8c638086246a62ec5fd0c9d316e1c7801107ea173c08b4c5989920fea62bc99b099a229a62ac1e705fe3dd2628d18d03be07a47ca4c4d808a2302625cea303ce3aba624c97d12d60abc4c74c4783c236e2619c193031a30ca622c6051be52b460c7819315a1310e0f08d9a986730cc6da4c418aee1c4261ec91f1236100c4914c398082011c4514c378b921c2a619c18f032637240f08df29863) (ReplayFast.packedGroup 6 0x17f405a80ad135e142445446ff8aaa42e2284c4c307ea17048a4435f8686447a158c011023e280c15883b90dda063c0c9801102320cfc19183d7074e310c5ea801317b605cc0a989970f5e2f0c3f4897306fe0d7a158ca0300222ea415842b9802217e437f42b1940617fc28484e70dda0ee4158888905710ac6008801301ba03847828bdb02a6265c08c82b101e625ca15cca03031a1eb415c8f630dbf181c83542b9940614242fe85ff0e261b7c009818d00e220cc5b6815317a21f043ee82b5057232d47e78eb523ee3dfa7e7c18d059617f42ff8713002217e407f91a5041a424c7ab86ff883e153c37f4cb580e22f443ee82b505a60b5478881671d3e2f8611991a497a300ac3b44b6d9406063c0c68f270c0e3efa419c577002606340a98b6d17a23ad40b38e51002e20ca5e8c18d003220ce4198dc296db007c00d802116da059c4198dac96db3654419c3ff07fa10e43e847ad8bfa17fc2bf87128dbf280c5b645098022047c2fe85ff17a21c4c2aa888909da0ee45018011031e064c3768b2702320cfc2a583230dd20e9c5ea817d031e06345ed81731396256c4cb89d90f5e1ec43d6874f0a661fa443788330a12038426d882d0fbe0ad41bf83330f9e0d8436f825705aa3c9a5e8ca0322792ade07a8154911f159c5f0488980220bd408f46ff871e00442fc8d37156e10821dcc6ff1206243c3a589050b6e280c2ff8011031e004c2fe8193032217e43768b27023e046447b82f5067e152c1dc8c430e1a1c4c97186e90aaa242c358853317a22224447886f1066142465a8f9b1f9e097c106902f11ea19143394cb5831e064c0c6819101c2136c41687df056a0ccc1bf86df196a0b543878f2704ae3ce237fca030bfe00442fe91410dfe45265d48712a28b004408f5141940617fc2fe913d0e19310e0c78193188544f60088ba9831e064c8988ba9023d44c600881188dff2414487801100261bb437f92e3075e44c448586b117a22224437853711f204641cf91398326063493751318022280c9498118a25f428c1fa512d81ea13fa895c18f031a0802894c8f701622252891c15d02a5280e2fc91890022011c5015121920a240447f87f58a62100c255850b8a161fd25edcbd507762f6a4d8c9b1042b085432e865b13a9447e0c9818d22e1280e5018118a2171be45cc51038dee1be40ad50f98ea21d3c4e950f5879a0efc3864c4b8b92485a4f8c17d030627c215dc2bb17de310e1de832280a30efc0284a6b988629ac62550ef854a1a42868c59b0b7e0fd2866c7ed0e1942d6302903e9aeb15dc1fa41299aea14f49118128a16713e434e8a34a15715c41fa50a988720ff42a5805c994b01e41ba82fb194a08a2381c03903260c6434b871d0c1e1c0c30050a388d2467c320444f88d2288c2278ce294ab0ab452a82d705aa389a84ec6c1172d1f1e509826325721f1a84dc69509d5338e1ff83fb097e28c20f6c62703d93346005800904be42ac8c24c4986ea0b0a5e4c25d16d200ac8954bb98076184c0e94b25862a4bec62482f082f72814294860f02f62c943694b5da30a426c67141bf85fe06fa246c493091a28c4668883f07fd17b6245802d00ca18bc3208469084617b45dc440b825e102a538c6951af12806283910883ef00cc21c8a010272035c0fb806094db006c5ae4a6b83be07a475f47899ed60b5c7a0459782ba055a2cac485106103b635680ed0f1116462ca85970b1e164453645978b2a29ac2cb8bc88b2b16342c9859514e1396e1b5870c9a930e7c6a44e1b92ca23e405a894481d3011c37540e781ce03a44b34d778242319a6b3c2a90401310e6d38c431b3130663a58c189acb077c0f08de29ac7355c1da8dd29aaf077c0f08e129aa73abc3018eb29a9f3ab478182d51dbd29567278a551cf11d563a583af0eaa0cba6a4c34705d534f601b869d062a34f41624d4588e20fd268bcd171bcd0fc622e83f09a8700746c24d4188c60fd269ecc390ddd106655e84190bfe47ca69cc6d50da20f0c9154c39a5f6075c6438c389a6b13dc1fa47098e122832092c60f024934ce28b852707e934c60108d9c882300d42084c3b89f20ff241bc12f106d0c263f7812f0612301461d83fc9a5b456c01b831505c630ba694c54b07e9126608e8a190da9124624c849093ff05fc4ff8a9a9a4705fc5328a9a98e313f407f4867807231c400a886708622f2c69984c90ee931c62fc843318e12e0e0ef802717053486261912c89b3141c26c4d1d858a0b1c1a882f50e0d346617190b49a2f180c6f14d118bee075484a81d3039a06ba686c2e3058e276c162451d800a000c1ae851c9a1720ac06c8d078992193a682c07302b5340e1ed830f040d340682a8603209533fe16e80508fa717a43e94cfb900a42f44434b0780de2c1a67ac067004a03048da875c85bf0c1c16f82c299e705c4280811e86131a5c18480332222184418b92ff059230e40eb47038bf6183c21086d90b9a0f0c3348702948b0dfc1578a4516931fa41af4a4385e227a45a481b28f8b18c43e24a0d872628321c4c0e70712290c90182369617171c4074a7587ae0f8c13c4a1380da48e23e1c4850f8527fe2e38cd08833003c27c91310bf6116420c83fc89eb13d453a451982b605541cb85a888330fdc27484e50bf627fa20ac07b0af6284c58591f308320fdc20a84e48833))) (q (ReplayFast.packedGroup 6 0x21bc1c583b9989e19d21c5c533031e064c0c6819104f229d4857829b1266245c56582eb12ba065c7b385071ea10a76299818f03220cb435a8fb71fee1b8412e887323fe30fc342889b050a09e202cd0f90022047432a818f031a25ec4e389c5065a0a74491820304020a84097805900a60a1414d893f15c62674454895112d2188c0c18c3f07620e1c899429d865a271432a84a70bfa17e431282950d0a0a7433a8951097e130c0db899d115207b602281ec853b215c5b9886101920f3c0c7819104f242bc14e893f11520e2c4c683a920310e2e06486ed0df205044e487e111d10cce8ff84ba85630bf43b940af815e44a2144c4c508ad02be05a80af1135095e6bb88b4846f004426784cb00bd03460c7818d1acd03263f48011051217a425380d104ae0e3c2ff818f0bfa064c376811f02320f2419f83230e661b041dc84eb22161c441e882b10e9a08dc48389cf12d605f42dc8533145e0ccc35288750192210c475858f225a26ea11bc5e9094e063c0c8858909e208dc29983d3099a09f445680ad12ad08de0be85890b5a1d341c785d5107a134c3d5886f071628bc4b384ff01c603d446e8391046d0e2e2c4838f137e25bc27f838b01c603d411b88ee89e3242c47c8533071628bc352886c87a714cc29889a087a317a42ed84a713a2275c3a7853307a212f428483d287a324340be838f1352161c26989c109fe338c28483d08773095c008811f031e064c1e48119067e0c8c36087330fd20a2406880130dda1bdc3828cbd0fd613c489183b889e317a42ed87d1097a131c264850909e243e41e98537120622542c78183224114de29b899b015e228a29bc17d0a6e253c4a6858f0fe914de05a80ad114d0f4e48683d1936e02d44ac43b98e32004408f8119067e129c1dc890d138223c44eb89a902fa16e42c682b90e9e20f44b8886f0a6d0ee638c8011023e046419f8833077216e4278890b11aa130425f82b9121223fc47c86230dc50ee6008811f02320cfc2538013077220cc1e8817d07a6242c48188f9145e1a8c43647198a6614bc4df44f18b7216d448043d18e9a20cc2ea883d108613c4437888107a2242c51788f887a305cc1e883ad132a1c62419c58f0b26268a3f5c5e9071e004c89681528fd3095c008818f03261abc08f8b8102311ece2fe84bd0982192a39ac29d04f11c3e008818f031a491a144d14500222e1c12b83c9071e00440c781930646046439a919307e9034612b838f0022063c0c9811f02320f2419f83230e6a03443f483f481a3095c008811f031e064c1e48119067e0c8c39980d105120644948818f031a080c49186599aca36cc0f38f32851324141e4818f03260c8c360850912a2063432c81ff12461c3c39782888e1f4ab4387465992a2196441089230e5f063c0c6825d04c60ed2384c25d04c63eca32cc18f031a080c4a8868f05110ede26383fa8513248c4e3818f138a1894709825f1ba1034612b818f0022047c0c983c902320cfc19187330a122544068825b84b6063c0c9825d04c63e5a12dc19303223f2c94840d184ae004408f83c9031e064c08c833f06461ccc2848951150a1b044e389050dda0344144898d03224a440c9818d04b60bbc4b4425b876e1d3c0be833306fe0d843f3825b0f9d0a264e3818d03221be438489c912d21a948e38f3681a3241412b8011023e0f240c7819302320cfc19187330a1225441db8a850d82271c0c686ed01a2263437c87050e1227244e189690b120e2c3528333051103464828351041a24fc32c82f101a21c3e05688a88cb3004c1d081528a13063c0c8827c8773054c15cc193031a331a158c01307262f0c0aa42898e9a05f40c781910e32220c387828504b20bc453a895084af095c1dc828913960eec5ea8a030bfe00442fe86ed164e047c08c8951067e310c386898d041a05cc49f87b30c8a22344e286590e5d095e1dc828913960eec158825717aa280c00881910dda4a4417f897b02320cfc621898d0a120ae44b44509831e064c0c68a3285730dfc15c43a792b61ac44ab42b982e61fac1b0428b932e1ac44c94289831e280c0c98011023e046419f832307b60e9c6218b2705620ee45ea817d031a4a4c5198755057207fc145874b0d62264c4ab828912510a2e0be899712b62764496874f05130a24145832e85730ac4501801102324a4c08f818f031a064c5198755067e17f42ff8c430e260ae412b8a850a120b6428387898f120b4c16a8eee8f134834754450980222a1408c8135135e159a16cc193031a353c3c48193031a0b4c6a7425785620ee45ea817d140600440c78193031a1bb428488330a0e2c9c08f8119067e310c19183db252628cc5ed8cbd1e82408412b8a851dbe0b643aac9730d6225ba12bc193031e3e4c0c68f4103fe37c412b81df1259095e358899312ae24a44b7825f04ae1d525edc18f1406064c00882b10a1220cc08f8119067e0c8c2fe85ff18860f6c94987130a0e06340c892911f8e3cac97c8567135e2a140ff8ddb03be2db649686b1125126be2ff801109ce15644c1c43719f1222635886b513051ade4ec86b7130120ce28482b1140617fc00885fd164e047c08c833f18861c4c15c883312b61ac494989569067063c0c98f91032209747e147e980221eb2284c0110a121eb68c981188a13280c5938a03077225441c785ff0022) (q (ReplayFast.packedGroup 6 0x161426946e18022316c370805b0dc70aac95646e18a8e20ac62d80ff071e063c0c68b4b07fe0f8c152847b0c861fc456f80ed0fee20ca2dbc0110192210c08e818f01b6064c1e783230d8201041c786d707ea154c51880110192210c08e818f01b6064c1e783230d821ccc8d485f9084206342db86e10e1e080c3f5875b069a1b8c3e847eb81b61c3c02083fb08f60352370c18f01b606346b380110192210c08e818f01b6064c1e783230d820634030882b0fd61b82421c5f900820e3c36b83f510862ed48c440e78d62039c45d4843819201041c786d707ea036c3fa883c90831a444d8483d802204745038a8e8feb063c0c992948daf05dc06440db808203241c780db0dae153c35c46d781b60104064838f151e1ae60bb83f48caf0d3444b8c63116916a6303908481b7004435c86d70cae0104064838f02ee0fd43fa854701fe011c1f083e9031e06341ff843915be11ec06d85a90fee22ec419c91511ba039c53547f7831e06343588a6b1252248444b88d70d52021471c47f58dae01041c780c902ee0fd42a383e107d217fc0c885f9165e325a3d5c193031a3c3c81682d31ef103b645d88c7116203b446846d7808e004408e833b008203240bb83e90cae35440c883d9031e09e41dc85f900c2107c3d586910dae1fac48f89130162225a3f5c0c9032606341a687d10fd20ea407d8a8312de18a44b047e98c860fea3e8c0110bf2107c0c9818d1bfa29ec94246d78082032424e866523ca190c36b47ab80220fa46a8819107b2063c13c80470bf201842fe875b069a1eac33a864109391eae251874713620cda3b9cdbd0edf181c70a475b802201840c9818d116a245448d87a7112e010c53d47298c063efa35cc33b02391ade3028d8e8d6b011c1928929122a235c49587a710811ac651f8c1f118d195e008833d0239010663680408adf360c2b78d808c4b358c19b8f2303ce3dc2020c5e901d2010225dc5ff0bfa192435c408d8976023449c46238bfe17f40a181410e2501662fc85fd0c45010602c85f90bfa0104311cc4f0ce10a264da86251365010606480590bf217fc36780410c4614d41448c4f0a1226c2144c509189e0a22311c18f03260f1c67b42898bf2004469b818f002617f40c88ffd209e3ef412e8951129a100c242894b051241a229ac5350d6e271a2dbc193031a271c4da896f0ede1e2411e404198ea17e42ff80590d9e032400880410a66047229ac88913961acc4bd4533878e2fe2020c0590dda1f8c29984bf0c4601044968897124e248c48f85b70d62195c39483338666222a020c0590fc614cc25f86230bf217fc367818f031a1ad44ea89c51156233435880410a6a370c0f08dd68d6b01643f18533097e188c2fe85f90ce2108c2ff86cf0c4a1dcc29a88d30d6a1d6c4624535808214d23b9c8af1152315c358875b8cae4202311c5fd0bf219c44ec89d3115a233c49489b50082195c19b45338fc6016429986230c4f1b8c4e9862713411b8e3128629133d188e02c87e30a660d3431146b59192234c35888ce8c4717e42ff80590d9e14d60c88de3031e374470b8ad10192064c29a897b078e0c8c847825d12a114d62fc80111a6e37f42838cbd1c1914ce2fc85ff0d9e24b44948897124622d43d3891b0d62010c70b4129867204a21e9c18f031a381c6238dcc866f063c0c68dbf1aae374a02cc6b501920ea41d285fd0026050c6978cbd18da01641e986c121f21ccc35783cf0bf2004469b85e9094e0e3c0c781910dda09f4082828307720bc437182a30c920a841ff84ff01c60cdc3a885351192233c44888cb118614cc3114535a1f206043ad89c7134e273c29a85b50fed1d6e19a81290c4a22ac0588954866f26d446289b3123e0cdc31281288ea324a444b88b5123a249429e86228e3311cc8d946b598da004c2fe84710d6a192a371cc6d08e23172046c4bb011a2362370c8971236245445a804315051ad637b86f902b112ee35a808509751ad6449808911c51a1644f82af1141188e0c18ae8853b229c0c1829c8bab0a0c0c989b312fe26444b682af047914de4938917123224543a8875a89e311d412891b2875317fc2fe83a889772294046caf9011a22620ffc18f031a0a9c02981fe87a717e42ff80590daa17a407443b98bfe17e466b405998da03241e785db249201641f485f9031e17f40c8827907710f460088131023a0cec07f432d8022063c0c6832c8753050c0a08710865b0d2402e820283db25dc4d2898703da258a14ec979136626244b281ed8ea2024e1d48a4480b303242ed92490d1200440c7819301920f3c1918cbd0bd21ba42ed92490bf234dc25381910dda43e402c83c903da25fc4e988ab065a1ad42998183053a2e7c13c90af13660a6c4a085b5124e0f444cf84c5134a2ba404989cd028623b21e8c533080601143148428853b17f42fc83b883db0f242f486e9031e064c19186550bfa06342fc829d130222b41e8867512ae12f425f8c5d134207b449482a1040107b614b81b7065207b21e8c8ad0022063c0c88b9f04f242bc14d892918ba13144d0876f00be189c0228dfc8793063c2fe81910bf2130c39a8674853b17a4374818f0bfa06342fc829d0c4a0f243d3820105360ee21e4c18f0bfa06442fc84bf098a19d41c5d0af0c9d0a760c781930646195425385fd0bf20a7444f8c3f10b2) (ReplayFast.packedGroup 6 0x191c37681490afe2cdc057829c88bf016c32483d38bfe17f4398870a876b01042ff85fd0b7e30da1d4c0c900b60e3c6a2439180b619241c785ff0bfa0a8c2648b2318820fd20bdc041071e17fc2fe84c513c230dc1fa412b831e0634101875b0cae05ea064c18d00b6191c020818f0bd214fc2a185450a82040407380c91a9604aa064c011031a0644387805d07c24b9a02dc191031a016c1528b2325d2028e0218afa80b706440c68043008217fc00985fd0bf21bb43258c790746028c64b82a10192171c2df85c91362055402d8d1b07fd07b60578901114e02b44a6405b8bf217f433a805b0d86319a02dc01100b643e411086e0819306442ff85f9031a17f432583a3192e0fa40518041071e064c06483f5143e150c2a2854103da33243f84333815e134c4a640c98bd206340c981910bfe17e42fe864b0746325c65f82a107d2010c0088c79014601041c786ed02be032402287b513620ccc11089e321c202bc1a7c18f032606344b2828914723dc2199c9b111e6225c496892706661d8a110c18f031a1892022c0110326063402f86eb066e088431384d3128a252c44d804514f50cde008805f031e063419586271ac63dc2195c8f3112e0b46056891282bf010c0099102824f050c05440ed8b22039c07681270f2e44dc40f815f11c2238c23088e6851f0fd42a2828e85632e3c020428f81ae035415389e283c7063c0c887348127150404940a3831a06441d192e68087010402185410b96024e2f4880e8087010c02085cb071e31d41fa40438082041c02180a30126064c0c680f905dd024e04983fc82f7189c3b940a38086024c36b80410b960e3c31183cf0146158c684817b03c62b841fa41e389e20cb41a7417b879e172c2a187510d7e2d5461240a38146024c02085cb03c5028e1d48043812601042e5801300860294051828f0562191c07380fb02f50ac6020838f0a7e11cc1fa428f8026010c05280410b9606e429f847c8373064c0c680fd05dd05ee094817a83071fdc48a417b802201740c7818d02572084535875a8087010c02081298a8603a2021c0110126017436b86ed025605ec4108042810f0bfc0944043802201740c18929122e246c45a889711ae1d3c19c8043097206e404389108373063c0c9838d051e02140668d830562361a043c6450c8e24ac48e859307221f840438d7282f704ac008809300ba17fc2fe85f9069a0b440bd81b90c5223844518087010a26643238936837322b44778087010a269c323894282f70044049805d069a0b44095867d0dae06340c88de31b7a08cc0bd889f11be24cc043864712ed05ee008809300ba17e41a6818f1ba21b5c02085010bfe2b440dc81b70da21ccc1e7833702f6322c6fe412b8022024c02e86d7031e06340c883fb06560d343138c3305a237446f18dbd03ba08cc1e983b5096e04ac42c88cf117a21bc17f90b0876b063c6e886d712ea24dc56881b709761ccc1da894a87a7063c6e886d712fe250456881b709761ccc4aa83b5879e2c22095c53b096e217c910812a8657063c008805d031a080c48b891b116a225c3d389271556217c910832a85a3063c0c6856e83db063c008805d031a17e410180410bfe17f40c981910c96193c3908c97197e03ec3ad8a6b01ce078e67c8a1e81271b5c02085cb071e17fc008818f002617f40c9818d032217e437687b50a820fd426584c5020e1e6c87c81ed08be024c0ac864b0c9e31e437c87fb0cea1b444d889e30dc20cdc6b183b505a2315462840938082041c35881ed08be172c1c7854107ea132c3cd87b5098a1b5c0ba85b7028243e40c185fd0026115c2ff8011031a06442fc86ed0c9e31e464b8675050a0fa4150809313ee1b841e982d10dca078c39792908ac70e3c07f85b70fe1117e1c780410b9615041fa86b1020e13140a180fb0afa1d4a0f6c04100260e3c2e5854107ea13140528623002601042e5838f0a820fd426280a7099617f4325807f0d62129c3da86d70dda1be437b845e812707b414e843f12fa25ac049898e88bf0f3c08381830bfa004c22b85cb031e06442fc90af0cea1d1c29489850baa158c0f6829d087e117a2b1c28d052e226a22fc1ed053a161c2d7845f0ac620d440e479b808e01042a086ea8d6321ec02085cb071e15041fa84c5099617fc00985fd032606340c885f9197e192c327839f252e325a073c6b101ce23723a8c6bf0e8d1b863a8891e8daf044c020465b8f12403c3ce8f3c85b3064c0c682ef1192233c45d88c111a2231435284030f12403a06dc70f104103262fe85f90b0a19ca020c041071e1b5c1fa91930dae032402082d90cb6128c0ba838f07ea036c008818f032604741918bb51501196e020838f0dae0fd400885f917fd060e0c18181112116de1d283a88b0b17fc2fe8645054a433216cc041071e1b5c1fa919305b1134e0c8826704c64a4216cc2d901b6064c02086d7031a0bbc256ca3119910b660c781911086036c0c980c9079e004408e83230e6609f436086af235217e42108cbd00820e3c36b83f50a5a06342db854701fe1b8425682d9135a253c4de823d0cb61eac16a82d71d610b660c7819104fa0b644da88c5129a1aa407587ab04c63b5216cc193031a08f416c878909161eac27782d51d6112b687c896912de22ec4b3896512da0ce40c085b5095a1e6c46e814312d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b40218c6682570ed41cc809e815b0104095810d01fe010429f812b021a03ec0208053015a17fc2fe85f9157a0fec0be86cb07a6190c2388b0b0ce105f6020852b1492171c2df8b2c82570104361838f0022043403083fd0a7e13fc1fd851b07ea1324263812a815b14545aa405380820e3c2ff8011031e17f40c68053024a300c0be83e9067a0cfc0568183076a0f4c38589e307ea03ec507852d0a82039c53586910d69060e056817d07d2014c19f833d00b617f40c186cd00860104008801301ae354404e8390830705f41c780ad07d206440c783d904f6014c02081250086060c32181ed0f6a171c14e83f4830705f41f480ad00b617f436640ad82fa0fa40c8818f07b209ec029833d00821b0c02d80430bfa060c05681970c9e13040f641978c86131425e83a88307010c0be83e9031e010402986c3067a0cfc3f185e91806049402d838f002606341e980fb167e034c3a484ff01ce2b7c535818282fb01040298c030d86016c021838f031e064c0be83db0646149c086851707ea00440c785fd031a1a3c056864f098a017425e82030a120ea20bec05300b601041c785ff002217f40c9818d0bf205f417883bd013e1c343898197038a15f410a8285083a12f4260864e850b278412dc4cb0c9d08562f4831f0a5507161fa8a1f0a8a33220cbc17d071e17f42ff805305e20ef43868713013e0f1402086c300b6010c57d87f10afe065c32792ad2365065e0c7818d13c2190c04e8475040212841d4417d8086004c0be8399074a054a0bec5ff0bfa396a092c0410bfe063c2fe8193031a32fc19d8a33141a0bac365839f0e1902d679a825d1e45014e1c7804100a61ed41fd804100a60e3c3da84bd1615014e0c7819104fa014a056c4cf1a0d014e8d480430022016c020838f0bf207b423e805304b6117c47b894d083a0ecc05685c9076a027c0928399038a05f40cb911f0fda386c1558327042a02d20cbc04304b601041c781ed015a17244ad809f11ee0ecc4a6819307d20c94023880d016a255c03f84890d6639ea029c04308fa07b40098011032606340298351055e054c70d82ef197e0e7489c82eb02ce0d0c8e480d280a7010c23e81ed00b6014c47b894d12920ecc1b58197038a05f405a8325064e447c70d417d925e0e1c0be835f1c35071602d892f050a0a449568954832f010c4a6894903da46a4020838f002206342fc848b0912065c1da80ad083a03247a64197808607b437c86e3136105f649781ed002217f40c9818d071a0e1c46d8e1b05de32fc89c8d0b02ce472205ac04311ee16ec0be8041071e1bb460c895b0b92312c37c87050d7e02b44ac895312ae252c3a68589095614e43ea4053808611f40f691a900b601041c78011031e06340c885f90dda134c1d8846100a6240447a8287016a23cc0db83292522333c7d48f23090a121c1188fa31832107448785c9015902d602d804311ea07b402086ed054e1fb4192804706920d0c48588b31c361d3c0c0853d070e1f3c0e2917d10de0b444878c4b0df21abc517890c80a7134c021847d03da016c0c7818d016a24ec37181970fda011c14482030022014c08b4289831e247c0db82891f65065e26981ed031e064c0c682a7197e247c70d81b7032e3c8a230c8fd016a2622056c541099a0fd204fc0410bfe17f42df928a80b7010c020838f0026016c056809b013e1504266846088fb23ec4bc80b5128d027e02d80ad013e0fea22fc19308bd118661583f488bf08f412d894c866f134c110891f016a23ca195c25d1bc502b60208b8f015905ee31387a682bf252c4ab8629122504263038fd88193181c81d40af80e20422056c0430022063c0c680ad0542080419e8b12815b0324322805b00820e3c0c9818d015a0cac19b83d90dd645a405787b513e902be0218041031e064413e815f136202bc0bd439193c2055219bc32b16120cdc02181ec869f064c44e8c570d0a08f219bc041071e1ed42e3832da3620fd2195c0c90c8a063c2fe81910bf20cac857815f0ce50cae064864500820e3c2ff85fd0bf20f6439d86730ce219241df83c50f6a171c37587130da22d5454a852a85a31d8c395890b0d6623ea056c0c90c8a010c0c78193031a06444f88897124e0a5c16882990c9202b448e8655096647fc857908f23c60efc8b4853685a3010c16888f2815b010c479818f032202b413e8912815b02b444b40c980b6010c1c78011031e004c0c883b507ea032426391790982132c344827d066e0cb45f5832b0667063c0c8827d0666088219bc0c900b60e3c1da83f50022130426585f9083a01042ff85fd04a216141e187370e2215f452440c9876a032402d417b871e0cdc3da834e825304f407a83fe819317f423e864a80b70e3c2ff818f0bfa06442fc805b0c8e19241da812901920fd43d9867521ea42ba064c0c900b606440c6864902f6191c02081930a7e151414e81b9197e4ba214ec0110082151402e8543025503260c6819105464b9c1c892e907360322094c05b0c9205ec0208011053a04a438d9119072104a614e805b0c9205ec1da804114c604a214ec19100b619242ff85fd0ff645d414e87108253063c0c8804304fa016c324817b0c8e010409483a882f701042a0817a87530ccc19b429d808206440c6805b0c920ed41d4845f25d20f6c3a386cb00860e849738299050a) (ReplayFast.packedGroup 6 0x44aa437c02f22364392436c1a51441027e008818f0bfa06442fc827d013e2e52432ca29022d21860c785fd032217e413e8a75211e0a7c338485fa40e069449a404380860954106878b10b3262c075895e90af00440c78193031a0174101817b0cae37ca421c94d12a2100c4a54835871e0ff41ff854118b10e462fe85f90cf60e42274c69509d2285c84d4833805e109c88780b48d8b1734362481f84c60f7240ec02d230120361198bc88ff701c410b47f781a6203486a87628db31b3c8ec86d88fd745b467f45b38072147c552841b0b6617dc21685c51a6a139a3f0c51f0072162a3ecd17702f91d666e78e0d03c236ea24bc75925e1123e31a8455091e125a258c4b11ac11f562658640874718bc2038d470746193a3e8c62f25411f3e1fd83ff1356151c21d43a3874616723d9c57b21420f7a3d7c5d70bb213fa3d3cb3b0f42432a3cec4f708ea0fd439884ea8f370bfc848458b8b16047a2cdc59b098a0fdc21790ab09c91e5e82f860320cd1dce2d08c168b37166c2d084e48ee308145568571182d1d8e01a841a8eb713e427243b18182079c1d8475383662d448fd475182e209a23a7c03100c11d3639a83f48e7311cc1fd473787b209fa39ac4f716311cce2f185e909fe10b41fe4437886e0fd2236c4671a81119603d84650c5e01ec4f7845688cb18bc236846521a22852207c62f08a211a43c88a0f08aa103c32047318b7e171c22a472f945233f408b472b884627d238dc6031cbd1b9e28a83f48cff11dc63e45678d320fd42b3851b09d516ce84f851f0bee470a1d6c02b00de09743738ba70e0e1e1c1c087c1075a42f43b492350cfe16cc2c381730ac21ebc0708b488e0b1a5455e46f9806a10c45d980f7248d1bde2fb86f1a23a1db434646e58f8202d2371c01d003e005c6cc46e1a2ce3032362c6c5172d1b5e1648393058915b672786031c9512563a182790cf511d62b6847486ab11a424a83548d9b439c8e1852518b11b2e0f881f305e10d0603380c10681058e3f0877102c51b0e30190168d6b0ff498483fa8d670bfc91346b18a0e211a356c5cd0e851a9e07c8b528d4701bc3b4413f825e00c42058061054e08041a1813f01f51a3e34d82c90e220a4c3198c028d1b44945b88ba68d0b28a45cd84208ccf00b42458ad71425194e00c864381be141c2778bb68c53121424f462785fe18961ae87068c47161c2b0457980f615e22ddc4f9147916de02089fa8b5f05c441b459383b209545dc446188c20b122c8c9130029162619e8343255d161626480d483f307e4590456f80e649c22b2c06d04ba43243ae45638912098c3c045438e421932163c69b05921c44163839f06760bc229ec029005e36c2286c42f0a1a107a29dc1e7230914e600c8db0892f125c1fa45378036007c6c34513885e144a284c349191d13c6640918e89a70f6410444cf88d6479225dc067003a1d9225bcbcd23bd12ce8f79186890f01c48eb447d83ce1aaa23ac56507e9118661c82c888bf00e4951811e8833003c08e441386422b3a1e9c03b0c260f263538431077e2c2c20e43bf989e2ec21dac06915ed0ec60158412870b0e1437843a980564a021c8c28308bd07de2f481f6871b005c67a4341805e0d021c3c06f152105f60be81b2825713b4095438387b2340a1afc69b19090c9e0368ac6830f01ac0c3413b85ca04ea192c0e105690b462bd8418856301b45d7429d80522d92148c03115090a263058bf2850f18cc39c426b84d64b0a142c33d10c909de306827684f71744924425b81c2495a11bc0e10fb1085636a85c90da107160388c82832f27d423d824f192a319462d917702f9015e266805724a1060e3338bb882fb06bc1ff83fb17ea194c328862b18b5036e31e8ab2816b009c8f040ad8412080c19e8b0e8147182c879409f87960f1408b4093831e06440e2405b8b8e172433d405389a6063c0c681910169010e49888b701d624f2020c043015a014c020818f0bfa06442fc82b1013e060c2e3817d0cf60aa41df8278808702b4029804300221ccc5ba8b130082014c05685c90126016c05185450a82036a095c12b11ca1a8c4b740a3871e063c00985fd031a17e41fa912b0d1a080c1f1829b054e19d43da84bd0e1e029c09787f08127010c00980a301261c140aa4093815a010402980a3032e024c0c1c38f0bfa17e41fa8285031e06441df8b5a824b0cf4100409f813e0e3c13d83f4815b010c0c9818d015a0494175911f073a2bea092c0ad024a010c00892b2815b014c020838f031e17f40c885f9015a1ed40c185c9013e05f433d81c5877e430a0c1c041015a15041c7805b0bfa0fd4262825a82571ab447240ad80a604ac34580ad00a601042fe85f9101e05f62e385c90ce102b609583e907b602b40298043008217fc00885db0bd208545aa86eb022e071409e8abd0a5504ae11b817d030601042a2805302562d5405690e1038a14ac021857d173108de0c183e10fd90856008805f046e0f220c1c04102fa1514029838f0bfa17e410a82f10e760a1c1fa85c703050a1e029873b04f50a1633984c10cf50856056817d00a601042a28b5500860e3c00980470262071410a83f50a56342426f83fb08e6146213dc05300b617f42fc86890ce212f43274215871e146c1c141c58bfe17e488b4197808601040098c2a8307027c1df867a82fb)) (q (ReplayFast.packedGroup 6 0x6e602080110026064c0c882a302aa056c1cb81b8854744c450789dc851f063c0c9819125220d747cc426990b222fa11bc2d313cd04de0c6819305de010c00885f90842245461e865a824f00440c9818d024e04dc0a1823701fe332419d8116846f049c09b8143141e44c209bc2370026056c020813719fa17441c783f50a2e064c0c683b9095906065c783f4826f08dc009815b04d2049c0b38043071e17fc008817707ea027c27a82a3051e060408983e907a2472406b84ed0a8e04da151c38f07ea004408e8a07101d09a6093838f07b205e415c83f509f603fa11bc12702d201040088193032205040dcc37d077a045a093c041071e03ec09383f502be0a2c57e81790b7e44c20afc0132505049e27d80fc81db064c0c681b905d1017e1c7804101da057c009805f04d2056202fc05f01da08dc0938041071e0a8c2c0405f80be03b411b8127071e0fd402087430bfe2d6428792f909e6154a151c0ed046e049c1c7912e84d30e9439141278ba2170c0934237846e0a8c13485cb10690aae1ae866684d309a411b838f02ee20f41fa42a384d208dc1c78011054605dc694811c84d308dc076805f04d20a3a09bc657026d0a8e2e58a1e851f17fc0c781930bf20c8c08986ce84d301041c783e10e4508de076805f04d208dc50f8835046f17fc00885f9046d09a6076812700be17fc00885f90b7e08de3678875023d057e02081930322160a093c0410026064c0c8815502b60e941be40ed871e01041eb8722813b004400980f302a6055450685bf023d014e021818f0322386c02982d318623b4c12e8ec080a701040c681911ebe014c7a98f7d1ed2165479a408d8086004c2fe926680bf01041c780130e460e941cc815302b201662e28bb507e9010e04e8059011a017c021838f1101027602f91b080b3017c532805f013a010c1c78011002617f408c817702860164697888080b3010c023805f013a004408c811d0fea1b040bb85f9083e127414184c100b1017e021838f0f6a017c577409d94ca0272066c78f019902760218551071e46c41fa805f8f16017c1cb808d802605dc2e0815480bf01040088193032205dc3c5811f077a0df2021c09d024e017c29685d90bd2010c020838f002217e40af803d0e9e10d404683e1067a0d0c08b811d0a7e0a3c3e9807f08de35bc391814301d902360af80430e9e023409382ab225504ae095833112cd06062ff85f902261b3c299415f824e20ac0464127824e023402f85d90bd2010c2ff80110bf2107c04e805d023204742a987d3094605d40c084ed0cca1b3c2998657163604de2fc85ff0d9e004420f8041031e064c0c881371ba238646f98dfd1c2e378c706835d046d04de0c7818d0322057c3028db104ba36ca04ec05f00862a3a046c05f00862a3c093809d008611fc008811902e20232093c04314c9027602f8041002204dc04e85450a2e1cba04ec13700be17640208011013a2e5c67e811e813b17e40088043083e0104134805f0bd217fc009819303221b5418f87d3151e01846a8811901aa0f8c151837d024e20bc04e8158824f004c2fe812708b104de02f85ff0bf204dc28b86ce826f017c2ec85e9008600442fe85f9026e151409a841f1a4219cc25141378022010c02f8269026e17e42ec85e9031e17f40c9870f1aa234841ed86730646128c28a811c826f17a41f481371aa109a62fc804300be17642f480410022063c2fe818d040604d421a870f211e0cf408b811d0a2e128c67e867280bf010c1c7805f02ee0cb2046c0410022063c0c8805d10ae20840bd86571ba238646f1832b06ba00ac134405f8086004c02f887b0119017e021801300be02360a9815b0ff20fea02fc04300820e3c008818f032606340c882eb0b8e0fd426084bd0986023408b805f040204361ed83e306f9017e2fc8041002217f40c9819100be04f4086839701e605241be8aaf078619cc022410d8082004c0c98191014a31741ca8b2307b60df2046c0410022064c0c8810d077a01741be8821072e0e54626817b0cae02346c742eb80860e3c2ff80110bf2047c62186cf23621e7a021c38f0bfe00442fc87b5097e010c3cf83f50d9e05dc5d4878a8087010c21c8820808700442a78a070a8e064c0c68043067606e4175428b8082064c0c8839306f9010e1c787b50022281c2a7811902ea060402085ff0bfa064c0c885f9008621ec1be8c43072a0e643678af50c99060602085ff031e064c2fc866f211e1b3c19140438a8e17fc1c787b50022153c08c8175140e01042fc804315ea1b3c3fa83e10e4603ac198828b051a06045b68922866304ac47286a5137d0a362fc85ff0d9e03fc198828b03020a341d38950851717e42ff86cf01fe263414588bf10b23c42198c193031a064476a8fcd05a63cda146c18f03260a3412e8f98851b01040c6835d033e3e020c0c04103260644818908b06ba4002075c96912be259c4a2875512e625c409583ab0b1e0e12021c5470a9e14b487c80eb0a8e153c07f818f002606343d0843907fe056453586590142010a075c9191242249c45a8913122a0a340c0833107560dfc0758cb28cb306340c88659252122065d683f48f17004c2e085cf02b5010e021878b129e03ac4a2487b8082064c0c883d907c20df20dcc39d037114760d281a70a3921d6008818f03262e22439c3db07b2) (q (ReplayFast.packedGroup 6 0x44009818d00b201861018221112e247c058859080b3004c02185fd008a131422b8423094e063c0c68191007a1f8c21988730f320a8410083e110f60cf412985d5069e01fc14b80cd0d0501560238045002217f4030882100b20172020c0450bb601043a283cf00a9018602380450bfa018402c865680c3011c02287e300be06440c7804304fa01840ba81ec80c306440c7827d008a176c0218041032606343a289b11ba636fc6fa8de51c3e0d7412e894918620a2c4a2405f8086063c2fe81910bf219c433a83cd0716010c02080450bb617f42fc86710cea011c008818f031a064426284c900ba33a432b805f023a0bd484e817b10ae374470c86251bc5017e02284c9008e13140c88043031a17e42fe8675031e004402e8ce90cae19c41e68193008229d41be90af0bb631fc35f852102f6215c7068dbd1ba238646f180e106ba217a02ac047008200444328118808f01144c1804680a7014c82f84852089014e2458489206d011e02380450026015426283fd08c611cc0298ab70a31015602380450bd2010c00985fd08ae014c0ad815510f604a2029c04500a6176c020838f0bfe160426f8a3480a7011c02285e90bb6010c020838f0bfe00440c780130bfa06442fc811f0b16014c26284cb08ae015433a91e30126056c55e858080ab01142668191031e09f402181ec80a7014c1db804480a7011c008811f008a17a42c580430bf2063c00985fd0322014c33a91e30126469c0a94053808e004408f833f008a17a42c580430bb601040c7819104fa014c18f87451362010c0f681ff066e088448940538322063c021827d188621d42b783db01a607b2023c04500860104008818f032217e40b88105020e1084636805319fa015413e89b100be011c7de8ffd209e0974421405f808600442fc8421008e004c02185fd008a131422b8423031e06447de8ffd209e41a412e806d090a453a029c5ff0bf2014a02cc4c50c9d014e87086d4808f4a4c29a4045871e011c022805900a630b409a86b880a7010c2fc85fd00c2218433d805f07b621040098047020a017c1de8153067e01640978193031a0f5c174804300c2218400885f9008a10841c7813507ea02341c885d30ae217f433d81ed013607fc029405f8026011c082809d02a617e4030804310c2016409785fd0cf6017c04f80a1014f43bc325409f871e0164023812f020a004c04e8153013e0f8c3f880cf08f6029a04fc5f900c2063c023833f00b2010c43080110bfa19ec02f818d04022fac326409d8bf201140308193031e011c19f804310c20044210838f00b204d41fa808d072204142e98571025e17f433d8041031a06440498a0d06fa0e541008beb1362014a030c047067e01641c78013026a04141fa85c302b6055404987e480b301642fc8045071e17fc009809d00c20fd40bb815b0b861b62030c061232a011a04ec061008e0e3c04e919507e902760498061008a01641dc8047002217640bb813d023e02743f2810080c3011402c83b900860044023838f031e06442a58d5907ea03d40bb815f023e024c8f180d903d901660228047071e004402c854b07ea05dc08f858b067e310c07a815e80b301140238043071e00441fe854f07ea05dc593811f0b160cfc621856f01aa07b202ac043008217f42fc86750ce233f45934045808e010c020838f031e004c2fe818d0bf215141fa85cb0b7e17240ad815510f6024c55783970cf62f0c02a805900c23224348804480c3015402c838f008e15141fa85cb002616fc0ad887b012600440c7818d02a101661c780470a8a0fd42df85cb0026056c02a809313ea035a02ac38f008e15141fa85bf0b960104009815b155e024c021805503d9011e0c7818d013e011c02c80610402024e020819303220432030c09f071e0344440809f008e176437481770022034403080590086039c049882b03d9039e0bb805900be010c02085fd0326064439f80e706fa0e5432640e780220344030805900860f6c1de80d90666095a068c09f0a9a03a202cc01300b2056c1c786b9176a027a02cc09f071e0164151409f85720bd40dc812700be010c1c785ff0022004c2fe818d0bf205dc08983f50842027c18680d109ce154c07684230256078c09b80e70286050422d8269051e0a340108bd6851f01040c7828f1f810a3609b804303260a34075829f05a62e0c4b28dff090a382214fc041031a06447c092071e6d0a36807901b2042037c2f341378082063c0c9818d03223b8c6d58ed51d863acc075801b026d078e06882b9071e06e40bb83f5022610e42a94137a40e3c4a075c0e101ba3c0a068c1b902ee0e3c1fa8127032606342a382ef0572027c18686af071e06e40bb83f50a5a010c00885f9022610841e3812700be063c0c9818d03220b640688a7503c60a7c405805d0cae05ec54180ea81a3010c2fc82b90372044c09385ff00820f1c0bb809f0d9e1d142fe8193031a19d4068874f026e20ac1a68a831171034615c809f061a0342075c043250a25944b78961067212ac214409f871e06e40bb83f50572044c093805f008601042fe85f919fa14cc3fa809f07d221ec19d867b01d6151c3a781370d2226c411040eb808617e42fe867b0022004c075812b051a1eac48f892d0cba164215cc1b9071e00440bb811d07ea14fc41a409b831a06441d0809b25cd) (ReplayFast.packedGroup 6 0x3982312cfc51ce60884312472f9c5a08846cf456b82aa0d443a8410f8c0a477417a83ab0042007c436837923ba32847688e6903fe043c2b7445981be3b821d5c3ab08b1135e3018fcc88b3181434243ab89ae1a3c30283ab23ba0bd43028379194218b437684590e5e121438e8ff70d62141c4018c6110de21a406f81d91aca1c947688b8b0ad615dc02f445988b218143038b6b208d1c3e30781ec88b3477417a860519421bb4219870f08b1135e2a886570c5a154465091dd06f21a3c17a87430c0a3f8482b8ba70f821efc38e880521da21a48318c210a0e108c392855516fa135a3a1d1dd05ea32843028fe1206e28841198e890072334a39fc07906f617bc93b86868e5f12141d6471b806a07fa387c48907591c0e66180148d1f32f42be8ab923ba0de455d868f06761c8417946ff8912476a37ec699130619fc51a84f30acd0e961d291ed1c0d1ba62aa8b068db344743ef864c82f71d7484c82ff02f606fa36ac5b720891b4681c91ed206d18063008fd117c239f2367c60720c11b1e0158ec923d63b82361c6051dd51b06121847b13ea013c25746bf99f61f0235cccfb09551ace301905a8d5b40fc30190408333121412e81988c4b37bc3128d8a8d4b06940d08bc88d1b1b0c80d45178c0a3bda050c2150142145a0ccc0af246a0664409909914590e561ca84aa833b067463746858c0e409a341c605209119c63028e068cdf1814744465d8c0a385a32cc6031d11195e30290168ca7181c7f2462580ea1892326c2ff21e24402312c69b14211806015903703c2040c2b28255082e3f422ffc60520e517f60da81df0eb117e630385948bab180c73b45d39d02180c73f45d18d26183c0c645c3a0c241ac0f081be8b5f47b41d285af01d2381a2d7d1ed202e48fc83145958c0a41c22c8c60520ad160e01585828b1f005c84643b38056005c060842703ce0582118c50724b5077612f802b00da4694299923d0aca1d748f6809b04620ecc42981dd2226355425a83ec885710ac40487b08b07122c5e784aa8aa72f743fe455188d24792296c07b0a5915362bf91e506f617bc3438649163e0f34149453b8072005229ac039051514ce036802b04ba1e12296c57f23ba0de400a810f02b5148e036881e8a33122c3338cf31481145e24582671722453c17a85ae8987130c359450f896e3d4227ad27d1ea11336726801d1d6113263718d810032389a261d0ed100a141c3db44c1802e3942174c25f05d20f7225ec9b91b7912de3018f54895b391400e8ea889571f043e6868c894f11fc2aa8a0088e700bc8868b6e88df008471d418b88d2351c511855508fe062a230c1710235116e3028f0088b3181c83f44578c0a3b4221bc6051d2510d63028e76819f201487680ce8867181c7fa40cf819e1362214c40b0429107e0ef880c833704540cd91a487df18147f442578c1e095a1f2c6051cd10f463028de2879f007c5f043c988d61e9c60d43c38c0e181482343b9805646940cd8564876f00ac2b243ab8c0e41c21d3c60720410e960ef8a6d24a50e8627b848e8733099c1c34395a17a48d21c9c61b0cc10e462fb85f521d621121c7c07504290e2e1338bc4841f037c107437d955a0df495e4303860643a41fe83ff098a153421d4385806e09cc31b8277231e2c3413586ad1a29049e01d812723050dfe284820886fb140437f434f8906441c276875e869b00dc082433f81be12da19cc0290ca50cde2af8c82820300940378c830202473a199c10116710cc6280909a86570d74195432d8a02155484d432b80e232a457983dc808b1a6c01b8315008a2b6a09bc137108d0c365bf844909da204c54683fc86071a5c69c82c885d701c441491be85d30d441f742e59a7e4752008c0110f510b6600883028573004453842a38022326214fc01119250a5e00883e4851f00448e6428d80224b92145c01123e509a60088ad884b7004489f4257802245ba129c0111af108860088a88842b004487b42018022213a0ffc01117950056008801483db004430041e39a661fba09fc02f04be120c2048b9110020bd409f40a188460282058c83b106e1fbc05085411849028605880a0837308cc5ae419f81c2141c5bd88251671064e241849e83230044363418f806a0f22094c47b02510636008916282f7067c5a6415f80ea20ea0a8c02f04be120c0e08c130f7904fe37790a506a21fea09bc5550a020812095c02b0d4504a631682430dfa20e2093c2730c1a00ec1e98685177209ac056412593d248ba089c1970c562a82086c6110da2085489390b6820f11ec5af41058d2e0c5c230410188fe45fa076c1d91772120412a82f510f903a63078431006a107c1df8523101d039e294870281b300443ba8bb3199a43da04bc03108622ecc3ba86b50a2a42a42a58763012e018c86a40d1a1ba096c067cb85184103365db8b8510f102c62058b8b054e0492050c13f106d027e1718006813b07d4019810b00a2074204dc02b2481024e17281fc811b425c2418c1080ff037c5e94077802201da030c0df23bd017e21c843680b30ff422e842314bd0156241825f1065011e013853a808b30e4162404386ea1c72020cae5239d004e38d8e5c80230114636804518ea017c02080470086063c0c8827d136201540c8818f04fa010c0088013031a016402e806080b306440c7827d0086)))) (q (q (ReplayFast.packedGroup 6 0xe428f8411085617dc27585b314691e3e639812d037d1e2e816860320491e1e8d2878596c60eda3c0d0310c0640a2370c6e1035d1dde037802b091248022d4c7770c0a16a23aac6310b351a1606e8f088493092464843bd8eaa1d24342429f86460ef414f81568eef3dfc3018f748ec73d2430290288eab1d247a144f187c613c20fcc2f104de07e23a8c62d0d3a15f465e837923ba300c389474f8c6e166a334c5f7157916ce55e8ab509e616cc2c545cd8b9a19a4250474b8c0640ca3a4c6030c0a3d1a3a2c03b0f191d0e30186051e6d1cbe30186051ef11c560ff8e988e1f3e54381c6031f31025604a81ae8dab08fc86b923b181a18c415485a68d4f1f743e686a68da3180c3028f248acb1594131850121fe0e1a363c35d0ac51ade116922e8d4f0d74527466b89e61e7225cc02b0f0d0ebe1d784b88c4b4c1c61743b380ce0eca068c0e101a1188e3d383fa8c0311a43e843a388d20e8a163c35f058d17f63f590de8be7118c1ff45c39696190214fc5a5053d04163088104839711a40e545138c1e144a20ac4150f650d36308834c8b730e7435345b18c224b2a027c195009d16be2dc87950f4512fe25f877685770cec15d459f806e2c92184c315061112e62d88c8c8857147c8e1842b21e50e6e25c8f2084470bcc1cd82228b372a4c65283c505f510ce2198f328acb12242b281bb0f8d15966b8884d0c2d152613183868a67095486784b28a1b181c843442b8072147c208850d0b3618643f085cf085512e63038fb4888312243e3443582e23412215cc7d0be50fc630b8bfb05610f9e01c878c87cb36ec00b8e48875b0bd41d643d1809e0eae3018f6a8727097c241802f0f8221441c99184846311ec4fa83ff084613b411843a5803236d21b0c6031ec10cbe3038f0885d301c40358e68859f120c1f88cea85670384066426981be076a132c2f50433120c12f8ba283bb037c76e41db8ece0ba20e2c02f19d6297c5ef88130846140484c843483731c2c62587108337007c0108e328333019c73e4111803e0084716404f82221a940274111809e044438a804f0222006c11083d08223006c00f83e500f2085435b41039b4232e46fd40c9a1ca21bc3e084411801013e02785510dda032408181c50336044406e85910d3232f455e85011dee3bec08a85211df9045617f8a8724c10446036825d00562f842b2811503c23a22081c0c9009e1544081811101ba066429b85f8833318140c3cfe919723b42088c02b022201bc0da832f0d46318469f87c10a02206c65e81990b6e061c302873f0dd241ba0c3cfe923da3faa088c5910a6e194a081c0c90056013c0708111037201bc24285e70d4631843ae85310f82141488981db16ce16dc08182670c0a3fca081c02b0206061a0edc02b0eba444c2f7860504aa061a0dcc5510056013c06481110dbe1a4c0708401055a06d42db81b90c7601e42f786870c0a1d5c39f829920be014c2aa857705020854884866b07b205d418f90f5074a1404369811b00ce35242a48a1907ce3a220dcc401050606d47f08fe304fa07848f6826709162a8c0328215040506667f7807907560854708418780562c040e080bd01760bf40b984b9085504460708507019e0bfc070802b0dda1f043ee886b037e070463791010d7a076c12a8265059e1d2c2f7836119da0862064c04f0aa2032408881990aa207740c3802b0bfe16dc07485fd0c0a09a40dc906e830f097493087bd214a0acc0c38605033209a63128e9283bb0974036802b01c22f843b487c124c2040c2e882011d31044608881dd01c2037413486930a6632f455e859e8a67038485a41dd84ba01b4105802b0ed21f0408186012092077436a411184ba01b401592610f821ef43b490a501c2037429981870c0a39fc81f81111dd514ce81a8cb91dcd09a68218cb91de1077624481dc8193013c06485af04d201e429b86050a7640fa134c533065e03741348cb907dd0cbe037812b0f821f7419745af819201bc015804f01c204ac3e087dd065e16bc31d86050c0e0eac2e190850d261c3a2e1c079042a37f22d7c06f01c204ac3e087dd065e14ce08485d116cd0cbe01586ed05fe31cc0df910103820b3c0ed81e104aa09942f7836119da33c410cc7e7065d032602785510192019c32986050e2a3a22064c21901920ace0cc8590843300ac15680e10ed21f04064821918e6181436f85b70b5e417a10cc02b0192038416a82190dbe1a4c15992150e1d0ace32a83a501d21b4210cc7690f821abc2e141c584ba12140cd83ad05fa071415982190f02188c52041c580560714299862318d51896100903e8b3f14847784115960204540f082211c0d04460b38073197a07fc08887488ad705c4935419b84ba01b4070819a8a6f0dec03c857d0e0632f221acb8b10b61fba1d5c1df235a17ba134cecb1d9e066628f8cbc821f167c0ad404f8aa20eac087801b0042007c29b8269009e10d40ff81990c4a00d4622419982ce01cc12e8001090a06642aa856b10e1189680581e1179208b423d844c886b007c21a404f9ce637bc03981ff02ce27d423d804f014909a61058edd1c5a367c03982691db61afc36345378036008400f800300021cbc31285370e861d141bd85ef0ade09540b8810304421f04100866d1bda121405e47458442376a3a1c2211be514de00f853725c2) (q (ReplayFast.packedGroup 6 0x1641ff430d8e0e0bd428c43019eca189c7b142fd94c2075a17bc2f519e507be00b8300820f07bc798850b1eb601c40838f1f05ee088472481c5014221ea0e2c483005e01c467d88a10f9a00745b48ead0116071217bc1ef1e62041c78f850b1eb636ec14ac0551ecd07be083850b03de3cbc78b848304ce33ec3e088510d56198430d8f3283df041c17b830d00e2120c01e80e1080a0e6c017825f069e20c4282825f0906225467d87c110a20e4c5168ba70cc60ca414a82fd0e5a47e40f7430d820e142c17b85e51e390bde083830d00e2120c2858401050609f41cd825f1062164c44a8cfb0cfa1f043e68393174e438c50982fd05ee08b41c084b522ee286c23d85848b27164c7bb430d8a163c742858db904be122c4198f5c820f142c30e8f2f1e6203841868f3b08a63ce42838107042a019444b41078a0e142c7978db3113e00a403581071c810c36070850b1e5e120c2af806f005a0c3230ec61d0755229e05d88a5a28e444c4008813110d228e00b8c6a914301c4635887f16dd22368468f668ebf33ec3e68a128c3b038438a888d08a616a4202c0710906141c3af84ed09b2209441390a7102a1874202489f81c2227244bc02d069d223638a80710906038444e8897111a16ca44bc8971f05227624185070ebe13b40169106911b2234418489ba11a3dda44cc55f0619225e1318830912b120c67d88511aa9224e6dc81931b85224600c8eb6911f141c2348b5e911b095485b488b806e0a2a444c03703fd220e019828a90fb00a443e48818a0e033243ec017019921ee06e80e11d590a9603d82a4808f426402343df88d20f7a43cc25f212521d60608dba90e700bc245826718290e2e245838a8dd710f438a459d891620721d1c6eb1652176489342a59a8e0e8c2e182a507c616740e5418b8eba1d9485390eb031521c6279888e90db441426c4643803a190a432c07d07461f543e4486180f6113a253c0df1a8e129c511485f81be0074066476f803a46f23abcba507f51c5628583608c431c7418c83510a3117967ae848b00da088472380a11d56037c00e83b70c4217922dac3610b6a197603d857b1a8d16d62858f5a8b2714bc6e2458d801e288c85188230c8114be24582671065142e03d8c26895300a4213887888f3026415681350c1e00ec1bf40bf817e46ca150c757210d04a603984792449026604c8859055a04d4150812900461974037801b009e03843b58605105a206c84483b5a37e157c1b4c4ed06d104a6150809910b204a403586050e2904a602780e1080204a400d80270ed620b440d86051ad635b4844855f167246fc64184470a5e16d4254858d0a150a8642c809901c201bc015817a82530ab409a865c813300e442c809902520a84070801b00de0094302876b1f72206c2af8041160e182c7d94369a2ae0ffa094c6070c260264150801b10b203840128129065608963029086825318143c68ff481330e6c2c9806f05a6038c15080990c0e181400d885903fe3a5c01280e1076a47c45a6409990b2038415681350c0e1814309801b08223fd431d809905de1ccc094822501aa3a5c83f80c1091228ac03c83688b270a8430286071e121e347fa807113fe108c302801b10b203840ff87b3018200941da859302c10a86156813504d718143b7422584e649948c782a104d61c04112485b80de0094020c04119051fc603580711b090da623f843d1a560e342b58c090aaa05c40aac3690fe205522d8c0250d4505ee0d0817a86ff0c842d892fb06fe2d0a42cc41110ae0eae1d58f6690af1814303841120e1213e01d81fe909b01c4583848904c649b4509456b80d600941c6856b19051e0e3c180ba908f00ac25d4767803a1e1a2d0c02b0ece498214fc35d042104d61e9843121f600d41fe877510ce168409a813313060fd429281770836047c2e0829e8fb7183c3ed464d8ed21f043ee864c8f5300ac93087a90ecd12ce3e687dd0966121a422c55f070d210e30d865e9083180c835409781b2025a096c02b245a04b45a6483fa03e18147a043d187a2013c7b3483d80e201ac72a483595323e22417d2a107fd20ae12a920e8f673a5c3038e4a85ab0b5416987b28da33de43018f7087371b441cd48298c063eda410d0010c063fda40fc4d71f9110ce3a18432901709545fe8b0e882b3e2c3018f8c88231054208421180560842404c3dd0fba12ce12a84b28ffb3f943018fe08ff305fc59e8493107d1b3e30286ce8feb18148324741a49e4c043a0436186c23d723f5d0650c0641b23f3c03b05151f961ae85228fc73e9c3018faa89a74bec24084d31a4d1ed63da8019003a3642371c6e3003a004a3f0d2d305911f4e6ec801b1e511ce621687388f7b1ef400c801d1b0d1ef66cf80171c591ede1d28d9f00363a9a1d2c02107491ed671b80171b511b8e71480171b35132626486e3003600846bf47b385ae3c9216acea305aa3b0a3d8c6031cb91eae3018e6c8423097410847a985fe00140008a21045a4b223a5c74b20551e9e76886031da91e8e70c86031c451e863d08d95003a36b23d0c017003238ea3cfcd8f0c06364a3cecda70c0636aa3ccc013002e37540d3c6031ba10686002800105fe06840d391e7037d1e5678686031e25173679b86031e6516ce7c086031eed147e3e087cd2435110e84a930b036510ae2e684428823) (ReplayFast.packedGroup 6 0x1bc24284991ef9064e09f8f45027e00fc03e82151b7e3da40708401072639344fe8f2307663dc209fc219027e00fc6508219007e2b0c0c9413f827e3d042578f5b1ede00fc5618f1f0716010c7b6438b87160e64261c8510aaa19b42ee81710eed12be21e813f0b690c26060866d017504fe09f803f0582010c0c9cf1900f208546da852f1e8504fe160850b007e01e410a813f0a7a122c20b81931ec63e0c7938e5100d6157c13380c10f062c1a0c9c48b0a0e34ec0c988011eca3ca4729914700d62a9a0c9c50703260c22225c4ed16fd0f2e00b8e46843b0f4478f421986fa087401f844b0c760f2c1e88218879703841e543cd80f22aa21e5c03f24b200b4245803f0d0e17bc39f82990aaa0a0488483cd07960c7c28086d321c2046a225c03f089601e410a8dbb13fa130a225c03f00f2038401f82150896105e23d89f50486105c5de84ae88970854016848b13fa112c2828e3f0a063602282c02d091614642828db900ce2262282c48b0a0a14bc7ae45199e3a36c4282c55f09a9140e2978e4a89ab01ac00b8c8289873c7c2978f6686fb00fc03e837d007e01f46a3444b9b8a394c7948267074b019c0f7437d9446112c311421d843a0b0401f854d06fa3db478f8f5b05fe120c39f90db0aaa01bc3dd437d807e1a1c2f7829906f601e4070837d1ec608546e1873f050215541e58d2b098200642b78eb486fb038401f873f0aaa17aa14ac255045a4ad2132c02f0529087601f821d0002000c002826500f2005401b837d074a3e0c7b1848309332dfc202c4ed14790e9628385851eca0c264398f1c84cb087401f8ac5006e00fc20082a30726130418482651edd0e4e23580db2196313c5dd4309800a000c00084c10a0e0a546d8887d1c7d087601f821d00f2085409f802905820c241becf6f04ca3db2184c03f00f2085407083091f06370c9188f6286130acc0378f65038b071478e42b38a0e0aca160cac3007d087601f82c1043a3dbc7b6888b04cb071478f421d84ca087214ac0e10c7a01f42614265911e33bc0338e50843b038401f807d031508665f28f1e83ef097466241378de20e544038136838b48fc85d838a837749a405e4165806604120a8c02d09162fc209fcdbb11263712083c87b1e82037c753408d890a2282044c5bb1d6101564198f70807f1b442e68055007e142c0838361011a00b4241868f14ba08840448501040a155491a813f02a23c9a046caa921660592044c0710906425c85c8bdf1002451c85282630cce02ec158808d01121bd472941658d3a445418a86ef0dae052c95482f2820f041c1de40a18a42426a02ac03f00aa2974050413f890648d44099099156206ec43c40a1807e015434787410e2a01c4050853d06fa1a74241850b080204fc7c18f2704be0a0c13e8b351a3a05945fa8b32827f14f4347848302a248d42aa813f0409054610e85651e5104fe038850117be11741fd8423027e0e6a050c03f00aa1a7418a91150dde1b5c859836f05e60fa42c4827f254d015638a803f020e36d40508f1900aa3d0a050c0711b6a00a402c80a11e9202c63088695006e0c842908498814300dc0ff8e430052120c13180c107da451c336880110a2185c69d8cc11e9500fe38a8107007e02840588f4081870c540198105025e0c243f78c0514a102c605880c31e3d0316403881b110d030e131802d1936327c03884830062088472481c5000a229425a80bb018603140a886211ed9054613184830f8e0e1c439815106ae156c2ae85028163098c0388033020a3db4016848315a622947b780bd182a05c42808ad4814307dc1de8071006208840168295043202c40508f268163100428380b104ca0e6a14ac3190e3a45ac1a885190c35086614a8ea304323ad20fbc033080207fc1de8105062a07dc1d2802d052907de0fb8837184a1fba14ac07101be0a542c28e50852b120c06f8404807f1c5401f8dbb07260a5478f44b59ede0eb48ee4393806e36ec0ff8e49070300a424184b4807f1c540838393007e0e02260c4c11b8500fe29e84830a0a179434b871d22d60d4401f88a10c362ac426a85828c37164c794403f8c362ac42af803f1b89186e2c987d28a0b14f40388507212e42e4401855510d2141431687248a0b141c84b8801102a42948a3850500e6213210cc507032608645768eb68bcb3c9c6e180551ee90e0629e8071090636d478c838104be3a9c45280bb0182390c4fa847b08460c9c116844c87270e4c38a45938abe158a2c2c507069d0e4e0838393069a00dc2418ad303fe14146e18e51005212d2282c0710906064c44e8dc51ca6002425ac263114a102606083ec874b0d3475a819315a63ada1c9cdb50052120c01b8263114a0fb406081ff1c850e066da802909060e9406f88a0807f122c12f80290de212ac403866d081200fc1f643298916098c60a4269803209a2157c76b100e206c16741078b9a142c0838715065201c424182ad08020e04110828304fa00b402c82ef072600b424182af01ba101600e88a087270ab41778a5504c62bfa1c0c50b020e1c541948401050609f415680710a7a0164177848307020abe751826315fe33ec3e087cd10f20abc5094381855a01c429e805905de120c06e83810032098c5418afe865300b401b807100b2354c0ff80dd06520e0624188a0865300742b6405989f2))) (q (ReplayFast.packedGroup 6 0x349c8aa92f30585036e01d8613062a134c657409b808e036c650804302fe3c6c076804701b63d3c7968f4d00e2097c34d8ea901be47741bc82f50912026c1ca84b9095a155421a417f81b6011c5d5862d0d3647741bc8ab9060a2fbc1cf82f281db036c296804681b7010c7a78f5901b61c542af80431e363aa406f804702fe3cb403c821501d905fe2af848907320e5434b8f5682ab0a641408ba125e6312206dc0431e9e3d6475480db1e9a157c0378489067e3d52076cdb7099a34aa06dc043008e03b41e680431e9e3aa406f8db7004a0a542ba80431b6e01f47a78ea901be036a076cf591e5a220c1318f4f1d52037c6db84cd004a148c560835100f603b47ab869714e503b642992b71789011e0218047017f10447a88411096d011e02381350086143a023c0ed1b6a00943db8107008e02fc2a88f3f091217bc12a83a5082e390a05fcdb5004a3cac131806d15821d743b0881b22264294158822d02aa122437f83a507da117405f8e4282ab154479f40ed81da05540bf8107008e0aa4037837b1b621744209809b05fe370a1bdc4131a56155439f42a981da055442c804702fe041c25e8413004a122403781010ed61d742aa881b22260dec2f786ff04aa117405e817102ae0fec1ff842f25b905560bf80ed020e011c02182a902aa132492684e882ab15340aa42a98c7605b60b6836082ff05fc0768107008e0aa41df8db30a323c5c79983c98b62099c37243bf897a0c86257802500e21da43b587cd10a2206c24482b10dfe3554116845d0cfa45da154c433008e03b40bf8107097a00ec30982a909920efc094c12908f627d4177d1a107fd0aa60c1862d091216c401287cd18d6491415841838076184c0c182a917d905fe0768107008e010c0bf85511b723c7479784e91eba06ee0f383b682ff05ac1b0416d8076184c207846908a22cf40bf8c0b097d05ae8d491e5092611b2076c107008e010c6db8025099a03b42f7825500f20dec0b58f4d00de1224695875d0aaa444c0dd416b8afe0a52076cf2d00da2b043b4875d10361f3488982b1045a3cb413185511e9a122437f83a507da117405f8e44808f03b4021804725c210447ac8f3d1d520374796835d14261f2c8678789056d03b60238411008636dc01280ed099a3d6479e8ea901ba01e41908f4d050634ac24485b10aaa1f74177865b056e0d44379856b02b22d5c722816d02d61c8a190c4110af60a52076c043008e104479e8f591d5203746db84cd1e5a00943f2404781da4b84023413f864204fa076c3c901da12be10084c881db03b41e48047020e080442c84af0b66157c25d8db11b0201ac0158d128977216491885b2895f12bc25e923110b112be01d861300f23714729802509120e9412a87c5231d0f26076810700863d3c26680431b6e48c47ac40ed808e010c07684e907921322251c03b0c26142428a830b023907be01283a481db128c023810701da3a9c79f8db50a063c641e48e430ede1f0462886aa81db128c023810701da048c0aacdb91e3a055420b8e4682ab009c1338067075207bc17f847f140a3d8a076c4af0a0636e40128eab007607fc7238067018212ec4348155140a3d8c39380ec82ab11fc604838d02e205542e0858082ab01e40aa815a81db1d744248a9b08463d7407681608a07184c01d881909261e4423690cb0ad20fd4217851502fd11b63fc851508d912be01d86131eca37140128077102e2064729825508fe0e92251c0431e9a011c0218db71e9e3aa403c8107004a0a542ba80db81b612bc72240db81b6313c25144af8086009414a8555097643ac26d84ed0be6128c5114295a1961ffc22e846b08fe39140338681052a07ba023c043095e141428180468a333a9400c8db28a0b04d428c4047895e041c2908537008e3d047a592311b69011e42c80470abe14146958db2808f3cec7948dc500e2009c3ae80471eed14de29084af020e184c01d85371e823d2c29c8db48a6f00ec30988590a6e3cec6d985398abe216a29bc8590a0a14ce0388dc5004a122413185b10eba07bc63587cd2226394c22e82b110ee02ea290c4af0086146679e8f591e9e3cb4282c35d0b2512be02184af09d20a8c281c4c904021332274cf4d1d5604d400c8db8899b3aa400c8db6895f041c02182a506fb3d347978f3f1eca04d43f280251b710b0679d8dc51ca601b41318025256e07ba157c5330ec9088e4488dc4838b01e41ba90fd18be088a021c04301121a743aa803e81130714044803f00f200541578eb1099a00643608dbe855f07141be8f5f0b76010a044c1c51e8a0df47af8043007e01e41608f23055e037404442af838a0df47af848500de00b47a28043007e0cb47bd86310c990716021803f0a6e0abc021803f038a0004001805900f20854209c41709910e4e29c8ea2855f00fc0218537055d0cb65f8832d19050abe0e28043005a01bc02c82af1aa603741de42af805a0aba1c5cc6121b2320a0e2c361038a00fc31e804300fa15ec27441c5807e0e2c79f8f651ec601e400a803703890e2e01f82198c6221920c9c51107e904fe30880370826047428489f880ab17642e385cf0b15010e09f8f6900aa1bac7af803f0326010c7bd4193807e18a46508f7c80ab04fc0c98f69007e01e410a8dbf1ebe12147a280e1007e27f479182190bde095402a42199ebe) (q (ReplayFast.packedGroup 6 0x142c367806f06ff1d743b090a7102a221a1bec06f090a0cda1b5c0e115863fb21b4c7d10faa10ea0f4c42703d10d66306819083d307a40b042fda32e2e1426c42af805a0384036875d22262b0442988070916098c291859d0cc62fdc05e42038bea27aa056c48b03dd023e101808f0a1d02261ae806d0fca0f743b2808904aa433c30682fc811f080c056803b0fce3cfc0478f4b026a184c3a282af06fe1044309869f03210abe79584111e82157c7a2847d0a922c12056c84f026a080c056836906aa216407089f306b20abc00183cb002e0ccc2598e40855f0094070803b0c2614e472382af1e5d0da623580ad0406023c01d86130e8a1f9c42c835906d239347af80170a710da61b483cb002e157c3638e4086d348c41be43599b7236cc037833309650abe033835d055e0f72056c4110406023c01d86131ede394c6e280e100ce005c012876906b23df41aa80ad1ec90d662088f6f01c21d1479d826303de11fc2448a9b167a3d942a084648667157c85e90ed06661122056c9f31e7612bc42d8351012209545dc8b0f077e1a2c05640918aaa0094006877d0eba444c06081ef016e10fc0b885970121015e02b91b283471da45ce87dd03450d4e3b5882d10360a161b491be831318dc139926523060624142822a8047008c3c64199804a1da42d881988407080c1e143358a9e10ea17cc07d184d080e1de87e7082211e42c88203011e1f9c17c835d00da038419a801b004a29b440443358fce04d424942f988f21fd2166c0e124610586012806702c1080e166874504050b361aa808f030611a43e88450811f023c1de4259892233620f5c36b03f105b6777816b8c063baa047c08f02d6143a0b0c0c102c105ae1e1808f90b211bc1e9803b02d612b420784bd02da07fc23680e10b6204042aa84af06a229a432a81eb0b5203842d884af06a60d64012806d0eba1dec3b091470202155c43587cd0c06329c6518e4b0182023c75789ff0846058402581d9066a09620f5c0e10b6212bc1a9835900da00943b091470202155c43587cd195a32c47278f731efe03040478eb313fe108c0b081d903d6096612c8bb8811f0d4c1ac806d01c200943b09147011e0bd417c8b0f04b30954117408f81820d4c1ac802500da1d743bd8761228e1dfc5a682cd045e095412c820d17720ebc04781d90d7a0e24024422f8182009403683a5042602dc11783d4895f1f743e6880b0ff505b6207863302d912b620784bd01c200ec36881ff04c60d8424481ef0ad9124e23c867088fb00ec30984d3161d11be561843288db005c2b643cb879636e2023c0471d6111ae0708858886b03740708ee8881f11e436743d19bfe0f263018dfc86573adc1958ea4877f18ac0c886730d8a19d2112c607044902260448f52875b011c7a943a9803e0084718438780860dee3068010864b011c36843219fd20c163018fec8583007c23742b1839643bc20342a9803e00847174269803e008471e42359fb2180c7ea42238c0e3c4a101c4790ca5055606f8eda81db0b4c19240b58bc617a427f409b93d2193a03bcf0101c23b82023c655008e01dc34780770822195402180b51e36099c04d80470d3a05545498f4d05ea01bc24490db09721f040b890bd0dd2177205ac09b00ee19545648046813701dc208865500863cb47ac804714ba3d5c2b286eb1e9901de05a80ed1e3e0f4405a82031eb63dbc0768f1f00ee195404d804704ce12240738f6d0732130c5e2420381da195403b8155008d03b632a80470136076c03b40b58caa011c03b8ca10caa02d203bc655013601dc21883fd10ce152c35a407781da080c32a80770dda011c1118ead1e623c7c7ad8dbb0912006425a422381da080c1118ea51e2e3ccc6d985191e5e037c1e442238caa03b4023820300ee1a6c376809b044608d425791dd09120eb211acea31b62037c19042238caa011c78e8eab1b7201b4015826881db1954076421b8c260112101c655008e14b403b415586ea08d40aa821a816b011c03b82950406026c0c782a5016a088c2af802b0072039c257806f0082037c1cc8eb48447026c10182a51d56037c01c8047013601dc1528eab052a063c6dc801903fe391c8de87c108fa3d7205aceb7044637147b280df0256099c3e080b51eed0a562fa82718bee166a101c2031e42180c792420380ee011c04d81db80f20dd418a8caf090203561388cb680ef01dc7988f6f0136011c131806d01da3c7c01582a51eb6122401c80e703fe3db4724861710a2214c33686f7031e21d405d407781da026c03b80d51d4a3cec78b80df0abe01bc244802b0732320c79c80e90a310356023809b01aa157c0ed820309120e641ca86971d69080e023809b01aa076c2af807109120e641ca833f0d2e3dfa0edc55f04c60e1c0738f2681ab3adc79480df01aa0074111871b1ca5035601584890a66314c635407780ee0a94797407781da09f4023809b00ee035412f82a51d56037c015806d0072039c0ff8f631c8e1c9c00e91bd0752469429181db10a20bd411683510bf6197c161867d0b4d0356023809b1e3a3a8c15180df04c636c41c980251582214c6d887910072039c0ff8f271e42080c71f80d50e4e03044218a0a80ef3adc7b28f2901be01ec151802b00da0b046e2826900ee11ac2fd875682ff098c42240ed8136011c3098315195e) (ReplayFast.packedGroup 6 0x4406a83d301860eb206ac0010086004406d8f4f1eae3d4c2858f4d01aa2b4c796817f1eb1036e008816901b508160a58014829f1a743aa4001802200040a781738c1a34f20a7c21b00220004237814f0a0205cc303860520fd05ce24582731002451c425860502e5053e18a86ef040a053c56a4273805a4c52134c62f08d20ffc3e887d50cd5086e000816588220f0a093d04d0c064112086c1ff1d3d023e1a690008003023c0b2821b0002049c01981ff003e10da000c01f0022043414b83a513ea11ec21183ff09da16a40028001034b21b48cb410d824e00cc00881a50c221a5c18b84532286075c1d1810c834b049c200801104e609a41b589f50846030c0108605034a0c9c7858f071dee0fc47684269803e100433780c304d109ce093840100221a6c0c6862d075e27d423d843907fe125c2d180c309fd086e0b28883024d05962fc821b011e00440b2888304e618142d4802d0802004455480651102037c0618ef70c523c32139cad3002109be28382948437076c047821b04de00442d483590d361b3c314822484df00442008b1706d1086e047821b0c22004418b840117560c0c888421b9586023c10d85a904e609ba14ac02d065109ce283840100221814029881d15a620048a3884b02e6417c314908282a305447f1426f8802004430280531fc2127c5698ff882e701b40168263234602ec05e8663155616f41dd921302e5094603680671cdd086e561808f0802004410d82510bee1634234808d062a44545fa83f90be609ae503843a84a3086c2c68469011a13c454f421b8a5a004206ac375052a01e401b831503aa03540eb408f811e086c0088251226a094406182a884a3006c611421b87a6023c093c01b04d503c60788b17024d023e04783c2820b09cc31b82fa811f023c2fc410198e20962047c105011e086c2af860d0022181c302818f195e0c5413784810412183401d8c870a120a2470a84a30202096406f8c711e11086e08283550d9d023e047822483b70d340084105878604140b4c1db002104163098011031e036a078c03b0209023e1e1821b0021023620387d50561004600883bc811300b41be4011811a00440b4825101e2023c021860d011200cc2d983610b760314219876d0fbe121c12a81d705ea461c1c3c0dd1aa509461e6808881e305a4008808f011a03c412885b3075601b41c2c0e103f20d82128cf2f1e763cc40f5c06f03d507e6242849883d728f40708485089503c604680f100660efa0b4c169074202220b4c2a301e10046044808f011a010c306863304ee44ec0fc87210022094423d865080230224047808d008618342db80110aa209dc89d81f907c6260c016821503d6035c1c2838702d221ea1c3c5a907aa0eaa1c2c21500ca3d6c7b180e11af60cac65d83f708150cae7ad8f631102391c00e8eaa85ef3d848fb8eaa83131a2421d408991120f941c380f1011e02341e5808901ba0d842dd8d528113010c15c8385006e1344016860d0802062403784850d46320c3ae87610fba429c8898815084a11742c3861906560bdc0448e531b8a03041c442f79b66390479b838d1a760bdc8fb43858c1a0e12202c5bb1d490efe1df808e879713242dd83ca87cb03c4047808d008611a41ac90a307fe13dc271848e870f03c4047808d070d0f56242802d07a906267b280891e5d03c6444808f011a010c07883e5031210141e584850892005c7298629098246e485b840f1c81112624280431b8a18a426091b9216e36cc207c25510611016047840106d311a432090a306d20ffa0c4c0f1011e00b40c4808f011a0f2c2428005005a010c2db84c107ab141c20291068313023c0468043111e16dc26040f1811e00b4046804301e201bc24283d5081e3dbc6dd8e49018200dc0c48f3106ba0d642248f6d216e09543fd8bbf01751126357869e881f023c242806f005a02340708337113637121eac08d07aa03841d543d5811e03c4242806f011a0f544468dba87ab023c01680f100de1d74853808d0d62010c2db85a881e3023c016808d080203c44458f651eb603841ea8f2f006e02221eac037011e02341dfc189008503c6047802d011a010c4458f5b1c8e019c15985b71ec50236078913501190dae4c1836a864f18140d28ff9064e420a134c2690c520b02078c0f1075f007c1d243a193060e821d2c6050f6507ae306837303d50e861d083a487172e4c73a40f181e20ef21b5c47b071503c604783af01e20daa1d7c36b011a0ebc4c186cf0743428c23483ff08ea0e821d7c36b011a260c36783a58af211a415883ff0b461c8c30083e30b8505a665d8a3102d205dc2bb815686d7023c1b585f900de00b4070837e871701d412186310f92193a0a2c02d0ed620b440386410c5e11a421183ff09da136c2aa814508a90236046801b003e181c4448d92831301e40c442fd900e20b417e41dd83ba4052046c08d07790ade242806f005a0e2a0aec0671cc90236046808f06d603c6302860701e216ec78440f1890a01bc01680dd05a61a8c3b28c8318c22d343ee87930aaa140417a82b709ca0d4427680f101de0574090841902b10dae28586ce811b0234303836a871301b405d80b904c215821b5c0e10b290236303808c83d33a3c74585b71d2102361b5808f0a162224016808d1c123a340f4906086d7181c1b5808f005a))))) (q (q (q (ReplayFast.packedGroup 6 0x50427d811b1a1e140402d85db0d22192c22e815b046a2d843fe421b85c6024c4f4831106de0b0a0adc2e30375033607080670199054e0a9815b01f203cc4ee811a819b005c096800d01990106054804082bb01bc0ae41f7802e04b206cc55f2189010629d803901b205a40898217008206d403281f704360c8410e835d045e180c70790770422079c668422f836a38348378e9320ae00ac7d784890612147a10ed0210c06407a10dc21b103e08bc30187fd1ff6379c10e8e6c845f3f846f18e691fe6087600b82cc8437086c070829e8437086c301902d203637dc73c8fcb09120ec210dce771be6409480b80c1004e3f2c244855f026d01060da80d90a76019401c81f7008241ec3019074842f00e4305828915ba0962020c04104133fe4102c6032005010601c874b01c200ac12e87a904220d4410286031d42388c845860f20da005c0488040840b386474d9089243a07ba0fbc2e3212a110c1a48307217e0b7a0f2c1e507f60ffc27e805e83cb119c23181db80be2e32056d067207638247468267015906f612e802b018a44743b681bd16c62da20ddc1b3212a08b40ec8bc8836f00043ac419188221cca0b9c1950749058600b816082cf20f441a4129978e0002063c0c7000102660ca80988243277c000410780023c7a064c00b019104162df8290817f038436c4043817e010c1d540d5804a022a021c00100860e6a061c55f01be0d4a052c07d089d022e3b58081903620b41da404583fe27d423d816700e60294124844c8087010c2878081008a15441b040458102041404580c3064a01bc015863301aa2dac09a84c90b6e0ef402285a881ab01bc5b581350b6e03541de40c381160c940458081017e2dac09a812881170f9c100810500de02040618107026a174421983bd0b520bfc93085a114421f0410b90bd0e5e180c37f808b1c9d041e04080c304020482061c201020a01bc0408107026a182c06185d1086616a410d85a0820f2dac0404105810202fc06f8105020e2dac023410581020f9c10080e1020a0ef4090c02b00021a6c1bc8ab918be1be42e6825d095619b4090872f0c06122472784091b8104867b88e4b1b7a122420441058102038430580c384b60ef205bcb41105a0182040c5b302420c9438a80b701860484100855f008602040708173020a1cbc30187430e9215240738f7e82e704bc4334105805610cc3d98f711b7a09740608489026d02062af806f0056041439786030e86099c2448e4f015e0cdc040813682431c5406180b7017e182c090818f02e604a6399812882e72cbc4fa816909f610b412c41218c1605cc79b8e4f031e370400b81911d66037c09041918056157c79b825d1c9e182c0c78dc1018204dc23f8039051205a466c4121837604820b9c60302e63abc06f812082e7157c0b4860b031e00ac21987b31b7a09740608039026e0a2423f8cd882d311dc27e83fe826f05a491a41218c16063c037802b08661ecc6538ca3042e36f412e83dd076e04ac3ae835706b607943e69113045d01d63188074820b157c01581051ee2063c1cc84f4820b3dc43d98dbd09121352061c3e7016f010c28740a986aa0a92026c01d06fd012603781f88087012405f8001043a01240268715008618cc2db85a90a0e1ac453c88030aaa21a439283bc809b03840248551008616dc1b083d50b51012e36c82fc809302fc1d580a90186142c024806d00de3cba024c3850b65003628082f5005a00343bc8761228e0304024840300960132054c2f90209012e02581b70242118405b404985ea019c00b800d0ef203040f7838d036e05c492e804880eb01d423d883904860ffc05486510b4a0e5c3914105820a0d8406180e100de07e42d94105817e0eaa078c06f090a00b42f38c610ed6320c2d685311036156c2588424818703c40614101890a157c1ca40f1808618240c886970779036e34b859a818702fc38a85a90186180c7b386291eed030e7b586291f0102fe05f8043018618d41ef40d58b5213242d085cc81870d8402182b901aa00042dd806f018618dc0168079073616a410a8413070e193206ac0c301aa1a741de40d580861d3c1de40c38002030c06a869504a6010a06ac39b01aa32e406d8f2f1ec60bfc93090d305ed036e06a8cb9005a01bc06d8f391e6e3a9416b80dd0dfa146463940db890a07dc2d440d581aa0c0479740d581aa3ce479b840505fe47dc67d87dc81ab16a431385b2818700041cd8715086600441de404580f21932008c4850d3a04da000c00103b60112000c0010022104434e80c300862af41d640c382e60042022c04500020eaa022c04501aa1834000801101863d5c01681051e7201b44458f63090a2c5c7c1855f246a204c8898037062a07fc0eb8e5104aa3dfc05d80bd067e03040b88eb5106e370a061c04501aa0004008850b162e0414078803303fe036c061850f0202037c75586291d6d040601683d5065503c63068037062a43040ea82090686454410282c2808b00041d580110002035407883d3008a00ec1448315218212044ff8209085e0d0c1a481008437085c3018dc1002e393a10bcdbd002e392a022c03b03fe036c30684c9008a10cc10b80df1aa5085e1aa8361062a4304657848104aa08241a182c306a2085c1ee87cd004a0ccc6e241699026444c1f640db80da49ea06ac0010086) (ReplayFast.packedGroup 6 0x3f4c15c8fda8607206c4038fe5110e3f62030c55f00c10c061b482f780821e1c00c80171c5e06f471842e780ca309a154c48903dd0a5614a82a885bf1c4c13d8156859b006400b8e2a82ab055480442b18f7a1e1a154c0410f0e006414f8e3c854b0d74142c28513cd0a5600b8786850b29345ce42738c4e3bc2125c0e101be367a112c35d00e2279a0fbc1f71d92037c7e341f781c2037476741ed8d222a2c2f191ab169d0796173824b036502b62aa80a0812727a40d7405380da0572020c0411972010402780430126010405680528127338404981b500820294029813502d204ec09a868d042e078e037881f021a1e2c0d88027025f030409741b19bee180c6f9412f84ba147c2448cd4821b175473c405381260104052805301f503de27d8d1e812703dc1f380f70082024c056c48d2351024e07b82010362024c056800901c203dc02080a5026a043409786031c1d04be07b810d00da337c3e0866d0c063a5482d816904ba030410b80bb091204c2086c06d0082029409a8149045d02b604981b100da1ea2049c0f7036201040528135012600e408680e101590436097810d0c063882086c1e7076e180c00b810c825f41cc70b812f1d3106c6020809301ee029409a815d028d05260b48216828f208417f814701c20c820a3c1470c0639b40fb8de6828f378c0fb8e6881ef338407b804103ca024c029815b046a01c435680e10f52414c301904881ef024c0da804100a604ec67080f6827711ec1278c9516a245dc2f8820681ef142c07b806d0d5a03843d4813a8287398c6ee806703ed04ee7ed80e11c023a0c097c0170f0a4b3207bc02b1fb63f4c7e88ddd05fe038403792c9049e07dc73140938a16024c02085b7032d024e670804100a6024c3ed86ac812703dc02980e100821f6c0378235008216dc3ed8693031a174c093812f0126021c0f181fb063e290a097c02b0a3e1da400b83d081ff183c0f690fb140a14a452c842d085503de02980410fb6056a025c02f0095038e70786031c19033603880691d0d02b683c860320e5014e0228041009e010c67088610082013c0218053014a02b4020804f0086014c09d40ad837a207a029c041009e010c6708052810f295c0d7405380a601040278043014a06d42858087037a0524056809301c6417482d80cd0229038e020804f0086142c0de814901a22102056c1490d6603440708142810f142c0298041009e010c052802f01c606d411280ff090a021c04980ad1fde3fb417f86db15e203362808031025e046494a87ee815b0384020804f0086100410a812f015a0bd43f78837180a294466e40ad825e00c4049802f259227a452b817503b20464280886e810f051c070830480a71004020804f008616dc2858283036a09f407180cd04ba014c24281bb147a031487480f7223a2cc45298ba7145a187c0434053819a142c020804f008616dc02981b10439014e036805301c208bc702852f20b1014e20080530c0602b2066c041009e010c2db80cd064206c60708093005e09ca066c0cd1fd23fac2978de0819b038401781b11cd203346f1427383c60bd418f89e92591096674e80171c3907960f285730c7211a422a87310b9e0a42112cff701a2061a0d8c1b10c06379a0d8c52f076639aa0a9c4270485052682b80d120c5051e0a380d11fd237841d98e66828f37a473783b31fed050e705906307663a3a029ce071d12014c82f826703dd04ee052868c81ff3f7c0688fe6814b1a6c68640418082029427c83fd0c32131404f8705082206d4112843b042204ec2a080ff01fa1d6c0a48147028633840a982f506460f6c10381af045a06c451082348363029402084f908220ff41128619098a10ec09d81b5013e1c1410880ff0a821d6c07e81490286051c0a9832307b6081c0d7822d05a2338417a842308ba06c451087fc844b010427c83fd02d2017c2b8851b09c9029602084f90c3211a40218411014a1b3a108c411066a30ea052ca3d078501060528ce10081036e339867b098e1272052c041014a036c112420586823a3206dc0db0bf2010a06dc0430c0a0104108804301b64b8428683bd0c0e01d4070907f1c2a081491840db80820844021850d0c62157c06d86070b520e6483f42118422089636780428423010c2fc82110086096411281eb07790966108804104a64a9431485a884a7089402142498a2647a414483f48423010c0b48210848703042a987c2840b007c00d8d9280b7180c7464041840a010402d42058866010c2fc8243008601141de820502e5090e219850b0086011412185f90c0a181c367822502e641fc244855f046609740574243808617e4021829702d21b3c11285a90c52084610b83c2840b03841e74131a0de180c83b410580e200bc28f8483100a42f433c405b820a04c402d87fd040a0c820f1c16903c5081611a881f042207ac102421183d63fe2082c16908d2428c32083ff02fa1f441238b4b0faa123c21d83f50b8a0412098c05b026208440de821d8d66415a108c1bd0d1a038410e82110c060d74836421d853e419210dc55f0d4e42f4876828483c7260c0f1415ba076180c81b413182621ab20a0c603207d04c607d80e104220d7468040fba016180c807405b82d206d468c82e31a1a06cc84a85f70bf6091c12687230436110c673850b060e04c416f80ff01f6)) (q (ReplayFast.packedGroup 6 0x18406680d11076025c35640cd80c2034408286ad01a203340208187045e06ec16c8217025a0b8416e82bf05e24bac0ba919b02ad061e01380d1036a180c0f381bb1d2a2f24097822d0dc204c2082c0d101c5018608980608143037c038801916820282030c1870ffa061c02087a703d2061c06f80610092400a030c02f030e07a406f810500d6007432182670eca43ac0309005052e3ffa0f4c18703c703441904187837a010408180d1037a087406f81870ece3a320c3c0df0ece1962081c1031df5045600e8114823706f410e80d180821a74068813b0236054634e83791a1215f465e8b530fc1051e0348e7c82371a7409d80d1008228d45a984f70236260c0a387708237001c34e813b01a2010451a8b531abe001c16e869d146a13dc0a3877108e205f408d89e8828f001c16e869d146a13cc27b84df0a361f841fa836f08e227a40be411b87820c4408d413b85c20d92096c24722cd045600c8d8a820b180c73441038c063bda069c2f113d24b7a068c00705ba0b8434e8a3509e61cd406880d281b304ec08940d385e209140d782a70e321d3428d877081a30dbc18886ee815b0dbc16440a185d6206c2768be901b101fe22c901e8007003409a8041000601fc05087ab1cd1028600e87a680ff142c0018041060a000c11a80531a7e206c4038003110e1ff202dcd3f0189000e0068135001a0a8c050807f01a2001400187a90082016c056801d037a3bf2056c1bd1d1d016e2db804100b600740698105015a3bda069c041037a3be202dc6ed01a6041402d8e8881a706f40f440d18082174c00e8eeb015b180c167407f801a028405680d10f0e038437e8041037a01fa068c0410f0e1bf421a40ad81ba1e1a050c0a105460032050c0a10082034405680d3003a0c1a069c1bd1d21034602080ad1de6007474240ad800a0a7a050c00d0f0e0a8c06e800d0082028406980ad01a1034e06e8041037a3bfc77c835d00620c32056c0dd1de63bb4773843506ba02b42b140a18142037402080d1037a0c0477f40d184e63bca050c0dd01c2003402080a1037a0ae403f40a1857210d203fc03105163bd2006c00d0362003402080a100fe36746c280dd003a03442088ddd0af2379c0178ddf05ae1fc41338c731bca16dc6f440d19b0a01046ce801d01ba03440698ddf04ae37a417f80670259034e6c280d10082367400e80dd0fe217446f482ff025903466f080411b3a007406e8ddd01a237a42db8de501a604546ef407f8142003403f85790206051c3cf41038822134402080dd030e040a0a3c0410f0e00743ce407f8142003402081e300fe36343c381471b12000c3d485d11b29051e0688d950b6e364408285511b1501fe0208787003a3694020801d028e3684034804100fd051e00e804101a21e842db87b5020a15446d140a1801a01040a38d9d1b0a00740a880a100ca1fc46138dde814310446ee802f0082367406e8d3f0ed2201c40d87c10f1e37a4050857b110e377a0a8c00d028e36140a8825f0fe214d46ef425f801a051c6c281511bc201046ce801d01ba37ac01585350116377a0a8c0411b3a00740338de11bba01046ce80dd1bd602240a28dde828f003402081510822051c06e8da10a16061e0de8da2828f061c020825f003a051a12fc0690822010412f8e031b5e00bc967876921321e3c71282b90a3e387a12fc06917a21a9a0a8c00d008205440f1c24b01ba36920a8c78702a200740c3c29f1b2d05460208147853e36ba07fc019002e38ca069c06b04cd0036006853501fe00342088041036a051c0ee81f7007206ec00a810d04ba030455f8c0d03c6034c0d78b45042e0a2411682ed0bae11dc5e483d9068a291c1a383ff03ce42bc20c8a25143e409c3508a26828f03fc40f8041056203fe07f8535001903fe0068411008203fc075c0e101ba03ac3018f0081ff10440a88053030e051c34980fe830f0104166802700a610443fe820901160c820a8c041052a014c3c3807f8f5217443d0400d808201fc0a8800d103e003407d81bd0d1905ae80388812039003603f8041001a05462bc811588d2428c32083ff260a13fa006c07f0082014c00680e101ba045476a8603030d045602082cf02a23b9c77a825f197a16dc2808efd022a3bda0a8c1bd028701040b5400d80a601fc013804105ee0b343b487c10fba1e3c0068b4d24aa050a006c05305ca3f447328fe70b6e00340a842e585ca3f6c1738e6e85cb16dc18b823504cf120c13382e4862f3f5c1738e6a861300643c342e7801a318203fc36900fe0b9c40f8041060b03743d342e785ce1a340de80fb05cf01fc02080dd01c2002c173825f060a0c1e0de8efe84bf009c02081bd1df238c412f851f0916030466a4305808206f477a82b90603189c77e42e7804e01047748ee71de638bc313812f1de20ae477642cf80823bec0de8eee80ff01fc180881e80ff01fc17382ce8607019c73642cf80fe0c040ae407f8a1601fa133c45d08e501fe0208301059a009c03f876b059e1ff413380c51d95099e01382d707d6009c3b580c5004e1dac40d8fd71cc6099c0488b06859f1dac40d88071ff63f641678fe480ff0da41808041059a009c3b487c10f1e1f743b5882d0606400c7ee90051db239c415c91f71fe2003403f43038ed21f043c7876b0606180c7f0881b105a0ed440d8807110e) (q (ReplayFast.packedGroup 6 0x3b0c7df8dd501be141c59c9105053907e62fb8d0d03f2092e3018ebe83f3037c24d80d90daa20f40fc405f8c16183402f823f9f4207b63018fa480bf1834304801100be17dc11f825d049607b412b425d81be3b143148ec684af00d441e81f90935092e7cd86291f39017e2fb860d00be08fe686870e80bf004411f860d00be301c1ea405f887a017a11fc60d0c1201747cd40118c1a00440cdcfad0c063ec2008c0410022080c0ae819b0c0a08fc2fa85f7203e007c2cd8fe8847f18240088203047e17fc02086051e023a4c16980dd00ce31ca008c0030c12004483986051ed9004602080030c16004412b824b0085095e020815d0c0a40fc7809057005e0b4c06e806f18e500460ae860b049e095c00883ee84af17d4138824f800620fa125c02108b508fe017860b216908763a78f8a840300b456041e780063dcc0279086820b037c00c81048383065400041bd9f5648c47e041b7832a0e6a0d6c0010735051e00d8d30803f007c0a68201029a04d40a3804102ba053420881ad0716107c12541ad82ba010408883b8828f05740a68411074d007e0a68201035a05740a681b7008218140c787750bee182c22e8147003e0a8c1dc86f101be206c78386ff1ded051e3528146836f000c02084c90c0a06dc0ef880d0082051e0a38e34836f181400180410992051c6d341ad829a215c0aec003008505360698011029a000c021813b19de1814020815d1c6a107c1518da682bb000c06f8e930546107c0db880c829b1a740018043009e09a2008c0110201051e06f83b88203000c1e180428023004403680030086040409d86050082013c0a380df0445051e02790748203000c021813b0082040434b85f901be181c78886291df504ee35283b882031a9430280410956061409d814702023bda0a3c0410d723bd209dc0df0d72415a008c00300860044367411b80e2051a08ac0030dd5034e00183bc81a30384782405b80de016a066c3490359000e670850b006a000a02bc0dd01c23bd201acc95049e11ec02b89f4801b0fa455f8442800700d40068003103d003601a800d000600d4346400d806a033409a800c819b00d400181bd006a03ea050c019003a3622030cdfd002e39fa01ac1b500c21a6c01a837704ae08fc6be885d035e0f1419e829b04da0a0202ec0a104720d9c069403580c218b434d80d1008200d4234812f04e6466c38f835f13d2072a01ac0610d3606340688041036a099c02e8983006a033402e40b7859a097c6ce405d80ba06d406c826700c21a6c316804102760de413992eb03d20b7c34d8273016d01760da80d900ba018434d80d100820b640f383210f4e037c12f80610d3618b48ee837904e60bd40ae876b14de20b40ec81af048e27a4163873b0aaa1c3426d86492421017613380610d3606340688041036a01744c180cd006b065c01a40cd80be018202ec0610d3609cc02e8267008206d406c806103d20de434d862d06ce4bac16f80b7831a026e30a919b06ce18b411c803905e200542f8814d01360464238885480c704543ce80171c6101760da804100c2099c06c869b00ba0b6401591dd05ea018c05b878701be05b205bc1b50082018413380d90d36017416c802b23ba0bd4031878701be0b3c30186b91ded018e3d080cd0376001417e911d0f3a2c5400b8e3480bb099c030869b031a034402081b50236065c05b8983006b18543ba8bb3086200d43d793090a9601744078062816f046c03083670d3609cc13380b7001201841bc869b0c5a01040cb92eb05be15548ee82f501a20874510825d045a07040d787c10706327485e8be7013502de02080d1032e02dc3c3405f81421a6c16c862d06ce034c1b8873b06be217438683c52336260c2bb849d00be1fa433b411b81a2018434d82d902361ab2139c2dd148e0b12122c0a106ce09140694267a2d6018212fc0191a85095e170836283cf00bc0f3424586e20c4c42e42398622477205bc0ff016e3692030c061048a07b6318823f047202840d982e10b4e034c0f6836d04ea35f2122c061036a1b520fec37516f107a68c9813c83cf009c6ee41e386aa0da2046c469011a0ffc3f9817c837736840a1c0171c5d04be17783fa81cf2ed46a640cd803a00643cf40618a16018205bc0ff003a3632050c2dd03f9018605087fd01a2010403080b708621ad42f48244816f044c05b80a100821e9c02982090056345c06f8019011501860508061046902de0f180a180c2034405080b71076025c0ad40b78142033408980410206045406f87868143033403080a10226034441d8097008205b4068883b012e037c3b385d2814303340308113008202dc3ca855f014202dc03880410286009c0738f091c72079c0978bc91e1e08b410b818788ee05f2073c0d101ce02dc0a1802700e201040da825d0376180c16e8e35018204bc09b8f0708fe182c10b862b05b204b42eb85e1057a125409e81751a1d050e020879c816f07a401581868143010405081431ddd028608980df00e202847018e8520aa009c00c80b70ed21f3412e8b770121028605080df0ece3622122c035031e10c45d9860b0d6a1ebc29f84a10835028601380a0845f38243018e0680c7018c3fb41e981be0c243d1418781be01c405081871b260074045418781be13bc30182eb003a363a082c4ef05d5033608980d1043a) (ReplayFast.packedGroup 6 0x195402c808300f63e9402e8087026a37541538f8d0fc6065c72f80d784c60aa2043c55100b1017602c852d0fc619540418489054e3e3413181971cbe07bc02e8dd4810702947d88cb9037a3b0a03dc1ed1baa016403d86fd1f6101ee03d82a71f1a19540cb8e5f03da375413e82af003a3b0c2458263130619540cb8401010e08540fd85ed01ae1f8c1418a1b0852020c0e1407b80b219547cc807b0ea23ec203dcf9903da375402c82a71f1a01ec3f18071005a16141228fbe83db01640f6805904de3ec405280290caa0a9c7c6848305722282052c0e101be3e640528ec284df00a402c8655054e3e342bc8cb90fc63b0c2418019114206f606e87511f3101667e082a71f1a01640de8fb101c2037c7cc8ec31a323efc0bf87e30a6a09bc7d241bd9f820a9c7c6865d0fc606f41a8835d1f32159437783191f7d06f62088fa5054e3e342b184410cce15541988fbe80b306f47d880590cba1f8a02cc4111f4a122c01682a71f1a01b432a80591d86228400e82b0837b0afc6ea82bd0a1606f215fcfc1054e3e3415f87e30abe01242a48fa501d23efa15fc65501190af632a82b9802e0ac60cb8e5e854f33841cd40ef81c21d943c98cab14ee03ba14fc7091f150a76070813a8537180c7d6409d806607d46889307062a4b1c04e82c8852b00dc08f811d02ea06fc13881e8844f00d4032822682f305e40ab4055800230a40f98d23085a10bc96c803b0c260a546928ccb13d21f6423b86cd00aa0fd214ac26d00010a264fc845e844f089c029427583e618b436589e90a8509c68ad89e9031606ba0a5c21708ee045a04fd15b043d014601b8015013e4c1c028831503d24b040a586ee84db348c2178c2903e610b401b818b02d205d418d83f504d3149408f4051800e4c1c08581f5254e01442fe412182420bb20ffc469022e02320cfc01503fe1a6451a84f719720dec65e857d0ea2067c0d9875316a24b440ab82ed04f60e7c149419f8c5a06e42d58247033a0b7c3f6814b037e4b02058c7050161024e983819f0125099e84a81b3049a1b2a067c5670a22033a12ec1bf0279096e3e78000843f09dc111818b1689045e111821f049a31a2066c117023e336c1a280cc844700dc58e827705e20c2c1114239801e4bdc08b4233941e294450f8a7e84631a6c11c827313d1088e30682770d960752107c6650525080e221800d05da081c5a241e18022096a0dfc345069242520cfc1f113d21b2c3908a96833b291c18d89e883171b2c4f48b2a82bf26ac000414d83ea3254095c1f5010d045613b8c29042e07cc23b871f13d21942067c69910e2139a03dc52d1f3101ae001843280bf000c027804280970ab400f40118c12004402f812b009601ac12e807b0c0a033c36f804f01be0124844407b8022017c095804b04ba008406f802f00f6062c30482030022017c095804b00d60974067860500ce3a62067c2d301be31bc06787dc80d7017c0ae80110096037c02f812b005e182c304804f00d6181408a814d1fc23fdc7fc85070abe083c11882e8822b1814035805f009e004409586090bee1d3c80b902b0c5240a2035c60500be080c00f85f700d639a43a78e7680d70044095804b01be008412b404b80be182c035814d00be012c2fb806b022a01043028ed10e9e3b82035c04b0406017c2a8812b00820044304825d00d606741328ae7037d01ae03586051e1501ae07081bf03c23c341198e34809704ac02f8041000600443058609009601ac021804f02be145c02780e1005e01c40cf817b1e29067e302855f06ba0fcc785415f9db23b5c768819f1d9901ae020806b029a115a035c003029a3a92025c05f0256010400886090bee012c035815f0446097e302807e844717dc3a7415f8006057a035c01102560674304805f0096010400185f700d6057e3a78ea680d7182402580410bee17d40af82230a2e141c0208b3900d62094853860518421cac71a4223809e088a0afc04f0082057c3a78ee482bf01040af855f0b363b720afc507005e010426e91cf104a006c8538c2108460fec22e84a51b460ea40af8edc833b182402f804100060672025c0410006012c0cecf0b0c0a3ad2025c0e1005e010400185f5037e012c17e80650fbe1dac0ce8042837f0bfc28380e1005e06fc8fe87c10f7e43b4867886909b2137488086bb0d7a0d4435486f507223c4a095c05f0082000c305812b0d863aa2095c05f0022182c304825f04ba1a0c305802101be099c169860518de40dc09587dc84cf182c13385f70c0a1d3c8054267803e042212fc05f0006010c02f860b04060044304855101be1814824904b1cfe08cc17c8fd4846708cc3cd801e84bb057402f425780ce051202fc60d00be0e6a10ecfa10c0a3c6a02fc05f0a1618343f141ed8aa21f8a02fc0110c161824306805f043a095c0f6421b80e2038410d42578c1a1824305801100be0874394801103f2017a10ecfb71f4207e607083d4819703841ea8fb680bf1834305823f00be183430480110bee08740658d0d0e05032e2fb860d0c12087430581f90bea032c12b86031ba9095e304860d06f2477417a8729084e00a42839197100621a41c88acd01be3b0a10ecfb71ba23e547da8d0d1d7e0ce4038821c81973e6c6e48ebb180e141c00c84a900e201ac7c280cb1cad07e638785f71a1a08fc0fc8fc11f6a)))) (q (q (ReplayFast.packedGroup 6 0x4d410183d9001a33840088035032209e45a88163037e291c00186e300b20b640b3862d0a8e0fdc034864b00ae1c0433d88851046047202bc011052619948e18501034e00943018fad1f2a03845db40538c5a021408a8053010a18344d5805704e213ec04d8c7b03120fea02bc053010a18344d580930aa218b405a87af0466089c01a849d22c2099c165805701f602ec07140e5814206ea071c43507a200945a680a10285015e049808500a602d42a887af046618344d58ce100ae02ee17a829480af1ebc05a82330c1a26ac229862d044e00d4094849d005a458413382cb01ce357c2dc8057090a03e43de80e3114a03140868781103e0804060807f13da02ec51b89e5147602e413080e50dba16ba07cc0eb005a03e40714057805a049c071805701f30ad45a687df01fe0bf43d04053810a18344d5809308a633842a883ff07fa2cbc2388423044609dc01b814b00a62d141388267087607641658a0705ea03e40ad802d01c6049c02b8b4d02c200647184127a02a07743de816a81f30ff421180f9147a03ec0128435169a058400c8e2e81f328f41e84085806e021204dc27106e603e2042c197010a17dc68881f303e21fb4093847108ee2a2c13a83d7018e026c975815700d221543d6409b810a34440f88127151609d423881f30fda026c2fb89ab080203e41fe8335199503e62388a310aee05e439e80f9052619240d94127810a34440f881f30fda026c2fb84010c5a0ffc1fd87cf18b602d413a864b018e1bec0ab80f5199503ce05a87ce81c703cc11780e303f206c2079c1271c41026e04d80850bee26ac07983c903060152093c6031c2d03ce04d80850bee26ac0cb80f31bfd026e04285f7032e026c079c03b1a4630a4217842d18b607cc0f8806904ea1fb41eb80c702ae09b497540c787ae0f1c4fc409b8aa2056c04285f71356065c6708093024e03ec11a85d301ae04e40708140810b026c1eb83d907b60dcc063818d19c2065c2a880530c5a431c0498453010a1e2c093813101c200b406283d504b21daa042c09b07ae0f641ed8373018e063467081970c5a431c2298093010a180c0a68fd50ba603ec6fe80f3207d053651e814d01c6063c70b414d947a05340c78ff707023a620a6cfe907023a4a042c09b07ae0f641ed8373018e063431690c7032e33840498139010a3a5407183811fd904e62e9823501f641046ff80f381c2035a063c62d032e114c049920b018e260c17680f3027201a416f40858c5a431c0c68551050633840cb809308a6026c3768a3d114a03143b6818f20023a7c0428381029a38820c7c3730a0e177c53c845d0aaa0fec389871105be151c18d81750e7a346c687418d99c2065c2a880530c5a431c049845301360dcc0ad868d005a1e5c245818d1d1a416c830906b01c228042c78d7b0aaa38243888649021506360cb860320c6415c74486430566005c77b814d1c0d026e0c6809304e2099c55f8a4316a2026c0b1c71f0c9204ba04dc62d031a026c24b83fa813709c40cb818d0c5a024c1338abf14860d14863845308e2026c38587470bb21ad4063843a8137114c138818d0126099c55f8a4316a2065c1f092eb013600dc147409b8c5a058c16f86491495024e34d818d0136183454e8093000105464f486cb035d026e04d90b30d1e0d9c01a815081371a6c0c681e122d6185404d862d157247741bc869b031a07840c7916b0e3e03dc0de806907ea1c4c16f827b0b9203cc01c8118837b10b467c409b9572477419d862d06f21a6c0c681e1031e1c848b582f3006a058c975847105be01a48c9809a831f0aec364870c82c704bc1ff859917c505263018fa0826f038415240d984960162067c05901b2033c096c6031f65033e34c8059157a092c33f8603073600d4009801d019e0adc238868901ba1f641188f9481b3104434c818d0caa4b5c30a408580de00b4241865504c60fb4109822d03662d44176839f073a32045338b33010a058a052c41101f5021e3018058810706bc5a8820680f7007c7c84069a33635d202ec48904c604da02cc0831f4a017479280591f7601a42db8fbf00f63ec4052855107aa1f8a03dc069010e1bf46ea406981063e9402e8f25054e3e340898e5f00d201ec7d8865d0fc616ec0168ec3018a00743b5812d01ba3e6203dc2a71f1a01747928fc100f63e6410d850b0fc501ee0418fa500b23eec14b8fbf010e3754151807a810f020c7d2805d1e4a01647dd82a71f1a00f406c80871f82078c3f181491f62086c7cc82970c523efa0a4c03d00ba3c9402c8fbb01063e9406c808703c61f8c0a4812d1f3203742dd8ec2825b017479280591f76001c34e827305c202b609682f1062202b20a4c0831f4a017479280591f7600f406c808703c61f8c72f8017054e3e34034802906fd021e72f8017054e3e340348029010e3ec465c8fb50292330425441499d86017479280dd1f320d9c0a8408780b23eec02e8f250b6e3efc0528880810701647dd860b031e375401280591f76085c02c8fbb0c16063c6ea805d1e4a036472f8017054e3e341aa87e300e2020c2088fb101163f04315847723361c7c1ff864b0ca213b41168039054e3e3402c8fbb06aa1f8c03884111f62022c5db8b9d1f8214041a8820f2381020e2088fb100b23eec06f81491d8501ee31487e280bb18147da40598736) (q (ReplayFast.packedGroup 6 0x2c02d804d036e001409d801b08220422026c05b000a004c005801b036e04ec02680690cba194a034c02f000a006c037848502f60cb45b3405b8026002c00d8073036d00660db800a80270704005c01900b602c4006801900020214005801306160c6c0ce817d00d211c454581250bf628d40698772802700640098001006e0054032808d001a01ec042801b08220a5411e8501014200b420692c1100205c48a380bd103e0296131878a811b003400c80130002006c00280370172021407e808d052a0284960817504ce2afc13f81d703a207cc52140a18a8a0972046c02d006e0054032807b02260bd418d826705960ad45a687d70fbe03143d080b70f6a21243f5872704c64bf2042c00d00f600dc00a84110c56183407380f904ee0f845a2847108ee062c0f48085186a023408c8aeb19fa036a046ca290a36203c8d7867a810b106407f8192802700640008019014a00dc208800d000a016c089801500ca03f4072808507a200941528012810b006c208823480f7078c046405b803202e400040198822006411f812f0033057400c83a1001a006c02c87e309361c3c002821500ca0e6c3018f8b19f61a9a00cc01900821c3c02d804105a216ec3f1405b800a13e4597804100360b443f1883d001a126c20880851f0e372c72c86a7002e066200cc00d0036104432e801900f600140ae87e31e36126c7c38ebd0126372c038835d01420094142401982ba003400d87e309361c3c002805b0226059c08180191b8d040e3718005030a1a9a02dc0050fc6016c29e839305aa089205cc1f5192a482c5a3814b024101ce00f925e809b01040a340198052006c03785bb06fe006475c4013a09610443019054801318140f3400582860014009865d01c616ec00440138286004c00240098286001400480138296002e01b80fc8013050c00180a6800b0374208816d0cba03740818143029a01cc00180dd009a121406e8143029a01cc009800f0016002400280e717822d140ec81331b4e38d406088a5147a0d6405c84e102e21562099c6030f3a054c71c401381ba006c3d3865d0286000c06e813301c63b040098155093504ce32e80dd0206053416d8143001e067c06e814f026605561ae875e829f3c1c3018f0e829b19740a1800301ba0ab44fe80e3029a01360268e28829b088464a8c6506864594176414b8cd226aa042c4d1008202120a1c0010736010c06e8607006103f6208861909f20ff4262843b04222c0c14680fc826703743ca40d38a3615c4275407b8036104403d8fc280b7006c0358f16806318140208f088037053c0a58139012e010403c805b0036008400a80311b55016e04b804101a6052c09c86050d0a025c0a1805b0265052e3038138829318dc02340d381a6025a0a1c2f902831b3c09cc15d012d04ce04b812f800605940214027804e296a094c0df1401049e2a8821880ff037403f410f847649d40874047812e049c001832f008d049e04b80030c0a011a08bca0d13b50456340887f02c1041e187862481ff146c08e4097812e0a9c03c8037243d025e00082a6807300e404b8014809b01643018ebf01ba0164301806f005a013475f40fb843e000207cc117000103de21a8154818f0f6406340e784460002071c0030fc5024600b8090819f17d424b40cb8002071205dc1f519c9029e208823e814706ac0ea81cd03a5026e0108236812700d410e4085820e104478d408384fe0742034c1f1035d0116000824d07a6184c01d819d090207cc144400d80be06b4001800d082201a402c8045029101a60068cbd0afa32e434c8ce1012618b41bd8453032e06e439085ab05be1d4c1b9824704ce0bc4365827f067600dc0e84045801a000c009c551019e1f8a006cce10006154404980530fc60034022816700b2004c034809b010a028c211808308e2132c1ff917709da08b43018fad1f1639747ca8dd1002e03840148761034a42947db82130b6e0a7a041c003008a28c41ff845d0105028e1fd83fd08e228c204dc1691306076a042c05300060164009814880d3004c0298003001a01646708551008a1f8c04985db0bb201a421d83fb08ba0524041cc1d00b212143018fad1f1639747ca8dd101c2228a034c00300a605dc009800d00b215443f180930522149c0a486031f5a032c7ca40578be2191c0414013801a05a407b81bd07ea05dc009800d02d206f407b83f500a61f6c0498057064600e41344057801a05a40de80f707ea291c0df8084802700340b481bd01ee0fd40348093026a011402983d907b60dcc39e81790886081c14985b90f4a06ba006c053001a029c001805900ae11746708551006a1f8c04980a30b6e004c04d8c0701760074016848507aa31ac7c740bb8bbe3b12051c00301361ec4125801d0c063e2c7d982af1f29026e001829a80af015c00680530aa2338431683ff07f6151c034809b002229f42db812f0f5e4b7429585a30ca2028c21d40a7800608fa051c62d093a028c149873b13d205640998a470831028e1b98701215e19ea04dc05707fe18b409785a3014e194202bc5e308e204ba006c1bd00ae024c09a80530c5a080c0068b51148e06fc34881630c9611dc01c811d0dce021601c834a80af024c09a80530322080c5a8805707fe347c23b8647050e0fd202bc1910f5e015c40780a280af13b402980930aa2) (ReplayFast.packedGroup 6 0x48c04c905c804f0014782809700063db401080dd003200140018f6d009e41f46ad8d5d01e2142c82e401d803a009c002800b000e093c04b4027803a008c013800508b5009e003809700460bfc00e80dd05a631dc15a90cf004e4b840034027800a037404b802b181e211c6c6401d800e025c001801d004e068402140278016001c04b80030f6e008c1c78110803b00740118027000e048c00c800b0c0a3b840038097005e01f42534027803a008c00580270cae001c04b802b009e1814018806f011500c6005902a804f0014005825e804704e4003401d800e025c0018043000e038404b82ff001600740bd8065004604d400c82fd0fbe02fc07681488047001c04b80e102f6009c17f802303be31dc01880990032141c064403180ce105c7184023800e009c0118670804f025c09182650031008e04b80e100de05ea00ec023000d002e003800b0037004c04b805f0036000c02181230c0e1b3c018802b00de0084061401b8006094a009c007012e000c02180050bf1002e00380190016006c04b80030086181c00e86cf024e05bc009401d812e010477d80ab1b55006e00580070032001404b80030086181c020805f00f2032c34b82151c1e38843148e228017001c04b80410016025c00181b5019617ec0fe82fb05320a0497981ce8017001c00580970006010c00c8637012e0bec12a86bf004d002e00c800b012e000c0218607254a0504018801380fa18143038097005e000c0028d471446155423f85a9025241c2005c0970006010c0ef803d024e181c83384170409002600180410991001e0028321001210cc00180870866004c003860303fe3f92003c43300ba00140058019002610cc229800703ee006c283801d1d9a00b401a822710be399200ec00500160064003801308a607dc00d8603005a141c2348b5f1f99006e76b8fe7099e0944737801d0289004e21e80070866002c00c86031daa00d4113802d018a037c4318e6c800f002c21980130032000c301800d041207ac3148006802710cc01a84331a5a10cc00580190c061ff440f83031cda03840a280170256379a005c04b0086000c04386131852002c0f9801309ae018418a859f0585004e0708c2903b2348c21192d90c06379c44481611cd9002e61481f303e200ec3099155022e30e4504400980963ccc0018051006e00241ec83e907c207cc18580e7010500260258f330006014401b801500ca006c03583d700263fdc0058fc90012041c04e8ff51da2167c6f183390c26006200dc04b1e66000c028802d004a00641e98de2801703840258f330006014403580131fee002c30980191af60f542348fe08017012c799800300a209dc7f9831b006e00540af8bd91996031c6f182550472047c09e850100e60064005801b1cd101ce24583d503de30547f08e69099e3fe2009c04b1e66000c02882771fe60f5c01b801500ca18441a6813f02be332c7e485010a52149c6f180e10032004c012834f16be118c7f0406b80963ccc0018051006e0054032806b0c26184400c8ff7005a141c01a8e6904e2217c768406b80963ccc001805102be378c01280351fea012c799800300a200dc00a80651cd2005c0358ed101be13bc5db850113d2099c0d782cb0d9603bc1708fc880d7012c799800304e20142030c31505c20b0a025c195086500ce00680a9028a006608080190002087200cc01900f6174a00cc003047e0014019807b00d6012c0309009003226ac5e08611201a4044006817f20250186025809d00ba01ac030808d00e6180c6fe904b004a0414042407380f6027402e806b0a16046c6ff9055004a020406f8072810b34b477540739a5a3bba030c01700f637fc301806080bb4c1c54e836702a1012e285815a80670ab4025803300e60062019c08d00960384156806b0a1601ec08d8019006607d45e0920b1356042c05d85f5045a091c1ae8beb001a41446b4845d07fe2fd4325404b8a16000c3f1800d0095006600c8085000a142c8039009002e01ac03d811b001a404c2af8025018201748068081013e03da040cac10101021600c801700d6142c03d811b011a0214006903d004a04da046c0050d5902160028019002e01ac285807b0236038410d808508ba0ffc276800d02fa08b408a80d7004a07648288285215a42540088351087e028c007856a810b006403580e1002e142c03d811b010a0094560828510360d441068091088d0066002806b0a1637e46f68dfb04360062025c00500d6000c0258f9e810b0384340407b9112000c049406b80d608d2039c2a302b501ae080809680d3003424d405b813a0002029c0050335014604b8f8a809b27a42e881868097086c24d403f800a0374068401b89020764587825503de45ec0b04019800a00040298e0280270cd4407400b83ca00ec61487390d96287406385250636047a004c2e3020d001e7e6808f00b100160038a5d0009001e00380090002001e00380050016012c32e87e300b20034002800b0096126c09686030aca3eda003c0050d3a004c00382e104e600340564013800a002c025839a8017002c002869d003601a40098359001200fa009c01b082a006c035400b825e029c000800980a20016009801900b60134005802f00e6007c002821500ca181c004835d0a3a068a039c00b00d3065400d843280b70594005404d8026))) (q (ReplayFast.packedGroup 5 0x1114409884900b2180c01a80571f6e374472e801b05b23ecc0348617000d006e003800100da038c23f844510221df42fd8717001a1ada00ac0090032003c00a85f7084210742a084770d990056004801900060004071800700b2014c30182d91f6e3ecc006817f0935004e0028038801300240214011809201a2004c0090017000c00080528013000c0008059105200040048003000218a403440098a16038a000c00100162aa40fa80950011002e00a80011a5a00d4005810d0362030401280070002456c07d8d2d0f16098c01b921f00ca0a2c136823d0d1a229c00c400b800a001c000915b01f609c401b8013051600341368175052a00649608501005a002c51e8b6114f203d422e855502ae2d7c1a886670261002e003879705561faa004c0050012004c00089ab2416016c0058b1100222afc39b4015800200dc0098015008a0934073801b003a11c423b802104d60ff2010c005006e004c3d791a109fe203c2a5811c803b001400083fb07fe033c079401b800a058c31f86490c8a20ba00ac00116a200dc00980cd03d204742e5800d02fa11dc238818080270c540028001002a30a40f981f10076184c006801b00262fb434f8249063a013200dc055002b000400a819d0215005618a8001063609c44448001006e0054032831b0616008400e8019036204344f4815104ce00a40d7839f03b2072c346824306fe109c00d4021803a000418a831b004209c40004021806a1ef200ec01d055a006417a80010042008c165833b05da002c5a281c9038e005401382b500ca1f740c28cfb006a11a40314027800a0ffc05a825a804700040ce81b2803b0074010c001063609c200ec00501d5006e002807f00ed004e16c8182801702745a382ed241500261058007800e025c0058003077a008c3038007012e008c02780750026038400d8019003a02ac004825702e5007600280070036006400980230042004400e860520c207ac1504021800e025c093801b0032008c0098607009e01d4070802100de019c7464021848201e431880970082011c01082d3009e01d401781b513ce0d44114810f0455006e00d8006803b001c04b80410016009c00e8007012e000c3b14027800e025c011804f0056006400e803f004e012c16092e1006201e401e80891e2900c601f8097003200bc16086051e160b4c0198e8f1c1601e401840339d32019c019403180ce026c1a880308097001c1c78416807b00841698097009e00bc037809b06a200c40448e248063025c01787690f72077c580882b035100ae00380970006010c0038123003a026436f4027800a00740058007012e000c8118f6d004e) (q (ReplayFast.packedGroup 3 0x2402180e9001e002c000850b01c601c40018dd11cba005c00680d50935004600580430002142c071801900060042007c0350085002e00580428013010c28580010012000c02c8015002600340074013800a000c000829a801f001c000800309360ffc276801900da038c009801d001e00d40be822d00422dfc8df8827105a429400d821301661daa010c0190006000402c80df0496001c0be824d045a000407180030936086c2af83fb085a0ffc51884fd0a4a085c39180cf21de1084325847f0bf602bc68680a4803b14ec00c401b80021e6200ac009003214ec0048019002600540038001000601b4071845d08fe) (ReplayFast.packedGroup 2 0x6002400380050002002c35283b901ba18140208f00801700040018009053a001a004c001003e001a000c001036e000e00580430002000c004800d01be003c68c80d8801f002c00680e100860004001870e801b004400680430002000c043400d800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37832 : (runProg 6 (evenMask 217) (s37832,get4 s37832 0) p37832).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6667 := (m.poolC false [51, 58] [63] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h7 h50 h66 h75 h77 h98 h116 h118 h122
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u73 := (R u77 (R u75 (R u65 Z443 65) 75) 77)
  have u11 := (R u75 Z512 75)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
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
  have u54 := (R u118 Z2734 118)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s37832 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,(R Z7685 u122 122),(R u1 Z3 1)⟩,⟨(R Z1037 u116 116),Z4780,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1765,Z5862,Z1765,Z1765⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u114 114),Z6854,(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R u113 (R Z2521 u97 97) 113) u114 114)⟩⟩,⟨⟨Z259,Z3878,(R Z7838 u116 116),Z259⟩,⟨(R Z1199 u71 71),Z5227,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u7 Z1981 7),(R Z6210 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2862 u54 54),(R Z7006 u122 122),(R Z2862 u54 54),(R Z2862 u54 54)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4222,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1378,Z5514,Z1378,Z1378⟩,⟨Z2189,Z6488,Z2189,Z2189⟩,⟨Z3144,(R Z7272 u116 116),Z3144,Z3144⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4502,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1521 32),Z5716,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2342,Z6717,Z2342,Z2342⟩,⟨Z3378,(R Z7565 u122 122),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3675,(R Z7715 u122 122),(R u1 Z43 1)⟩,⟨Z1082,Z4821,Z1082,Z1082⟩,⟨(R Z1817 u97 97),Z5956,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u50 Z2644 50),(R Z6881 u122 122),(R u50 Z2644 50),(R u50 Z2644 50)⟩⟩,⟨⟨Z293,Z4006,Z293,Z293⟩,⟨(R u96 Z1238 96),Z5330,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2027 u71 71),Z6376,(R Z2027 u71 71),(R Z2027 u71 71)⟩,⟨(R u50 Z2957 50),(R Z7035 u122 122),(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z565,Z4286,Z565,Z565⟩,⟨(R u75 Z1406 75),Z5547,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u75 Z2231 75),Z6532,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨(R u118 Z3193 118),(R Z7495 u116 116),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R u50 Z899 50),Z4578,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u96 Z1559 96),Z5751,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2385 112),Z6755,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3451,(R Z7599 u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z158,Z3760,(R Z7779 u122 122),Z158⟩,⟨(R u118 Z1130 118),Z4886,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1886,(R Z6018 u122 122),Z1886,Z1886⟩,⟨(R u118 Z2770 118),Z6947,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R u7 Z354 7),Z4082,(R u7 Z354 7),(R u7 Z354 7)⟩,⟨Z1293,Z5371,Z1293,Z1293⟩,⟨(R u112 Z2064 112),Z6416,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3032,Z7223,Z3032,Z3032⟩⟩,⟨⟨(R u77 Z647 77),Z4354,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u96 Z1446 96),Z5576,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2273 112),Z6614,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3258,Z7515,Z3258,Z3258⟩⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z4666,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u96 Z1601 96),Z5786,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2429 112),(R Z6803 u122 122),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3505,(R Z7631 u122 122),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3832,(R (R Z7805 u116 116) u122 122),(R Z191 u66 66)⟩,⟨(R u7 Z1162 7),Z5078,(R u7 Z1162 7),(R u7 Z1162 7)⟩,⟨(R (R Z1950 u34 34) u54 54),(R Z6080 u116 116),(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R (R Z2810 u51 51) u53 53),Z6971,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R u1 Z426 1),Z4150,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1338,Z5407,Z1338,Z1338⟩,⟨Z2112,Z6450,Z2112,Z2112⟩,⟨Z3077,(R Z7242 u116 116),Z3077,Z3077⟩⟩,⟨⟨(R Z694 u13 13),Z4430,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R Z1490 u13 13),Z5669,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R Z2318 u13 13),Z6652,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3321,(R Z7543 u122 122),Z3321,Z3321⟩⟩,⟨⟨Z993,Z4735,Z993,Z993⟩,⟨(R u96 Z1648 96),Z5830,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2477 112),Z6822,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3566,(R Z7661 u116 116),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3654,Z7698,(R u1 Z9 1)⟩,⟨(R Z1041 u116 116),Z4784,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R Z1788 u33 33) u51 51),Z5866,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u113 Z2612 113),(R Z6860 u122 122),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z263,Z3883,(R Z7842 u116 116),Z263⟩,⟨(R u32 Z1206 32),Z5232,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u7 Z1993 7),(R Z6222 u122 122),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u118 Z2869 118),(R Z7010 u116 116),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R u75 Z546 75),Z4238,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨Z1390,Z5522,Z1390,Z1390⟩,⟨(R Z2212 u11 11),Z6500,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3151,(R (R Z7280 u116 116) u122 122),Z3151,Z3151⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4522,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1531 32),Z5730,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2351 48),Z6722,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3393,Z7570,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3703,(R Z7721 u116 116),(R u1 Z92 1)⟩,⟨Z1093,Z4825,Z1093,Z1093⟩,⟨Z1843,Z5974,Z1843,Z1843⟩,⟨Z2648,Z6904,Z2648,Z2648⟩⟩,⟨⟨(R Z298 u66 66),Z4026,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1245 96),Z5337,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2032 48),(R Z6380 u116 116),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2962,Z7206,Z2962,Z2962⟩⟩,⟨⟨(R Z588 u11 11),Z4302,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1418 32),Z5558,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u75 Z2235 75),(R Z6578 u116 116),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3232,Z7500,Z3232,Z3232⟩⟩,⟨⟨(R Z904 u17 17),Z4614,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u32 Z1573 32),Z5765,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2389 112),Z6760,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3456,Z7608,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z162,Z3820,(R Z7785 u116 116),Z162⟩,⟨(R u118 Z1137 118),Z4900,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R (R Z1897 u33 33) u53 53),Z6034,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u118 Z2780 118),Z6952,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u7 Z360 7),Z4098,(R u7 Z360 7),(R u7 Z360 7)⟩,⟨(R Z1306 u73 73),Z5377,(R Z1306 u73 73),(R Z1306 u73 73)⟩,⟨(R u112 Z2071 112),Z6424,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3043,Z7227,Z3043,Z3043⟩⟩,⟨⟨(R u77 Z654 77),Z4378,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1456 96),Z5580,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2280 112),Z6622,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3264,Z7520,Z3264,Z3264⟩⟩,⟨⟨Z971,Z4686,Z971,Z971⟩,⟨(R u96 Z1605 96),Z5800,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2433 112),Z6807,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3521,(R Z7637 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3855,Z7813,(R u1 Z200 1)⟩,⟨Z1170,Z5109,Z1170,Z1170⟩,⟨(R u118 (R u98 Z1956 98) 118),(R Z6092 u122 122),(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,⟨Z2827,(R Z6976 u116 116),Z2827,Z2827⟩⟩,⟨⟨Z472,Z4166,Z472,Z472⟩,⟨Z1354,Z5411,Z1354,Z1354⟩,⟨(R (R Z2134 u73 73) u97 97),Z6466,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R Z3101 u122 122),Z7258,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R u77 Z703 77),Z4446,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R u77 Z1500 77),Z5696,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R u77 Z2330 77),(R (R Z6664 u116 116) u122 122),(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3326,Z7548,Z3326,Z3326⟩⟩,⟨⟨Z1005,Z4752,Z1005,Z1005⟩,⟨(R u96 Z1652 96),Z5834,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2481 112),Z6827,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3591,(R Z7667 u116 116),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3661,Z7703,(R u65 Z26 65)⟩,⟨(R (R Z1064 u17 17) u53 53),Z4805,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1797,Z5870,Z1797,Z1797⟩,⟨(R u113 Z2616 113),Z6867,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z269,Z3974,Z269,Z269⟩,⟨(R u32 Z1216 32),Z5277,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2009,Z6350,Z2009,Z2009⟩,⟨(R Z2891 u116 116),Z7015,(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨(R u75 Z556 75),Z4254,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u75 Z1398 75),Z5529,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨(R u75 Z2219 75),(R Z6510 u116 116),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3156,(R Z7290 u122 122),Z3156,Z3156⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4538,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u32 Z1535 32),Z5741,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2361 48),Z6727,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3399,Z7579,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3716,(R Z7730 u122 122),(R u75 (R u65 Z116 65) 75)⟩,⟨Z1100,Z4868,Z1100,Z1100⟩,⟨(R u98 Z1848 98),Z5986,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6909,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R u7 Z310 7),Z4050,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1260,Z5353,Z1260,Z1260⟩,⟨(R u48 Z2041 48),(R Z6391 u122 122),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3005,Z7211,Z3005,Z3005⟩⟩,⟨⟨(R u75 Z594 75),Z4318,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R u32 Z1425 32),Z5563,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2247 48),(R Z6590 u122 122),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3236,Z7505,Z3236,Z3236⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4630,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R u32 Z1577 32),Z5776,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2404 48),Z6793,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3463,(R Z7615 u122 122),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z177,Z3824,Z7793,Z177⟩,⟨(R u118 Z1141 118),Z4942,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1906,Z6050,Z1906,Z1906⟩,⟨(R u118 (R Z2785 u114 114) 118),Z6957,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨Z398,Z4114,Z398,Z398⟩,⟨Z1314,Z5389,Z1314,Z1314⟩,⟨Z2083,Z6434,Z2083,Z2083⟩,⟨Z3047,(R Z7232 u116 116),Z3047,Z3047⟩⟩,⟨⟨(R u77 Z664 77),Z4398,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨Z1466,Z5585,Z1466,Z1466⟩,⟨(R u112 Z2287 112),(R Z6632 u116 116),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7533 u116 116),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z983,Z4702,Z983,Z983⟩,⟨(R u32 Z1627 32),Z5816,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2437 112),(R Z6812 u116 116),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3528,Z7652,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3861,(R (R Z7820 u116 116) u122 122),(R u1 Z213 1)⟩,⟨Z1185,Z5176,Z1185,Z1185⟩,⟨(R u118 (R u98 Z1962 98) 118),Z6182,(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨Z2834,Z6981,Z2834,Z2834⟩⟩,⟨⟨Z484,Z4182,Z484,Z484⟩,⟨(R Z1358 u122 122),Z5415,(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨(R Z2162 u34 34),(R Z6471 u116 116),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3109,Z7263,Z3109,Z3109⟩⟩,⟨⟨Z724,Z4462,Z724,Z724⟩,⟨Z1505,Z5704,Z1505,Z1505⟩,⟨(R u77 Z2334 77),(R Z6672 u116 116),(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3333,(R Z7553 u116 116),Z3333,Z3333⟩⟩,⟨⟨Z1016,Z4768,Z1016,Z1016⟩,⟨(R u96 Z1656 96),Z5852,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2485 112),Z6832,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3615,Z7672,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3668,Z7708,(R u1 Z37 1)⟩,⟨Z1070,Z4817,Z1070,Z1070⟩,⟨(R Z1812 u97 97),(R Z5930 u116 116),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u50 Z2640 50),(R Z6873 u116 116),(R u50 Z2640 50),(R u50 Z2640 50)⟩⟩,⟨⟨Z283,Z3990,Z283,Z283⟩,⟨(R u96 Z1229 96),Z5290,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2020,Z6370,Z2020,Z2020⟩,⟨(R u113 Z2936 113),(R Z7025 u116 116),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z4270,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u75 Z1402 75),Z5539,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨Z2226,(R Z6524 u122 122),Z2226,Z2226⟩,⟨Z3181,Z7490,Z3181,Z3181⟩⟩,⟨⟨Z895,Z4554,Z895,Z895⟩,⟨(R u96 Z1549 96),Z5747,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2375 112),Z6750,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3434,(R Z7585 u122 122),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3741,Z7772,(R u75 (R u65 Z129 65) 75)⟩,⟨Z1122,Z4878,Z1122,Z1122⟩,⟨(R u98 Z1859 98),(R Z6006 u116 116),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2724 113),(R Z6914 u122 122),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R u7 Z322 7),Z4066,(R u7 Z322 7),(R u7 Z322 7)⟩,⟨(R (R Z1280 u17 17) u57 57),Z5365,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨(R u48 Z2048 48),Z6402,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7215,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z606,Z4334,Z606,Z606⟩,⟨(R u32 Z1432 32),Z5570,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2259 48),Z6602,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3251,Z7510,Z3251,Z3251⟩⟩,⟨⟨Z944,Z4646,Z944,Z944⟩,⟨(R u32 Z1581 32),Z5781,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2408 48),Z6798,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3495,(R Z7622 u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z187,Z3828,Z7799,Z187⟩,⟨(R u7 Z1151 7),Z5056,(R u7 Z1151 7),(R u7 Z1151 7)⟩,⟨(R Z1922 u97 97),Z6066,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2796,Z6962,Z2796,Z2796⟩⟩,⟨⟨(R Z404 u71 71),Z4130,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨Z1327,Z5395,Z1327,Z1327⟩,⟨(R (R Z2107 u33 33) u57 57),Z6442,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z3051,Z7237,Z3051,Z3051⟩⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z4414,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨Z1477,Z5644,Z1477,Z1477⟩,⟨Z2301,(R Z6644 u122 122),Z2301,Z2301⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7538,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z989,Z4726,Z989,Z989⟩,⟨(R u96 Z1644 96),Z5826,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2473 112),Z6817,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3557,(R Z7657 u122 122),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z3868,(R Z7830 u122 122),(R u77 (R u65 Z237 65) 77)⟩,⟨(R Z1195 u71 71),Z5198,(R Z1195 u71 71),(R Z1195 u71 71)⟩,⟨(R u98 Z1968 98),Z6190,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2838,(R Z6989 u122 122),Z2838,Z2838⟩⟩,⟨⟨Z504,Z4202,Z504,Z504⟩,⟨Z1364,Z5425,Z1364,Z1364⟩,⟨(R u98 Z2171 98),(R Z6481 u122 122),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3135,Z7268,Z3135,Z3135⟩⟩,⟨⟨(R u77 Z766 77),Z4482,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u77 Z1511 77),Z5712,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨Z2338,(R Z6704 u122 122),Z2338,Z2338⟩,⟨Z3351,(R Z7561 u122 122),Z3351,Z3351⟩⟩,⟨⟨Z1023,Z4775,Z1023,Z1023⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5857,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u113 Z2514 113),Z6848,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3619,(R Z7677 u116 116),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,(R Z7686 u122 122),(R u1 Z4 1)⟩,⟨(R Z1038 u116 116),Z4781,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1770,Z5863,Z1770,Z1770⟩,⟨(R u50 (R u49 Z2524 49) 50),Z6855,(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩⟩,⟨⟨Z260,Z3879,(R Z7839 u116 116),Z260⟩,⟨(R Z1200 u71 71),Z5229,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨Z1989,(R Z6212 u116 116),Z1989,Z1989⟩,⟨(R Z2864 u54 54),Z7007,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R u75 Z543 75),Z4226,(R u75 Z543 75),(R u75 Z543 75)⟩,⟨(R Z1383 u11 11),Z5518,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2197,Z6490,Z2197,Z2197⟩,⟨Z3146,(R Z7275 u122 122),Z3146,Z3146⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4510,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1522 32),Z5727,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2348,Z6718,Z2348,Z2348⟩,⟨Z3384,Z7566,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z88,Z3677,Z7716,Z88⟩,⟨Z1089,Z4822,Z1089,Z1089⟩,⟨Z1818,Z5962,Z1818,Z1818⟩,⟨Z2645,(R Z6882 u122 122),Z2645,Z2645⟩⟩,⟨⟨(R Z294 u66 66),Z4010,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u96 Z1241 96),Z5332,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2028 u71 71),(R Z6377 u116 116),(R Z2028 u71 71),(R Z2028 u71 71)⟩,⟨Z2958,Z7202,Z2958,Z2958⟩⟩,⟨⟨Z579,Z4290,Z579,Z579⟩,⟨Z1408,Z5548,Z1408,Z1408⟩,⟨Z2232,Z6570,Z2232,Z2232⟩,⟨(R Z3207 u122 122),Z7497,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u50 Z901 50),Z4594,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u96 Z1560 96),Z5752,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2386 112),Z6756,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3452,Z7601,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z159,Z3762,Z7780,Z159⟩,⟨(R u118 Z1131 118),Z4895,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R Z1893 u33 33),(R Z6020 u122 122),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u118 Z2774 118),Z6948,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R u7 Z356 7),Z4086,(R u7 Z356 7),(R u7 Z356 7)⟩,⟨(R Z1301 u73 73),Z5372,(R Z1301 u73 73),(R Z1301 u73 73)⟩,⟨(R u112 Z2065 112),Z6418,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3035,(R Z7224 u122 122),Z3035,Z3035⟩⟩,⟨⟨(R u77 Z648 77),Z4358,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u96 Z1450 96),Z5577,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2274 112),Z6616,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3260,(R Z7516 u116 116),Z3260,Z3260⟩⟩,⟨⟨Z967,Z4674,Z967,Z967⟩,⟨(R u96 Z1602 96),Z5787,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2430 112),Z6804,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3506,Z7634,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3852,(R Z7806 u116 116),(R Z193 u66 66)⟩,⟨(R u7 Z1164 7),Z5088,(R u7 Z1164 7),(R u7 Z1164 7)⟩,⟨(R u98 Z1951 98),Z6086,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6973,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z459,Z4154,Z459,Z459⟩,⟨Z1341,Z5408,Z1341,Z1341⟩,⟨Z2115,Z6458,Z2115,Z2115⟩,⟨Z3078,(R Z7245 u122 122),Z3078,Z3078⟩⟩,⟨⟨(R Z695 u13 13),Z4434,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨Z1497,Z5681,Z1497,Z1497⟩,⟨(R Z2319 u13 13),(R Z6658 u116 116),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3322,Z7544,Z3322,Z3322⟩⟩,⟨⟨Z996,Z4737,Z996,Z996⟩,⟨(R u96 Z1649 96),Z5831,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2478 112),(R Z6823 u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3572,Z7663,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3656,(R Z7699 u116 116),(R u1 Z12 1)⟩,⟨Z1042,Z4785,Z1042,Z1042⟩,⟨(R (R Z1789 u33 33) u51 51),Z5867,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u113 Z2613 113),Z6861,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z266,Z3884,(R Z7852 u122 122),Z266⟩,⟨(R u32 Z1209 32),Z5233,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u7 Z1996 7),(R Z6224 u122 122),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u118 Z2870 118),Z7012,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨(R u75 Z547 75),Z4242,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u75 Z1394 75),Z5524,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R Z2214 u11 11),Z6504,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3152,(R Z7281 u116 116),Z3152,Z3152⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4526,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1532 32),Z5731,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2352 48),Z6723,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3394,(R Z7572 u116 116),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3704,(R Z7722 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1094,Z4830,Z1094,Z1094⟩,⟨(R Z1844 u34 34),Z5978,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6905,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R Z299 u66 66),Z4034,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1247 96),Z5338,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2035 48),Z6388,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u50 Z2964 50),Z7207,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨(R Z590 u11 11),Z4306,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1419 32),Z5560,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2236,(R Z6580 u116 116),Z2236,Z2236⟩,⟨Z3233,Z7501,Z3233,Z3233⟩⟩,⟨⟨Z920,Z4618,Z920,Z920⟩,⟨(R u32 Z1574 32),Z5766,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2390 112),(R Z6761 u122 122),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3458,(R Z7609 u122 122),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z163,Z3821,(R Z7786 u116 116),Z163⟩,⟨Z1138,Z4903,Z1138,Z1138⟩,⟨Z1899,Z6036,Z1899,Z1899⟩,⟨(R u118 (R Z2781 u114 114) 118),(R Z6953 u116 116),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨Z372,Z4102,Z372,Z372⟩,⟨Z1307,Z5379,Z1307,Z1307⟩,⟨(R u112 Z2073 112),(R Z6426 u116 116),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3044,Z7229,Z3044,Z3044⟩⟩,⟨⟨(R u77 Z658 77),Z4382,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R u96 Z1457 96),Z5581,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2281 112),Z6624,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7521,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z972,Z4690,Z972,Z972⟩,⟨(R u96 Z1606 96),Z5801,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2434 112),Z6809,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3522,Z7639,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3856,(R Z7815 u122 122),(R u1 Z201 1)⟩,⟨Z1175,Z5158,Z1175,Z1175⟩,⟨(R u98 Z1957 98),Z6094,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2831,Z6978,Z2831,Z2831⟩⟩,⟨⟨Z475,Z4170,Z475,Z475⟩,⟨(R Z1355 u122 122),Z5412,(R Z1355 u122 122),(R Z1355 u122 122)⟩,⟨(R (R Z2135 u73 73) u97 97),Z6468,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R (R Z3104 u116 116) u122 122),(R Z7259 u116 116),(R (R Z3104 u116 116) u122 122),(R (R Z3104 u116 116) u122 122)⟩⟩,⟨⟨(R u77 Z705 77),Z4450,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u77 Z1502 77),Z5699,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u77 Z2331 77),(R Z6665 u116 116),(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨Z3327,(R Z7549 u122 122),Z3327,Z3327⟩⟩,⟨⟨Z1009,Z4754,Z1009,Z1009⟩,⟨(R u96 Z1653 96),Z5836,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2482 112),Z6828,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3595,Z7669,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3663,Z7704,(R u65 Z29 65)⟩,⟨(R (R Z1065 u17 17) u53 53),Z4807,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨Z1798,Z5871,Z1798,Z1798⟩,⟨(R u113 Z2617 113),(R Z6870 u116 116),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z270,Z3978,Z270,Z270⟩,⟨(R u32 Z1218 32),Z5287,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2014,Z6354,Z2014,Z2014⟩,⟨(R u113 Z2930 113),(R Z7016 u116 116),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u75 Z557 75),Z4258,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨Z1399,Z5530,Z1399,Z1399⟩,⟨Z2223,(R Z6512 u116 116),Z2223,Z2223⟩,⟨Z3157,(R Z7291 u122 122),Z3157,Z3157⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4542,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u96 Z1546 96),Z5742,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2362 48),(R Z6728 u122 122),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3417,Z7581,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,(R Z7731 u122 122),(R u65 Z117 65)⟩,⟨Z1101,Z4870,Z1101,Z1101⟩,⟨Z1851,Z5994,Z1851,Z1851⟩,⟨(R u113 Z2718 113),Z6910,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u7 Z319 7),Z4054,(R u7 Z319 7),(R u7 Z319 7)⟩,⟨Z1266,Z5359,Z1266,Z1266⟩,⟨(R u48 Z2044 48),(R Z6392 u122 122),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3006,(R Z7212 u122 122),Z3006,Z3006⟩⟩,⟨⟨(R u75 Z599 75),Z4322,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u32 Z1426 32),Z5564,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2248 48),(R Z6592 u122 122),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3248,(R Z7506 u116 116),Z3248,Z3248⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4634,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R u32 Z1578 32),Z5777,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2405 48),Z6794,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3465,(R Z7619 u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z184,Z3825,(R Z7794 u122 122),Z184⟩,⟨Z1142,Z4971,Z1142,Z1142⟩,⟨Z1912,Z6052,Z1912,Z1912⟩,⟨(R u118 (R Z2786 u114 114) 118),Z6958,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨(R Z400 u71 71),Z4118,(R Z400 u71 71),(R Z400 u71 71)⟩,⟨Z1315,Z5391,Z1315,Z1315⟩,⟨Z2084,Z6436,Z2084,Z2084⟩,⟨Z3048,Z7234,Z3048,Z3048⟩⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z4402,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨Z1471,Z5586,Z1471,Z1471⟩,⟨Z2292,Z6638,Z2292,Z2292⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7535,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z985,Z4710,Z985,Z985⟩,⟨(R u32 Z1634 32),Z5823,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2453,Z6814,Z2453,Z2453⟩,⟨Z3533,Z7653,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z3862,(R Z7821 u116 116),(R u77 (R u65 Z225 65) 77)⟩,⟨Z1187,Z5189,Z1187,Z1187⟩,⟨(R u98 Z1963 98),Z6184,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2835,Z6984,Z2835,Z2835⟩⟩,⟨⟨Z497,Z4190,Z497,Z497⟩,⟨(R Z1359 u122 122),Z5416,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨(R u98 Z2164 98),(R Z6472 u116 116),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3115,Z7264,Z3115,Z3115⟩⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z4466,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨(R u77 Z1508 77),Z5706,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨Z2335,(R Z6692 u122 122),Z2335,Z2335⟩,⟨Z3335,(R (R Z7554 u116 116) u122 122),Z3335,Z3335⟩⟩,⟨⟨Z1017,Z4769,Z1017,Z1017⟩,⟨(R u96 Z1657 96),Z5854,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2487 112),(R Z6833 u116 116),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3616,(R Z7674 u116 116),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3670,(R Z7709 u122 122),(R u1 Z38 1)⟩,⟨Z1071,Z4818,Z1071,Z1071⟩,⟨(R Z1813 u97 97),Z5938,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u50 Z2641 50),(R Z6878 u122 122),(R u50 Z2641 50),(R u50 Z2641 50)⟩⟩,⟨⟨Z287,Z3994,Z287,Z287⟩,⟨(R u96 Z1232 96),Z5291,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2024,Z6373,Z2024,Z2024⟩,⟨(R u113 Z2937 113),(R Z7026 u116 116),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4274,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u75 Z1403 75),Z5540,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u75 Z2228 75),Z6525,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R Z3182 u54 54),Z7492,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u50 Z896 50),Z4558,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u96 Z1556 96),Z5748,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2376 112),Z6751,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3436,Z7586,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R Z7773 u122 122),(R u65 Z130 65)⟩,⟨(R u118 Z1125 118),Z4880,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R Z1869 u116 116),(R Z6008 u116 116),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u113 Z2725 113),Z6915,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u7 Z323 7),Z4070,(R u7 Z323 7),(R u7 Z323 7)⟩,⟨Z1281,Z5368,Z1281,Z1281⟩,⟨(R u48 Z2050 48),Z6404,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7216,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z607,Z4338,Z607,Z607⟩,⟨(R u96 Z1440 96),Z5573,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2260 48),Z6604,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3252,Z7511,Z3252,Z3252⟩⟩,⟨⟨(R Z957 u17 17),Z4654,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u32 Z1582 32),Z5782,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2410 48),Z6799,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3500,(R Z7627 u122 122),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3829,(R Z7800 u122 122),(R Z188 u66 66)⟩,⟨(R u7 Z1154 7),Z5058,(R u7 Z1154 7),(R u7 Z1154 7)⟩,⟨(R Z1923 u97 97),Z6070,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2797,Z6963,Z2797,Z2797⟩⟩,⟨⟨Z405,Z4134,Z405,Z405⟩,⟨Z1333,Z5396,Z1333,Z1333⟩,⟨(R (R Z2108 u33 33) u57 57),Z6444,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨Z3054,Z7239,Z3054,Z3054⟩⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z4418,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨Z1481,Z5649,Z1481,Z1481⟩,⟨Z2303,Z6645,Z2303,Z2303⟩,⟨Z3317,Z7539,Z3317,Z3317⟩⟩,⟨⟨Z990,Z4730,Z990,Z990⟩,⟨(R u96 Z1645 96),Z5827,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2474 112),Z6818,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3559,Z7658,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z3873,(R Z7831 u122 122),(R u77 (R u65 Z238 65) 77)⟩,⟨Z1196,Z5208,Z1196,Z1196⟩,⟨(R u118 (R u98 Z1969 98) 118),Z6192,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨Z2839,Z6990,Z2839,Z2839⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4206,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1369,Z5505,Z1369,Z1369⟩,⟨(R u98 Z2177 98),(R Z6482 u122 122),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3137,(R Z7269 u122 122),Z3137,Z3137⟩⟩,⟨⟨Z777,Z4490,Z777,Z777⟩,⟨(R u77 Z1512 77),Z5713,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u77 Z2339 77),(R Z6708 u122 122),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3352,Z7562,Z3352,Z3352⟩⟩,⟨⟨Z1027,Z4776,Z1027,Z1027⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5859,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2515 113),Z6849,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3620,(R Z7682 u122 122),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,Z7687,(R u1 Z5 1)⟩,⟨(R Z1039 u116 116),Z4782,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5864,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u50 (R u49 Z2526 49) 50),Z6856,(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩⟩,⟨⟨Z261,Z3880,(R (R Z7840 u116 116) u122 122),Z261⟩,⟨Z1201,Z5230,Z1201,Z1201⟩,⟨(R u7 Z1990 7),Z6218,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2865,Z7008,Z2865,Z2865⟩⟩,⟨⟨(R u75 Z544 75),Z4230,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨Z1388,Z5519,Z1388,Z1388⟩,⟨Z2200,Z6492,Z2200,Z2200⟩,⟨Z3147,Z7276,Z3147,Z3147⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4514,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1523 32),Z5728,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2349 48),Z6719,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3385,Z7567,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3699,(R Z7719 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1090,Z4823,Z1090,Z1090⟩,⟨Z1824,Z5964,Z1824,Z1824⟩,⟨Z2646,Z6883,Z2646,Z2646⟩⟩,⟨⟨(R Z295 u66 66),Z4014,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 Z1242 96),Z5335,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2029 u71 71),(R Z6378 u116 116),(R Z2029 u71 71),(R Z2029 u71 71)⟩,⟨Z2959,Z7203,Z2959,Z2959⟩⟩,⟨⟨(R Z586 u11 11),Z4294,(R Z586 u11 11),(R Z586 u11 11)⟩,⟨Z1413,Z5550,Z1413,Z1413⟩,⟨(R u75 Z2233 75),Z6572,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3211,(R Z7498 u122 122),Z3211,Z3211⟩⟩,⟨⟨(R u50 Z902 50),Z4606,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u96 Z1561 96),Z5762,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2387 112),Z6757,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3454,(R Z7602 u122 122),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z160,Z3763,(R Z7783 u116 116),Z160⟩,⟨Z1133,Z4896,Z1133,Z1133⟩,⟨(R (R Z1894 u33 33) u53 53),Z6022,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u118 Z2775 118),Z6950,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R u7 Z357 7),Z4090,(R u7 Z357 7),(R u7 Z357 7)⟩,⟨(R Z1304 u73 73),Z5374,(R Z1304 u73 73),(R Z1304 u73 73)⟩,⟨(R u112 Z2067 112),Z6420,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3038,Z7225,Z3038,Z3038⟩⟩,⟨⟨(R u77 Z652 77),Z4370,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R u96 Z1451 96),Z5578,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2275 112),(R Z6618 u122 122),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3261,Z7518,Z3261,Z3261⟩⟩,⟨⟨Z968,Z4678,Z968,Z968⟩,⟨(R u96 Z1603 96),Z5788,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2431 112),Z6805,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3515,Z7635,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z194,Z3853,(R Z7807 u116 116),Z194⟩,⟨(R u7 Z1165 7),Z5106,(R u7 Z1165 7),(R u7 Z1165 7)⟩,⟨(R u118 Z1953 118),Z6088,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2821,Z6974,Z2821,Z2821⟩⟩,⟨⟨Z460,Z4158,Z460,Z460⟩,⟨Z1347,Z5409,Z1347,Z1347⟩,⟨(R (R Z2131 u73 73) u97 97),Z6460,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3088,Z7247,Z3088,Z3088⟩⟩,⟨⟨Z697,Z4438,Z697,Z697⟩,⟨(R u77 Z1498 77),Z5683,(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨Z2326,(R Z6660 u116 116),Z2326,Z2326⟩,⟨Z3323,Z7545,Z3323,Z3323⟩⟩,⟨⟨Z997,Z4743,Z997,Z997⟩,⟨(R u96 Z1650 96),Z5832,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2479 112),Z6825,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3578,(R Z7664 u122 122),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3658,Z7701,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1044,Z4794,Z1044,Z1044⟩,⟨(R (R Z1791 u33 33) u51 51),Z5868,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u113 Z2614 113),(R Z6863 u116 116),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z267,Z3885,Z267,Z267⟩,⟨(R u32 Z1210 32),Z5234,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2004,Z6226,Z2004,Z2004⟩,⟨Z2876,(R Z7013 u122 122),Z2876,Z2876⟩⟩,⟨⟨(R u75 Z548 75),Z4246,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u75 Z1396 75),Z5526,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2217,Z6506,Z2217,Z2217⟩,⟨Z3153,(R Z7282 u116 116),Z3153,Z3153⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4530,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u32 Z1533 32),Z5738,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2359 48),Z6724,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3395,(R Z7575 u122 122),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3706,(R Z7727 u122 122),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1095,Z4860,Z1095,Z1095⟩,⟨(R u98 Z1845 98),Z5980,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u118 (R u113 Z2712 113) 118),Z6906,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨(R u7 Z308 7),Z4038,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1254,Z5339,Z1254,Z1254⟩,⟨(R u48 Z2038 48),(R Z6389 u122 122),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2965,Z7208,Z2965,Z2965⟩⟩,⟨⟨Z591,Z4310,Z591,Z591⟩,⟨(R u32 Z1420 32),Z5561,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2242,Z6586,Z2242,Z2242⟩,⟨Z3234,Z7503,Z3234,Z3234⟩⟩,⟨⟨(R Z931 u114 114),Z4622,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R u32 Z1575 32),Z5767,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2402 48),Z6762,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3460,(R Z7612 u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z164,Z3822,(R Z7791 u122 122),Z164⟩,⟨(R u118 Z1139 118),Z4923,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1901,Z6046,Z1901,Z1901⟩,⟨(R u118 (R Z2782 u114 114) 118),Z6955,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨Z379,Z4106,Z379,Z379⟩,⟨Z1310,Z5380,Z1310,Z1310⟩,⟨(R u112 Z2074 112),(R Z6428 u116 116),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3045,Z7230,Z3045,Z3045⟩⟩,⟨⟨(R u77 Z659 77),Z4390,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨(R u96 Z1458 96),Z5583,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2285 112),Z6628,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7531,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z979,Z4694,Z979,Z979⟩,⟨(R u96 Z1607 96),Z5813,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2435 112),Z6810,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3524,(R Z7640 u122 122),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3859,(R Z7816 u122 122),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1178,Z5163,Z1178,Z1178⟩,⟨(R u118 Z1958 118),Z6178,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2832,(R Z6979 u122 122),Z2832,Z2832⟩⟩,⟨⟨Z478,Z4174,Z478,Z478⟩,⟨(R Z1356 u122 122),Z5413,(R Z1356 u122 122),(R Z1356 u122 122)⟩,⟨Z2136,(R Z6469 u116 116),Z2136,Z2136⟩,⟨Z3105,Z7261,Z3105,Z3105⟩⟩,⟨⟨(R u77 Z706 77),Z4454,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨Z1503,Z5700,Z1503,Z1503⟩,⟨Z2332,(R Z6667 u116 116),Z2332,Z2332⟩,⟨Z3328,Z7550,Z3328,Z3328⟩⟩,⟨⟨Z1014,Z4760,Z1014,Z1014⟩,⟨(R u96 Z1654 96),Z5837,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2483 112),Z6830,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3613,(R Z7670 u122 122),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),Z3665,Z7705,(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97)⟩,⟨(R (R Z1067 u17 17) u53 53),Z4814,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z1800,Z5872,Z1800,Z1800⟩,⟨(R Z2626 u116 116),(R (R Z6871 u116 116) u122 122),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z276,Z3982,Z276,Z276⟩,⟨(R u32 Z1219 32),Z5288,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2015,Z6358,Z2015,Z2015⟩,⟨(R u113 Z2933 113),(R Z7019 u122 122),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u75 Z558 75),Z4262,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u75 Z1400 75),Z5534,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨(R u75 Z2224 75),Z6520,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3165,Z7292,Z3165,Z3165⟩⟩,⟨⟨Z883,Z4546,Z883,Z883⟩,⟨(R u96 Z1547 96),Z5743,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2363 48),Z6729,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3432,(R Z7582 u116 116),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3733,Z7769,(R u65 Z118 65)⟩,⟨Z1116,Z4875,Z1116,Z1116⟩,⟨Z1853,Z5996,Z1853,Z1853⟩,⟨(R u113 Z2719 113),(R Z6911 u116 116),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u7 Z320 7),Z4058,(R u7 Z320 7),(R u7 Z320 7)⟩,⟨(R (R Z1278 u17 17) u57 57),Z5360,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R u48 Z2045 48),Z6393,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3009,Z7213,Z3009,Z3009⟩⟩,⟨⟨(R u75 Z600 75),Z4326,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1430 32),Z5565,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2249 48),Z6596,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3249,Z7508,Z3249,Z3249⟩⟩,⟨⟨Z936,Z4638,Z936,Z936⟩,⟨(R u32 Z1579 32),Z5778,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2406 48),Z6795,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3467,(R (R Z7620 u116 116) u122 122),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z185,Z3826,(R Z7795 u122 122),Z185⟩,⟨Z1148,Z5028,Z1148,Z1148⟩,⟨(R Z1918 u97 97),Z6054,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2787,Z6959,Z2787,Z2787⟩⟩,⟨⟨(R Z401 u71 71),Z4122,(R Z401 u71 71),(R Z401 u71 71)⟩,⟨Z1316,Z5393,Z1316,Z1316⟩,⟨Z2096,(R Z6438 u122 122),Z2096,Z2096⟩,⟨Z3049,(R Z7235 u122 122),Z3049,Z3049⟩⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z4406,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨Z1473,Z5624,Z1473,Z1473⟩,⟨Z2295,Z6640,Z2295,Z2295⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7536 u122 122),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z986,Z4718,Z986,Z986⟩,⟨(R u32 Z1642 32),Z5824,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2471 48),(R Z6815 u122 122),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3536,(R Z7654 u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3863,(R Z7822 u116 116),(R u65 Z226 65)⟩,⟨Z1189,Z5192,Z1189,Z1189⟩,⟨(R u118 Z1966 118),Z6186,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2836,Z6985,Z2836,Z2836⟩⟩,⟨⟨Z498,Z4194,Z498,Z498⟩,⟨Z1360,Z5417,Z1360,Z1360⟩,⟨Z2166,Z6478,Z2166,Z2166⟩,⟨Z3121,Z7265,Z3121,Z3121⟩⟩,⟨⟨(R u77 (R u75 Z762 75) 77),Z4474,(R u77 (R u75 Z762 75) 77),(R u77 (R u75 Z762 75) 77)⟩,⟨(R u77 Z1509 77),Z5707,(R u77 Z1509 77),(R u77 Z1509 77)⟩,⟨(R u77 Z2336 77),Z6696,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3337,(R Z7555 u116 116),Z3337,Z3337⟩⟩,⟨⟨Z1018,Z4770,Z1018,Z1018⟩,⟨(R u96 Z1658 96),Z5855,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2511 113),Z6835,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3617,(R (R Z7675 u116 116) u122 122),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3671,Z7710,(R u1 Z40 1)⟩,⟨Z1076,Z4819,Z1076,Z1076⟩,⟨(R Z1814 u97 97),Z5946,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u50 Z2642 50),Z6879,(R u50 Z2642 50),(R u50 Z2642 50)⟩⟩,⟨⟨Z288,Z3998,Z288,Z288⟩,⟨(R u96 Z1235 96),Z5309,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2025 u71 71),Z6374,(R Z2025 u71 71),(R Z2025 u71 71)⟩,⟨(R u113 Z2939 113),Z7032,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z4278,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨Z1404,Z5541,Z1404,Z1404⟩,⟨Z2229,Z6526,Z2229,Z2229⟩,⟨(R Z3184 u54 54),Z7493,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z897,Z4566,Z897,Z897⟩,⟨(R u96 Z1557 96),Z5749,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2377 112),Z6752,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3437,Z7587,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z141,Z3758,Z7775,Z141⟩,⟨Z1127,Z4881,Z1127,Z1127⟩,⟨Z1871,Z6014,Z1871,Z1871⟩,⟨(R u113 Z2726 113),Z6916,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u7 Z326 7),Z4074,(R u7 Z326 7),(R u7 Z326 7)⟩,⟨Z1284,Z5369,Z1284,Z1284⟩,⟨(R u112 Z2058 112),Z6408,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7218,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z617,Z4342,Z617,Z617⟩,⟨(R u96 Z1444 96),Z5574,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2261 48),(R Z6606 u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3253,Z7513,Z3253,Z3253⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z4658,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u96 Z1599 96),Z5784,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2411 48),(R Z6800 u116 116),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3501,Z7628,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3830,Z7801,(R Z189 u66 66)⟩,⟨(R u7 Z1160 7),Z5059,(R u7 Z1160 7),(R u7 Z1160 7)⟩,⟨Z1924,Z6074,Z1924,Z1924⟩,⟨Z2807,(R Z6965 u116 116),Z2807,Z2807⟩⟩,⟨⟨(R u1 Z414 1),Z4138,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1335,Z5404,Z1335,Z1335⟩,⟨(R (R Z2109 u33 33) u57 57),Z6446,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z3061,Z7240,Z3061,Z3061⟩⟩,⟨⟨Z671,Z4422,Z671,Z671⟩,⟨Z1484,Z5652,Z1484,Z1484⟩,⟨Z2309,Z6647,Z2309,Z2309⟩,⟨Z3319,(R Z7540 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z991,Z4733,Z991,Z991⟩,⟨(R u96 Z1646 96),Z5828,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2475 112),Z6820,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3560,Z7659,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3874,Z7832,(R u65 Z239 65)⟩,⟨(R Z1197 u71 71),Z5223,(R Z1197 u71 71),(R Z1197 u71 71)⟩,⟨(R u118 Z1970 118),Z6202,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2840,Z7001,Z2840,Z2840⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4210,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1371,Z5508,Z1371,Z1371⟩,⟨(R u98 Z2180 98),(R Z6484 u122 122),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3138,Z7270,Z3138,Z3138⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4494,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1514,Z5714,Z1514,Z1514⟩,⟨(R u77 Z2340 77),Z6712,(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3372,Z7563,Z3372,Z3372⟩⟩,⟨⟨Z1029,Z4778,Z1029,Z1029⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5860,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2517 113),(R Z6850 u116 116),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3642,Z7683,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3651,Z7697,(R u1 Z8 1)⟩,⟨(R Z1040 u116 116),Z4783,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1787 u33 33),Z5865,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z6857 u116 116),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨Z262,Z3881,(R (R Z7841 u116 116) u122 122),Z262⟩,⟨(R u32 Z1203 32),Z5231,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u7 Z1992 7),Z6220,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2866 u54 54),Z7009,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u75 Z545 75),Z4234,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u75 Z1389 75),Z5520,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨Z2203,Z6498,Z2203,Z2203⟩,⟨Z3150,(R Z7279 u116 116),Z3150,Z3150⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4518,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1530 32),Z5729,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2350 48),Z6720,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3388,Z7569,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3701,(R (R Z7720 u116 116) u122 122),(R u1 Z91 1)⟩,⟨Z1091,Z4824,Z1091,Z1091⟩,⟨Z1828,Z5973,Z1828,Z1828⟩,⟨Z2647,Z6903,Z2647,Z2647⟩⟩,⟨⟨(R Z296 u66 66),Z4018,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u96 Z1244 96),Z5336,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2030,(R Z6379 u116 116),Z2030,Z2030⟩,⟨(R u50 Z2961 50),Z7204,(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨(R Z587 u11 11),Z4298,(R Z587 u11 11),(R Z587 u11 11)⟩,⟨(R u32 Z1414 32),Z5551,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u75 Z2234 75),Z6576,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3222,Z7499,Z3222,Z3222⟩⟩,⟨⟨(R u50 Z903 50),Z4610,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨Z1572,Z5764,Z1572,Z1572⟩,⟨(R u112 Z2388 112),(R Z6758 u116 116),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3455,(R Z7606 u116 116),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z161,Z3764,(R (R Z7784 u116 116) u122 122),Z161⟩,⟨(R u118 Z1134 118),Z4897,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R (R Z1896 u33 33) u53 53),Z6024,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u118 Z2776 118),Z6951,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u7 Z359 7),Z4094,(R u7 Z359 7),(R u7 Z359 7)⟩,⟨(R Z1305 u73 73),Z5376,(R Z1305 u73 73),(R Z1305 u73 73)⟩,⟨(R u112 Z2070 112),Z6422,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3041,Z7226,Z3041,Z3041⟩⟩,⟨⟨(R u77 Z653 77),Z4374,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R u96 Z1452 96),Z5579,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2279 112),(R Z6620 u122 122),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3262,(R Z7519 u122 122),Z3262,Z3262⟩⟩,⟨⟨Z970,Z4682,Z970,Z970⟩,⟨(R u96 Z1604 96),Z5795,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2432 112),Z6806,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3519,Z7636,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3854,(R Z7812 u122 122),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1167 7),Z5107,(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨(R u98 Z1955 98),(R Z6090 u122 122),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2823,Z6975,Z2823,Z2823⟩⟩,⟨⟨Z471,Z4162,Z471,Z471⟩,⟨Z1350,Z5410,Z1350,Z1350⟩,⟨(R (R Z2133 u73 73) u97 97),Z6462,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R (R Z3099 u116 116) u122 122),Z7257,(R (R Z3099 u116 116) u122 122),(R (R Z3099 u116 116) u122 122)⟩⟩,⟨⟨(R u77 Z702 77),Z4442,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨Z1499,Z5684,Z1499,Z1499⟩,⟨Z2327,(R (R Z6662 u116 116) u122 122),Z2327,Z2327⟩,⟨Z3325,(R Z7546 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z999,Z4751,Z999,Z999⟩,⟨(R u96 Z1651 96),Z5833,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2480 112),(R Z6826 u122 122),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3589,Z7665,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3660,(R Z7702 u122 122),(R u65 Z24 65)⟩,⟨(R Z1063 u17 17),Z4799,(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨Z1796,Z5869,Z1796,Z1796⟩,⟨(R u113 Z2615 113),(R Z6866 u122 122),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z268,Z3886,Z268,Z268⟩,⟨(R u32 Z1215 32),Z5269,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2006,Z6228,Z2006,Z2006⟩,⟨(R u118 Z2882 118),Z7014,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨(R u75 Z555 75),Z4250,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨Z1397,Z5528,Z1397,Z1397⟩,⟨Z2218,Z6508,Z2218,Z2218⟩,⟨Z3155,(R Z7287 u122 122),Z3155,Z3155⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4534,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u32 Z1534 32),Z5740,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2360 48),(R Z6725 u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3397,Z7576,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3708,Z7728,(R u1 Z104 1)⟩,⟨Z1098,Z4862,Z1098,Z1098⟩,⟨(R u98 Z1846 98),Z5982,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6908,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R u7 Z309 7),Z4046,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1255,Z5342,Z1255,Z1255⟩,⟨(R u48 Z2039 48),(R Z6390 u122 122),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2999,(R Z7209 u116 116),Z2999,Z2999⟩⟩,⟨⟨(R u75 Z593 75),Z4314,(R u75 Z593 75),(R u75 Z593 75)⟩,⟨(R u32 Z1424 32),Z5562,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2243 48),Z6588,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3235,Z7504,Z3235,Z3235⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4626,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R u32 Z1576 32),Z5775,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2403 48),Z6763,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3462,Z7614,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z174,Z3823,Z7792,Z174⟩,⟨(R u118 Z1140 118),Z4929,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1905,Z6048,Z1905,Z1905⟩,⟨(R u118 (R Z2783 u114 114) 118),(R Z6956 u122 122),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨Z391,Z4110,Z391,Z391⟩,⟨Z1312,Z5381,Z1312,Z1312⟩,⟨(R u112 Z2076 112),Z6433,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3046,Z7231,Z3046,Z3046⟩⟩,⟨⟨(R u77 Z660 77),Z4394,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨Z1463,Z5584,Z1463,Z1463⟩,⟨(R u112 Z2286 112),(R Z6630 u116 116),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7532,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z980,Z4698,Z980,Z980⟩,⟨(R u96 Z1608 96),Z5815,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2436 112),Z6811,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3525,Z7641,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3860,(R Z7819 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1181,Z5164,Z1181,Z1181⟩,⟨(R u118 Z1960 118),Z6180,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2833,Z6980,Z2833,Z2833⟩⟩,⟨⟨Z483,Z4178,Z483,Z483⟩,⟨(R Z1357 u122 122),Z5414,(R Z1357 u122 122),(R Z1357 u122 122)⟩,⟨Z2146,(R Z6470 u116 116),Z2146,Z2146⟩,⟨Z3108,(R Z7262 u122 122),Z3108,Z3108⟩⟩,⟨⟨Z723,Z4458,Z723,Z723⟩,⟨(R u77 Z1504 77),Z5702,(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨Z2333,(R Z6668 u116 116),Z2333,Z2333⟩,⟨Z3331,Z7551,Z3331,Z3331⟩⟩,⟨⟨Z1015,Z4762,Z1015,Z1015⟩,⟨(R u96 Z1655 96),Z5849,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2484 112),Z6831,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3614,Z7671,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3666,(R Z7706 u116 116),(R u1 Z36 1)⟩,⟨(R (R Z1068 u17 17) u53 53),Z4816,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z1801,Z5907,Z1801,Z1801⟩,⟨(R u50 Z2639 50),(R Z6872 u116 116),(R u50 Z2639 50),(R u50 Z2639 50)⟩⟩,⟨⟨Z277,Z3986,Z277,Z277⟩,⟨(R u32 Z1221 32),Z5289,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2017,Z6368,Z2017,Z2017⟩,⟨(R u113 Z2934 113),(R (R Z7024 u116 116) u122 122),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z4266,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨Z1401,Z5537,Z1401,Z1401⟩,⟨(R u75 Z2225 75),(R Z6522 u122 122),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3168,Z7489,Z3168,Z3168⟩⟩,⟨⟨Z894,Z4550,Z894,Z894⟩,⟨(R u96 Z1548 96),Z5744,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2364 48),Z6730,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3433,Z7584,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3735,(R Z7770 u116 116),(R u75 (R u65 Z128 65) 75)⟩,⟨(R Z1121 u54 54),Z4877,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u98 Z1857 98),Z5998,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u113 Z2720 113),Z6913,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u7 Z321 7),Z4062,(R u7 Z321 7),(R u7 Z321 7)⟩,⟨(R (R Z1279 u17 17) u57 57),Z5363,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R u48 Z2047 48),Z6400,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3018,Z7214,Z3018,Z3018⟩⟩,⟨⟨(R u75 Z601 75),Z4330,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u32 Z1431 32),Z5569,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2254 48),Z6600,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3250,(R Z7509 u122 122),Z3250,Z3250⟩⟩,⟨⟨Z941,Z4642,Z941,Z941⟩,⟨(R u32 Z1580 32),Z5779,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2407 48),Z6797,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3489,(R Z7621 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z186,Z3827,(R Z7797 u116 116),Z186⟩,⟨Z1149,Z5053,Z1149,Z1149⟩,⟨(R Z1920 u97 97),Z6058,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2795,Z6960,Z2795,Z2795⟩⟩,⟨⟨(R Z403 u71 71),Z4126,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨Z1317,Z5394,Z1317,Z1317⟩,⟨(R (R Z2104 u33 33) u57 57),(R Z6440 u122 122),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3050,Z7236,Z3050,Z3050⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z4410,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨Z1475,Z5630,Z1475,Z1475⟩,⟨Z2300,(R Z6642 u122 122),Z2300,Z2300⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7537,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z988,Z4722,Z988,Z988⟩,⟨(R u96 Z1643 96),Z5825,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2472 112),Z6816,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3555,Z7656,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3866,(R Z7827 u122 122),(R u65 Z227 65)⟩,⟨Z1192,Z5194,Z1192,Z1192⟩,⟨(R u118 (R u98 Z1967 98) 118),Z6188,(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨Z2837,(R Z6986 u116 116),Z2837,Z2837⟩⟩,⟨⟨Z501,Z4198,Z501,Z501⟩,⟨Z1362,Z5422,Z1362,Z1362⟩,⟨(R u98 Z2167 98),Z6480,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3134,(R Z7266 u116 116),Z3134,Z3134⟩⟩,⟨⟨(R u77 (R u75 Z763 75) 77),Z4478,(R u77 (R u75 Z763 75) 77),(R u77 (R u75 Z763 75) 77)⟩,⟨Z1510,Z5711,Z1510,Z1510⟩,⟨(R u77 Z2337 77),Z6700,(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3339,(R Z7556 u116 116),Z3339,Z3339⟩⟩,⟨⟨Z1021,Z4774,Z1021,Z1021⟩,⟨(R u98 Z1749 98),Z5856,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2512 113),(R Z6836 u122 122),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3618,(R Z7676 u116 116),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3672,(R Z7712 u116 116),(R u1 Z41 1)⟩,⟨Z1077,Z4820,Z1077,Z1077⟩,⟨(R Z1815 u97 97),Z5954,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u50 Z2643 50),Z6880,(R u50 Z2643 50),(R u50 Z2643 50)⟩⟩,⟨⟨Z289,Z4002,Z289,Z289⟩,⟨(R u96 Z1236 96),Z5312,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2026 u71 71),Z6375,(R Z2026 u71 71),(R Z2026 u71 71)⟩,⟨(R Z2942 u122 122),(R Z7034 u122 122),(R Z2942 u122 122),(R Z2942 u122 122)⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z4282,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u75 Z1405 75),Z5543,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u75 Z2230 75),Z6528,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R u118 Z3192 118),Z7494,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R u50 Z898 50),Z4574,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u96 Z1558 96),Z5750,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2378 112),Z6753,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3439,Z7598,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z154,Z3759,(R Z7776 u116 116),Z154⟩,⟨(R u118 Z1128 118),Z4882,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1873,Z6016,Z1873,Z1873⟩,⟨(R u118 Z2769 118),Z6946,(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨Z353,Z4078,Z353,Z353⟩,⟨Z1287,Z5370,Z1287,Z1287⟩,⟨(R u112 Z2061 112),Z6414,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3031,(R Z7221 u116 116),Z3031,Z3031⟩⟩,⟨⟨(R u77 Z646 77),Z4346,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨(R u96 Z1445 96),Z5575,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2269 112),(R Z6608 u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3254,Z7514,Z3254,Z3254⟩⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z4662,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u96 Z1600 96),Z5785,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2428 112),Z6802,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3503,(R Z7630 u122 122),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3831,(R Z7804 u116 116),(R Z190 u66 66)⟩,⟨Z1161,Z5065,Z1161,Z1161⟩,⟨(R Z1948 u54 54),Z6076,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z6968 u122 122),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R u1 Z415 1),Z4142,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1336,Z5405,Z1336,Z1336⟩,⟨Z2110,Z6448,Z2110,Z2110⟩,⟨Z3075,Z7241,Z3075,Z3075⟩⟩,⟨⟨(R Z693 u13 13),Z4426,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨(R Z1489 u13 13),Z5668,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2312,Z6648,Z2312,Z2312⟩,⟨Z3320,Z7542,Z3320,Z3320⟩⟩,⟨⟨Z992,Z4734,Z992,Z992⟩,⟨(R u96 Z1647 96),Z5829,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2476 112),Z6821,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3561,Z7660,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z247,Z3875,(R (R Z7837 u116 116) u122 122),Z247⟩,⟨(R Z1198 u71 71),Z5225,(R Z1198 u71 71),(R Z1198 u71 71)⟩,⟨Z1977,Z6206,Z1977,Z1977⟩,⟨(R Z2861 u54 54),(R Z7003 u116 116),(R Z2861 u54 54),(R Z2861 u54 54)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4214,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1375,Z5513,Z1375,Z1375⟩,⟨(R Z2185 u122 122),Z6486,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3141,Z7271,Z3141,Z3141⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4498,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1520 32),Z5715,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u77 Z2341 77),Z6714,(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3375,(R Z7564 u122 122),Z3375,Z3375⟩⟩,⟨⟨Z1036,Z4779,Z1036,Z1036⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5861,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2519 113),(R Z6853 u122 122),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3644,Z7684,Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37832 ok37832)
