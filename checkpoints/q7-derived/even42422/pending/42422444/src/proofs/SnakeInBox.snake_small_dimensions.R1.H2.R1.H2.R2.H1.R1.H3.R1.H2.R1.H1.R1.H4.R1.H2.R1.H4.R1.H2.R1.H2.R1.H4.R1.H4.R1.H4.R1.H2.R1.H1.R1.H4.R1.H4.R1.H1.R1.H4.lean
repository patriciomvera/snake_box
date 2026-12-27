import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s23514 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 878287698908119056) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 684626316519211024) (lf 1368103) (lf 1368103)) (node (lf 1450145) (lf 765702099425329185) (lf 1450145) (lf 1450145)) (node (lf 1826977) (lf 6567788577942053109796) (lf 1826977) (lf 1826977))) (node (node (lf 1206988891270283277) (lf 900827138327379996) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 11879686309) (lf 6715371531134182948888) (lf 11879686309) (lf 11879686309)) (node (lf 44535388872717) (lf 945864784204152902) (lf 44535388872717) (lf 44535388872717)) (lf 16644735156)) (node (node (lf 14161436819) (lf 819749701120606252) (lf 14161436819) (lf 14161436819)) (node (lf 837769598262853778) (lf 7600959365160463040542) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 50033618231379) (lf 8560181037701221892104) (lf 50033618231379) (lf 50033618231379)) (lf 3522833)) (node (node (lf 120409073868939) (lf 981894683016511560) (lf 120409073868939) (lf 120409073868939)) (node (lf 12685107371) (lf 765688905285771276) (lf 12685107371) (lf 12685107371)) (node (lf 12765570287955625000986) (lf 891794094777614356) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3424585))) (node (node (node (lf 13221601413) (lf 918841536031588368) (lf 13221601413) (lf 13221601413)) (node (lf 89462576903014139050622984) (lf 6346391609265000529936) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 954873085387358340) (lf 765703206922960934) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 62129453998121) (lf 7305676356389798494246) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 6346382602072256233604) (lf 878294296917508126) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91277957943850287122169870) (lf 711654511353249820) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14832738445) (lf 6124949611188743929864) (lf 14832738445) (lf 14832738445)) (lf 16712016089)) (node (node (lf 117110136348821) (lf 918841538044854318) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416622741) (lf 9150512894450206359592) (lf 12416622741) (lf 12416622741)) (node (lf 14564368595) (lf 7748371178268217606156) (lf 14564368595) (lf 14564368595)) (lf 3277083)) (node (node (lf 103914386137229) (lf 954876381639639118) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389107765) (lf 765690004797399054) (lf 8389107765) (lf 8389107765)) (node (lf 6241869901) (lf 891797393312530454) (lf 6241869901) (lf 6241869901)) (lf 3424599))) (node (node (node (lf 40133852274697) (lf 878288798956634136) (lf 40133852274697) (lf 40133852274697)) (node (lf 8560118009301034123428) (lf 5829873772398985314328) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 57729259970569) (lf 801734200817762346) (lf 57729259970569) (lf 57729259970569)) (node (lf 16107798700) (lf 8560181054193896308774) (lf 16107798700) (lf 16107798700))) (node (node (lf 113811198713999) (lf 954870333990141982) (lf 113811198713999) (lf 113811198713999)) (node (lf 7010555477762724118670) (lf 7822239228152575868956) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131406606491847) (lf 801715503818260488) (lf 131406606491847) (lf 131406606491847)) (lf 2089183)) (node (node (lf 84628054252200188107210760) (lf 927840490224205876) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819292339) (lf 8855365006862502707272) (lf 12819292339) (lf 12819292339)) (node (lf 52232641372183) (lf 738668406630432782) (lf 52232641372183) (lf 52232641372183)) (lf 3211559)) (node (node (lf 122606218076303) (lf 981902377450422358) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341879) (lf 765693303332282388) (lf 8523341879) (lf 8523341879)) (node (lf 1826911) (lf 1071947978161569814) (lf 1826911) (lf 1826911)) (lf 3375473))) (node (node (node (lf 900812294652559497) (lf 981874339165716504) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 837764100167843978) (lf 9371648634557661675544) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8560262138234951729288) (lf 909824986230177825) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1974385) (lf 7305793456577180106802) (lf 1974385) (lf 1974385))) (node (node (lf 114908697059469) (lf 927833893154439208) (lf 114908697059469) (lf 114908697059469)) (node (lf 11879702673) (lf 7600833264370896437278) (lf 11879702673) (lf 11879702673)) (node (lf 7583965261) (lf 7231871349203642138632) (lf 7583965261) (lf 7583965261)) (lf 3449251)) (node (node (lf 1270064574955225115) (lf 1080963977066709046) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12416639129) (lf 1157532865501102088) (lf 12416639129) (lf 12416639129)) (node (lf 8120901705) (lf 7453232281387094294542) (lf 8120901705) (lf 8120901705)) (lf 3424565)) (node (node (lf 1319057) (lf 136350381604984) (lf 1319057) (lf 1319057)) (node (lf 1056829) (lf 115459526115350) (lf 1056829) (lf 1056829)) (node (lf 14967038111) (lf 1071964470836232214) (lf 14967038111) (lf 14967038111)) (lf 3391869)))) (node (node (node (node (lf 1204363) (lf 878294295977984016) (lf 1204363) (lf 1204363)) (node (lf 3691372583) (lf 6420169578360718196752) (lf 3691372583) (lf 3691372583)) (node (lf 1630403) (lf 882795691481792545) (lf 1630403) (lf 1630403)) (node (lf 1810593) (lf 7748380198661611896868) (lf 1810593) (lf 1810593))) (node (node (lf 86321394720907) (lf 954852741669879836) (lf 86321394720907) (lf 86321394720907)) (node (lf 11611185293) (lf 7600842268271616311320) (lf 11611185293) (lf 11611185293)) (node (lf 12249052440094493409292) (lf 1071965570347876385) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 16711868599)) (node (node (lf 1243022086335823893) (lf 918841537910636588) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 11363464596172608782356) (lf 927828392979054622) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 981902380739748034) (lf 6124985642184786214924) (lf 981902380739748034) (lf 981902380739748034)) (lf 3277077)) (node (node (lf 8043618172539877081226) (lf 109962102538312) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325099) (lf 891801246301208588) (lf 12819325099) (lf 12819325099)) (node (lf 14832853147) (lf 6125057704176870785044) (lf 14832853147) (lf 14832853147)) (lf 3244363))) (node (node (node (lf 122889) (lf 963859940119330832) (lf 122889) (lf 122889)) (node (lf 101716168335525) (lf 7379409277394614468624) (lf 101716168335525) (lf 101716168335525)) (node (lf 5302198343) (lf 1157532867514368038) (lf 5302198343) (lf 5302198343)) (node (lf 132506789159081) (lf 7231925408891845099558) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7527046286980775231620) (lf 878297595452440606) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318524477583) (lf 7895963154052764991516) (lf 97318524477583) (lf 97318524477583)) (node (lf 43435743043599) (lf 639585915353808904) (lf 43435743043599) (lf 43435743043599)) (lf 17114554555)) (node (node (lf 7822230220957683957892) (lf 963865988708352046) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148056213) (lf 7600959373956556062766) (lf 12148056213) (lf 12148056213)) (node (lf 14295916741) (lf 7748380185467472363532) (lf 14295916741) (lf 14295916741)) (lf 3359007)) (node (node (lf 8117288054694580748428) (lf 981897981551394894) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12685107381) (lf 882783596853862414) (lf 12685107381) (lf 12685107381)) (node (lf 8389369941) (lf 801730896981164054) (lf 8389369941) (lf 8389369941)) (lf 3539291))) (node (node (node (lf 92918464454789) (lf 783715955561054232) (lf 92918464454789) (lf 92918464454789)) (node (lf 8560118009301034107016) (lf 6641530511643681980440) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 119310502125765) (lf 891806189405683745) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129856700463) (lf 8560235097389424853030) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 783713206245908618) (lf 981891931754414110) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8781505959233624260750) (lf 7600896313666168111132) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092566125297862) (lf 945830694041600008) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 17114718399)) (node (node (lf 119309428007049) (lf 981883685752750132) (lf 119309428007049) (lf 119309428007049)) (node (lf 1515577) (lf 963886876812034132) (lf 1515577) (lf 1515577)) (node (lf 122609976631495) (lf 891790796242731022) (lf 122609976631495) (lf 122609976631495)) (lf 3522857)) (node (node (lf 999887088878043278) (lf 117658683932758) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 12819325103) (lf 90162369667094) (lf 12819325103) (lf 12819325103)) (node (lf 6376054863) (lf 909820588183601174) (lf 6376054863) (lf 6376054863)) (lf 3482023))) (node (node (node (lf 13624254603) (lf 89620399226904) (lf 13624254603) (lf 13624254603)) (node (lf 24741897609229) (lf 6641539518842936737816) (lf 24741897609229) (lf 24741897609229)) (node (lf 50033081294923) (lf 891820483057057825) (lf 50033081294923) (lf 50033081294923)) (node (lf 13577380161131920359472) (lf 8781541989675883348018) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 97316510998665) (lf 963862690173468712) (lf 97316510998665) (lf 97316510998665)) (node (lf 16174686381) (lf 8855211861385427648542) (lf 16174686381) (lf 16174686381)) (node (lf 7583965201) (lf 8781397851398063046664) (lf 7583965201) (lf 7583965201)) (lf 3383707)) (node (node (lf 102815008792731) (lf 963872585778118714) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622837) (lf 1157536164036034568) (lf 16711622837) (lf 16711622837)) (node (lf 14564384969) (lf 6567806580245934718990) (lf 14564384969) (lf 14564384969)) (lf 3522875)) (node (node (lf 1466531) (lf 5829855753602429288464) (lf 1466531) (lf 1466531)) (node (lf 1564861) (lf 747686059164614682) (lf 1564861) (lf 1564861)) (node (lf 778329) (lf 945866977925742614) (lf 778329) (lf 778329)) (lf 3506557)))) (node (node (node (node (lf 1597587) (lf 878297594512916496) (lf 1597587) (lf 1597587)) (node (lf 100066833784994) (lf 7600761199080276983824) (lf 100066833784994) (lf 100066833784994)) (node (lf 46734412161093) (lf 909817295487451172) (lf 46734412161093) (lf 46734412161093)) (node (lf 2105553) (lf 8560054952304818077732) (lf 2105553) (lf 2105553))) (node (node (lf 86321394720901) (lf 981891931620196380) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941189349415) (lf 6420178592157042720796) (lf 26941189349415) (lf 26941189349415)) (node (lf 112713566560397) (lf 1044946175029739594) (lf 112713566560397) (lf 112713566560397)) (lf 16644751542)) (node (node (lf 86321931657363) (lf 981879287706239020) (lf 86321931657363) (lf 86321931657363)) (node (lf 12416622771) (lf 7379481348182792060968) (lf 12416622771) (lf 12416622771)) (node (lf 981902380672499858) (lf 801717702841516044) (lf 981902380672499858) (lf 981902380672499858)) (lf 3227927)) (node (node (lf 85837127663781805736280076) (lf 927853686511222860) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12550824091) (lf 1157555955514064908) (lf 12550824091) (lf 12550824091)) (node (lf 14967070875) (lf 6567806583544469602324) (lf 14967070875) (lf 14967070875)) (lf 3440973))) (node (node (node (lf 188431) (lf 1080971122617221136) (lf 188431) (lf 188431)) (node (lf 101716168335497) (lf 8043492064049366286352) (lf 101716168335497) (lf 101716168335497)) (node (lf 963883583378350274) (lf 909818394999078950) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 131957033337000) (lf 8781451911086266007590) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 43432789811215) (lf 837759151492251678) (lf 43432789811215) (lf 43432789811215)) (node (lf 96218744414351) (lf 8855211860285916020764) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644900102929432590) (lf 7305550239107557474312) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1786042)) (node (node (lf 3691192343) (lf 1080959579020197934) (lf 3691192343) (lf 3691192343)) (node (lf 31339772698647) (lf 9371900848231422787630) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307415701) (lf 7453286323483111211020) (lf 119311307415701) (lf 119311307415701)) (lf 3522847)) (node (node (lf 1302559) (lf 113262784905294) (lf 1302559) (lf 1302559)) (node (lf 12685058205) (lf 891801246435426318) (lf 12685058205) (lf 12685058205)) (node (lf 8389369885) (lf 1071946878649925654) (lf 8389369885) (lf 8389369885)) (lf 3440993))) (node (node (node (lf 92919001391241) (lf 837759151089598488) (lf 92919001391241) (lf 92919001391241)) (node (lf 163831125213227) (lf 7526974227183351070744) (lf 163831125213227) (lf 163831125213227)) (node (lf 119310502125705) (lf 909820594022334506) (lf 119310502125705) (lf 119310502125705)) (node (lf 140203907735727) (lf 7305712387385840779306) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 927837191354310794) (lf 774711505823563816) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 7583703087) (lf 927827293467426844) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092566125265038) (lf 8559982879317617229832) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1056881)) (node (node (lf 972878685320454280) (lf 900819991971561526) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8120639543) (lf 725157614459142152) (lf 8120639543) (lf 8120639543)) (node (lf 999917878962176198) (lf 1071934784021905422) (lf 999917878962176198) (lf 999917878962176198)) (lf 3309867)) (node (node (lf 1318945) (lf 1080983770423492698) (lf 1318945) (lf 1318945)) (node (lf 12819292319) (lf 93469293232150) (lf 12819292319) (lf 12819292319)) (node (lf 6375989279) (lf 882803388063301654) (lf 6375989279) (lf 6375989279)) (lf 3408249))) (node (node (node (lf 11476885643) (lf 756694358065217564) (lf 11476885643) (lf 11476885643)) (node (lf 97318390292621) (lf 7600770210677578252312) (lf 97318390292621) (lf 97318390292621)) (node (lf 120410416455883) (lf 945863679390810145) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175145169) (lf 7748524331441874059332) (lf 16175145169) (lf 16175145169))) (node (node (lf 7674638256168252850316) (lf 1080956280485314600) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1466419) (lf 7822203200455068467230) (lf 1466419) (lf 1466419)) (node (lf 14027448465) (lf 7231925392399170682888) (lf 14027448465) (lf 14027448465)) (lf 3260685)) (node (node (lf 102814874558603) (lf 918844288233209928) (lf 102814874558603) (lf 102814874558603)) (node (lf 1531963) (lf 1157552656710696968) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 8781451897892126474254) (lf 16711885013) (lf 16711885013)) (lf 3473729)) (node (node (lf 160532187643941) (lf 6641512492847125954576) (lf 160532187643941) (lf 160532187643941)) (node (lf 2105535) (lf 882790193923629082) (lf 2105535) (lf 2105535)) (node (lf 729169) (lf 1071972167417741334) (lf 729169) (lf 729169)) (lf 3408255)))) (node (node (node (node (lf 11074084997) (lf 878304191582781456) (lf 11074084997) (lf 11074084997)) (node (lf 22542605918217) (lf 8855139796094808195088) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111747322053) (lf 1071946878649925665) (lf 117111747322053) (lf 117111747322053)) (node (lf 1589410) (lf 8560181053094384680996) (lf 1589410) (lf 1589410))) (node (node (lf 95118293049477) (lf 89620667662364) (lf 95118293049477) (lf 95118293049477)) (node (lf 61026049810471) (lf 7600770212876601507868) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912724033677) (lf 1044950569250865185) (lf 114912724033677) (lf 114912724033677)) (lf 13872528070709319761976)) (node (node (lf 117108525703317) (lf 819750800632234030) (lf 117108525703317) (lf 117108525703317)) (node (lf 12148170917) (lf 7896026211044618059816) (lf 12148170917) (lf 12148170917)) (node (lf 12544200349672429731860) (lf 945832893064855564) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3522841)) (node (node (lf 121506572230805) (lf 981896882039767116) (lf 121506572230805) (lf 121506572230805)) (node (lf 4094124085) (lf 738668406630522894) (lf 4094124085) (lf 4094124085)) (node (lf 14698504347) (lf 7748524305053594992660) (lf 14698504347) (lf 14698504347)) (lf 3539279))) (node (node (node (lf 581655) (lf 1144021517400522768) (lf 581655) (lf 581655)) (node (lf 101716168319113) (lf 6715398548333900709904) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646665) (lf 1071947981584711718) (lf 1646665) (lf 1646665)) (node (lf 1966284) (lf 8560172046994641551398) (lf 1966284) (lf 1966284))) (node (node (lf 96216999387275) (lf 918823944785068062) (lf 96216999387275) (lf 96216999387275)) (node (lf 105015105872015) (lf 7895990175650529263644) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405666967695) (lf 6567707497755597504520) (lf 131405666967695) (lf 131405666967695)) (lf 1711438235534327868)) (node (node (lf 1253401) (lf 1144009973803499566) (lf 1253401) (lf 1253401)) (node (lf 11437260579666835849238) (lf 927841587118587958) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 14832803989) (lf 7748524300655548481548) (lf 14832803989) (lf 14832803989)) (lf 3260709)) (node (node (lf 86441664369572614550798358) (lf 981901277938794580) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228341807) (lf 1157552657113350158) (lf 4228341807) (lf 4228341807)) (node (lf 14832804045) (lf 891803990382395414) (lf 14832804045) (lf 14832804045)) (lf 3539297))) (node (node (node (lf 756688309946753156) (lf 927831143637172248) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 102815948431499) (lf 8043483061248158040088) (lf 102815948431499) (lf 102815948431499)) (node (lf 128107668906121) (lf 1071950180607967274) (lf 128107668906121) (lf 128107668906121)) (node (lf 139654084812974) (lf 7748515309948968140842) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 82209907429036952849072136) (lf 819747502097350696) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 7583703081) (lf 7895963155152276619294) (lf 7583703081) (lf 7583703081)) (node (lf 5436465225) (lf 7305649318299359805448) (lf 5436465225) (lf 5436465225)) (lf 3252619)) (node (node (lf 50029859676187) (lf 954863187500105782) (lf 50029859676187) (lf 50029859676187)) (node (lf 8120639529) (lf 1157516372826439688) (lf 8120639529) (lf 8120639529)) (node (lf 8120901719) (lf 8781388847497343172622) (lf 8120901719) (lf 8120901719)) (lf 3522861)) (node (node (lf 270353) (lf 131952335093872) (lf 270353) (lf 270353)) (node (lf 17114325151) (lf 108856349040662) (lf 17114325151) (lf 17114325151)) (node (lf 17114587355) (lf 1071954575231434774) (lf 17114587355) (lf 17114587355)) (lf 3539321))) (node (node (node (lf 24740957921293) (lf 810737553593761820) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915460059277) (lf 8855148807692109463576) (lf 103915460059277) (lf 103915460059277)) (node (lf 981896882577490058) (lf 909835981346619425) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16711852213) (lf 8781596043866528170054) (lf 16711852213) (lf 16711852213))) (node (node (lf 12013707411) (lf 107213659013160) (lf 12013707411) (lf 12013707411)) (node (lf 102816619585683) (lf 819742001921966110) (lf 102816619585683) (lf 102816619585683)) (node (lf 16174948553) (lf 8560090965708674318344) (lf 16174948553) (lf 16174948553)) (lf 3408145)) (node (node (lf 120407194820755) (lf 954873085252239432) (lf 120407194820755) (lf 120407194820755)) (node (lf 103916399648939) (lf 76968028717068) (lf 103916399648939) (lf 103916399648939)) (node (lf 16711884953) (lf 8781695092272004923406) (lf 16711884953) (lf 16711884953)) (lf 3227973)) (node (node (lf 810742502202319010) (lf 7895891089861657165840) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 2105533) (lf 1071945232335880218) (lf 2105533) (lf 2105533)) (node (lf 1827037) (lf 7305712378589747757082) (lf 1827037) (lf 1827037)) (lf 3539327))))) (node (node (node (node (node (lf 1204357) (lf 734173610343907344) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 5829873768000938803216) (lf 30239724216359) (lf 30239724216359)) (node (lf 2105521) (lf 765702107411333156) (lf 2105521) (lf 2105521)) (node (lf 1810649) (lf 7231871364596804927524) (lf 1810649) (lf 1810649))) (node (node (lf 1207006483456327693) (lf 918823944650850332) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 11879686285) (lf 7895963151853741735960) (lf 11879686285) (lf 11879686285)) (node (lf 51132458639373) (lf 1044943972181000225) (lf 51132458639373) (lf 51132458639373)) (lf 1736884)) (node (node (lf 1220629) (lf 837764099630121004) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 7896107270340352737310) (lf 1482805) (lf 1482805)) (node (lf 6107603027) (lf 8781695088973470040072) (lf 6107603027) (lf 6107603027)) (lf 3178773)) (node (node (lf 6862900449933387776138) (lf 1080973872671359048) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12685107355) (lf 882782497342234636) (lf 12685107355) (lf 12685107355)) (node (lf 12765570287955624935450) (lf 909808493555531796) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3490121))) (node (node (node (lf 11074183301) (lf 927831143100301328) (lf 11074183301) (lf 11074183301)) (node (lf 89464347826477860678582280) (lf 6420178585559972954128) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 954875284410613892) (lf 1157518573862993958) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 66527500509225) (lf 7453250308979743342630) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7526974222789667537028) (lf 774708756708950046) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 91277957943850287122137102) (lf 9371657643955939688476) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8117504253868195217548) (lf 6567671468958578475016) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16712016057)) (node (node (lf 6641530511650192507012) (lf 927837191689322542) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103915996881045) (lf 9371900844932887904296) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510330785989) (lf 6272640659568023879692) (lf 121510330785989) (lf 121510330785989)) (lf 3375389)) (node (node (lf 121506572181645) (lf 954876383787122766) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094009373) (lf 765700456868823054) (lf 4094009373) (lf 4094009373)) (node (lf 8389369947) (lf 945840589646282774) (lf 8389369947) (lf 8389369947)) (lf 3359067))) (node (node (node (lf 40134926016521) (lf 756694357796782104) (lf 40134926016521) (lf 40134926016521)) (node (lf 8560081976655523119240) (lf 6198808653873847435288) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99135754527527676485877768) (lf 1157522972178006058) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1957999) (lf 8781541983078813581350) (lf 1957999) (lf 1957999))) (node (node (lf 96217938911371) (lf 963859941058854942) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959783715651750) (lf 7896026204447548293148) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609439662223) (lf 882780298318888968) (lf 122609439662223) (lf 122609439662223)) (lf 2089151)) (node (node (lf 84628054252200188107194376) (lf 927848737702264884) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12282388647) (lf 9150512912042392404040) (lf 12282388647) (lf 12282388647)) (node (lf 12617996333166656798742) (lf 747675606019391502) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 3227943)) (node (node (lf 122608365592731) (lf 1080981569252753494) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228243487) (lf 909808493555621908) (lf 4228243487) (lf 4228243487)) (node (lf 6376087639) (lf 801734195516096534) (lf 6376087639) (lf 6376087639)) (lf 3408241))) (node (node (node (lf 9597722763) (lf 981891931351760920) (lf 9597722763) (lf 9597722763)) (node (lf 837765199679471754) (lf 6198817661073102192664) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8560262142083443769480) (lf 1157536166854606898) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13577380161132323209296) (lf 7748515314347014651954) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 97316511015049) (lf 927848736896958504) (lf 97316511015049) (lf 97316511015049)) (node (lf 16174686383) (lf 7822194193255813709854) (lf 16174686383) (lf 16174686383)) (node (lf 5436448785) (lf 7305658325498614562824) (lf 5436448785) (lf 5436448785)) (lf 3482023)) (node (node (lf 1270064576834273307) (lf 1080971125167358006) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 16711622839) (lf 891801246032773128) (lf 16711622839) (lf 16711622839)) (node (lf 5973286937) (lf 7748380186566983991310) (lf 5973286937) (lf 5973286937)) (lf 3424567)) (node (node (lf 1351843) (lf 136352529088632) (lf 1351843) (lf 1351843)) (node (lf 466977) (lf 127550328414230) (lf 466977) (lf 466977)) (node (lf 17114587343) (lf 909835981346619414) (lf 17114587343) (lf 17114587343)) (lf 3416479)))) (node (node (node (node (lf 1335435) (lf 774708755769425936) (lf 1335435) (lf 1335435)) (node (lf 1324087980348211239) (lf 6862891436130552741904) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1663171) (lf 891802890870751265) (lf 1663171) (lf 1663171)) (node (lf 1777873) (lf 8560036937906308562980) (lf 1777873) (lf 1777873))) (node (node (lf 95118293049483) (lf 963859940924637212) (lf 95118293049483) (lf 95118293049483)) (node (lf 12684992653) (lf 7896134288639582126104) (lf 12684992653) (lf 12684992653)) (node (lf 14027432139) (lf 1157555959406379078) (lf 14027432139) (lf 14027432139)) (lf 17114521783)) (node (node (lf 1243039678521868309) (lf 927848737165393964) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 11363464596172608667668) (lf 7896161313535881281566) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 8043744303020015894674) (lf 6567707499954620760076) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3293461)) (node (node (lf 1286173) (lf 109964250021960) (lf 1286173) (lf 1286173)) (node (lf 12819325083) (lf 909815644810723340) (lf 12819325083) (lf 12819325083)) (node (lf 14967070931) (lf 6567779561946705330196) (lf 14967070931) (lf 14967070931)) (lf 3260747))) (node (node (node (lf 188425) (lf 963877532305375248) (lf 188425) (lf 188425)) (node (lf 92919941079177) (lf 7526983229984559317008) (lf 92919941079177) (lf 92919941079177)) (node (lf 5839069255) (lf 891803990382395425) (lf 5839069255) (lf 5839069255)) (node (lf 136904835670185) (lf 7305712385186817523750) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7527046286980976582788) (lf 810737553727979550) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 131403519221927) (lf 7379472334386467536924) (lf 131403519221927) (lf 131403519221927)) (node (lf 61028197556239) (lf 6051171642093026263048) (lf 61028197556239) (lf 61028197556239)) (lf 2080986)) (node (node (lf 2080579607) (lf 963877534318641198) (lf 2080579607) (lf 2080579607)) (node (lf 6936804533563976614036) (lf 8855337970971087274030) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 117112149942421) (lf 8781397853597086302220) (lf 117112149942421) (lf 117112149942421)) (lf 3408159)) (node (node (lf 8117414157133615939732) (lf 1080977171206242382) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12685107373) (lf 882794047180668942) (lf 12685107373) (lf 12685107373)) (node (lf 6241820701) (lf 891802890870751254) (lf 6241820701) (lf 6241820701)) (lf 3318163))) (node (node (node (lf 110510650499205) (lf 878297595049787416) (lf 110510650499205) (lf 110510650499205)) (node (lf 1400875) (lf 6715317487938654404632) (lf 1400875) (lf 1400875)) (node (lf 128106595147973) (lf 891806195512819754) (lf 128106595147973) (lf 128106595147973)) (node (lf 69826438094895) (lf 8781596026274342125606) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 927828394321764490) (lf 1080953531370700830) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1450033) (lf 7896044218846057807900) (lf 1450033) (lf 1450033)) (node (lf 8191291231262545068174) (lf 1044909887320145928) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1056895)) (node (node (lf 828750302635262088) (lf 1080962877555081268) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 3825655861) (lf 9371909876321398472788) (lf 3825655861) (lf 3825655861)) (node (lf 14967038163) (lf 909805195020648462) (lf 14967038163) (lf 14967038163)) (lf 3162411)) (node (node (lf 999903581619609754) (lf 117660831416406) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 12819325087) (lf 90170758299670) (lf 12819325087) (lf 12819325087)) (node (lf 8523604055) (lf 945849385739436054) (lf 8523604055) (lf 8523604055)) (lf 3506545))) (node (node (node (lf 10403045515) (lf 107212585271320) (lf 10403045515) (lf 10403045515)) (node (lf 11068316686594672508964) (lf 6862900447727854010392) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 181424653697099) (lf 891820489163980868) (lf 181424653697099) (lf 181424653697099)) (node (lf 16175194345) (lf 7748542335944778924082) (lf 16175194345) (lf 16175194345))) (node (node (lf 114908697043081) (lf 963877533915988008) (lf 114908697043081) (lf 114908697043081)) (node (lf 11879653521) (lf 6715398556030482104350) (lf 11879653521) (lf 11879653521)) (node (lf 14027448525) (lf 6567806576947399835656) (lf 14027448525) (lf 14027448525)) (lf 3178765)) (node (node (lf 120407194837147) (lf 981891933633462330) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416524441) (lf 945844441561317384) (lf 12416524441) (lf 12416524441)) (node (lf 16711885015) (lf 7231889366900686536718) (lf 16711885015) (lf 16711885015)) (lf 3350935)) (node (node (lf 1351717) (lf 6198790635077291409424) (lf 1351717) (lf 1351717)) (node (lf 1564857) (lf 765696601867165722) (lf 1564857) (lf 1564857)) (node (lf 778273) (lf 1044946171204288534) (lf 778273) (lf 778273)) (lf 3539325)))) (node (node (node (node (lf 873787397950750852) (lf 810737552788455440) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 100067236438178) (lf 7822122127965194256400) (lf 100067236438178) (lf 100067236438178)) (node (lf 178125984563269) (lf 945846087204503585) (lf 178125984563269) (lf 178125984563269)) (node (lf 1712289) (lf 7305712384087305895972) (lf 1712289) (lf 1712289))) (node (node (lf 95118293082253) (lf 1080953531236483100) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941189349391) (lf 6715326497336932417564) (lf 26941189349391) (lf 26941189349391)) (node (lf 14832738507) (lf 1157552661139882058) (lf 14832738507) (lf 14832738507)) (lf 17047404726)) (node (node (lf 117108257235091) (lf 1080958479508570156) (lf 117108257235091) (lf 117108257235091)) (node (lf 103915996995733) (lf 7600842277067709333544) (lf 103915996995733) (lf 103915996995733)) (node (lf 1744981) (lf 882782497342144524) (lf 1744981) (lf 1744981)) (lf 3375385)) (node (node (lf 85837127663781805736230924) (lf 954875284275494988) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12550758555) (lf 725160913396727822) (lf 12550758555) (lf 12550758555)) (node (lf 14698569931) (lf 7305712375291212873748) (lf 14698569931) (lf 14698569931)) (lf 3457357))) (node (node (node (lf 319503) (lf 1116982327450206224) (lf 319503) (lf 319503)) (node (lf 128105521160359) (lf 711647914283483152) (lf 128105521160359) (lf 128105521160359)) (node (lf 113263121064130) (lf 1157536166049300518) (lf 113263121064130) (lf 113263121064130)) (node (lf 136355079848104) (lf 7305793449980110340134) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 43433863553039) (lf 878304192522305566) (lf 43433863553039) (lf 43433863553039)) (node (lf 131403384971431) (lf 7379481341585722294300) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912858300559) (lf 8559928836122088685576) (lf 114912858300559) (lf 114912858300559)) (lf 17047437498)) (node (node (lf 47832447000599) (lf 1080971124630487086) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638307680295) (lf 9150666020136072118318) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564368533) (lf 7748434228663000907788) (lf 14564368533) (lf 14564368533)) (lf 3178789)) (node (node (lf 17044242358287) (lf 1144027565989544014) (lf 17044242358287) (lf 17044242358287)) (node (lf 12684992669) (lf 1157533965415399438) (lf 12684992669) (lf 12684992669)) (node (lf 14832853205) (lf 765703198936973334) (lf 14832853205) (lf 14832853205)) (lf 3473761))) (node (node (node (lf 110511187435657) (lf 878304192119652376) (lf 110511187435657) (lf 110511187435657)) (node (lf 163831125229611) (lf 7600761203478323494936) (lf 163831125229611) (lf 163831125229611)) (node (lf 128106595147913) (lf 945849385739436065) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507191861423) (lf 7453286339975785627690) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1187857) (lf 783718705078321192) (lf 1187857) (lf 1187857)) (node (lf 3288703017) (lf 1144000075715805212) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092016033906830) (lf 6125057697579801018376) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2105599)) (node (node (lf 7969822190145161560200) (lf 918834390481076278) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3825639449) (lf 88519813021704) (lf 3825639449) (lf 3825639449)) (node (lf 1777753) (lf 6567734522651896659982) (lf 1777753) (lf 1777753)) (lf 3326251)) (node (node (lf 270367) (lf 1117012565295038554) (lf 270367) (lf 270367)) (node (lf 17114325175) (lf 97867339808790) (lf 17114325175) (lf 17114325175)) (node (lf 8523603999) (lf 891810587452260374) (lf 8523603999) (lf 8523603999)) (lf 3424633))) (node (node (node (lf 13624369291) (lf 774708756574732316) (lf 13624369291) (lf 13624369291)) (node (lf 11879686315) (lf 7822131139562495524888) (lf 11879686315) (lf 11879686315)) (node (lf 981897982156300482) (lf 1044942876494856260) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16175145137) (lf 8781541999571487998020) (lf 16175145137) (lf 16175145137))) (node (node (lf 7674638256168252850312) (lf 1080971124227833896) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3959873587) (lf 783713204902936606) (lf 3959873587) (lf 3959873587)) (node (lf 14027432137) (lf 7305712368694143107080) (lf 14027432137) (lf 14027432137)) (lf 3293453)) (node (node (lf 120407060603019) (lf 927851485340483656) (lf 120407060603019) (lf 120407060603019)) (node (lf 32439015923739) (lf 1071945231127920648) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564368537) (lf 8781532962685419290638) (lf 14564368537) (lf 14564368537)) (lf 3522881)) (node (node (lf 160532187676709) (lf 6862873421732043227152) (lf 160532187676709) (lf 160532187676709)) (node (lf 1548473) (lf 891797393312587802) (lf 1548473) (lf 1548473)) (node (lf 729121) (lf 6272640667264605274138) (lf 729121) (lf 729121)) (lf 3441023)))) (node (node (node (node (lf 13221568645) (lf 900809545336029200) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241189) (lf 9150287701274697891856) (lf 57727112241189) (lf 57727112241189)) (node (lf 954875284611965122) (lf 1071946882073083940) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1908841) (lf 8781695104366632828964) (lf 1908841) (lf 1908841))) (node (node (lf 112710479093893) (lf 107212853706780) (lf 112710479093893) (lf 112710479093893)) (node (lf 61027123585067) (lf 7822131141761518780444) (lf 61027123585067) (lf 61027123585067)) (node (lf 14027432077) (lf 1071972170840522834) (lf 14027432077) (lf 14027432077)) (lf 2040041)) (node (node (lf 117110136316053) (lf 900815593925050414) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170901) (lf 819747499480105000) (lf 12148170901) (lf 12148170901)) (node (lf 12544200348022960848916) (lf 1044912086343401484) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3162395)) (node (node (lf 103914386186381) (lf 1117004868713644108) (lf 103914386186381) (lf 103914386186381)) (node (lf 4094124061) (lf 738678859104550926) (lf 4094124061) (lf 4094124061)) (node (lf 8191345281055680184474) (lf 7748542319452104507412) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3227987))) (node (node (node (lf 581671) (lf 734172511369134104) (lf 581671) (lf 581671)) (node (lf 128104447385737) (lf 7379481334988652527632) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259987013) (lf 1157555957258895398) (lf 57729259987013) (lf 57729259987013)) (node (lf 1966252) (lf 8781532975879558823974) (lf 1966252) (lf 1966252))) (node (node (lf 113809185431691) (lf 918841536971112478) (lf 113809185431691) (lf 113809185431691)) (node (lf 131404458746023) (lf 8855220867485170778140) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405532717255) (lf 738665108095549448) (lf 131405532717255) (lf 131405532717255)) (lf 1720445434923302974)) (node (node (lf 13745439023113) (lf 819754099167117364) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107957927) (lf 954863184882860086) (lf 101717107957927) (lf 101717107957927)) (node (lf 8117540287063797563540) (lf 7748542315054057996300) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3309861)) (node (node (lf 86441664369572614550798350) (lf 981901280086278228) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228341791) (lf 1071934784021995534) (lf 4228341791) (lf 4228341791)) (node (lf 14832803997) (lf 909818389160312854) (lf 14832803997) (lf 14832803997)) (lf 3211631))) (node (node (node (lf 900803498022609028) (lf 927848735823216664) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 102816082649227) (lf 8855139800492854706200) (lf 102816082649227) (lf 102816082649227)) (node (lf 8560262142083443769540) (lf 1157555957527330858) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 131957436039342) (lf 8781532978078582079530) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 82209907429036952849055752) (lf 837761900606865448) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 7583703057) (lf 6420241643651337650206) (lf 7583703057) (lf 7583703057)) (node (lf 7583965263) (lf 8560027915313891016712) (lf 7583965263) (lf 7583965263)) (lf 3318163)) (node (node (lf 50031738724379) (lf 963870386754863158) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120639513) (lf 765700456466169864) (lf 8120639513) (lf 8120639513)) (node (lf 5973401625) (lf 6567788565847425204238) (lf 5973401625) (lf 5973401625)) (lf 3457327)) (node (node (lf 1319071) (lf 131954482577520) (lf 1319071) (lf 1319071)) (node (lf 516129) (lf 108862456250390) (lf 516129) (lf 516129)) (node (lf 14967070879) (lf 891820483057057814) (lf 14967070879) (lf 14967070879)) (lf 3187075))) (node (node (node (lf 42333143965709) (lf 878300893853155356) (lf 42333143965709) (lf 42333143965709)) (node (lf 12684992683) (lf 9150296712871999160344) (lf 12684992683) (lf 12684992683)) (node (lf 981897982089117834) (lf 909835987185123398) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2031828) (lf 8781596046065551425610) (lf 2031828) (lf 2031828))) (node (node (lf 14161191059) (lf 1144006675268616232) (lf 14161191059) (lf 14161191059)) (node (lf 837769598330101922) (lf 7379535385880762466334) (lf 837769598330101922) (lf 837769598330101922)) (node (lf 14027399313) (lf 8781451894593591590920) (lf 14027399313) (lf 14027399313)) (lf 3440913)) (node (node (lf 102815008776331) (lf 963880282359513160) (lf 102815008776331) (lf 102815008776331)) (node (lf 103916399648923) (lf 88520081457164) (lf 103916399648923) (lf 103916399648923)) (node (lf 1794139) (lf 747678904554274836) (lf 1794139) (lf 1794139)) (lf 3293509)) (node (node (lf 774711505958748292) (lf 8043465042451602014224) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1515697) (lf 747687700647411745) (lf 1515697) (lf 1515697)) (node (lf 1827033) (lf 7748524308352129875994) (lf 1827033) (lf 1827033)) (lf 734170311808974864))))) (node (node (node (node (node (lf 1335429) (lf 878288798419763216) (lf 1335429) (lf 1335429)) (node (lf 3154452519) (lf 6198808649475800924176) (lf 3154452519) (lf 3154452519)) (node (lf 9445588753034933305504) (lf 1157518573728776228) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1810641) (lf 7305658340891777351716) (lf 1810641) (lf 1810641))) (node (node (lf 1207006484530069517) (lf 927831143905607708) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 103915460010125) (lf 7527046284777389129752) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249052440094493458500) (lf 1044943976006484038) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 17114800343)) (node (node (lf 29139004497941) (lf 900814494413422636) (lf 29139004497941) (lf 29139004497941)) (node (lf 33538661834789) (lf 900806795214782494) (lf 33538661834789) (lf 33538661834789)) (node (lf 1522266157846528083) (lf 8781289767206029213708) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 3195157)) (node (node (lf 8043492070650799079562) (lf 1080973874818842696) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015911276699) (lf 882794047046451212) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832853203) (lf 945837291111366676) (lf 14832853203) (lf 14832853203)) (lf 3539273))) (node (node (node (lf 13221666949) (lf 927848735286345744) (lf 13221666949) (lf 13221666949)) (node (lf 89464347826477860678565896) (lf 6641539514444890226704) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1630279) (lf 882796790993436705) (lf 1630279) (lf 1630279)) (node (lf 136905372803273) (lf 7748398214159633039398) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7527046280383705464964) (lf 878296495940796446) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318524510375) (lf 6420223628153316507676) (lf 97318524510375) (lf 97318524510375)) (node (lf 1695823) (lf 8559919828922833928200) (lf 1695823) (lf 1695823)) (lf 16711884985)) (node (node (lf 7822122132367603810436) (lf 927848737299611694) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12685058213) (lf 7600878309163263246382) (lf 12685058213) (lf 12685058213)) (node (lf 14832804051) (lf 6567788564747913576460) (lf 14832804051) (lf 14832804051)) (lf 3473693)) (node (node (lf 121508719730837) (lf 963883580894396494) (lf 121508719730837) (lf 121508719730837)) (node (lf 8389107757) (lf 1157518572252381198) (lf 8389107757) (lf 8389107757)) (node (lf 6241869853) (lf 747687700647411734) (lf 6241869853) (lf 6241869853)) (lf 3391835))) (node (node (node (lf 40134926082057) (lf 774708756306296856) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118005452542083208) (lf 6346382606463792283672) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 99135754527527676485861384) (lf 882798990016725025) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 69826572574799) (lf 7748542329347709157414) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113810124955787) (lf 963877533244899358) (lf 113810124955787) (lf 113810124955787)) (node (lf 8781442908838841073806) (lf 819740902410338332) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405532684431) (lf 891787497707847688) (lf 131405532684431) (lf 131405532684431)) (lf 17114718399)) (node (node (lf 101715094446217) (lf 954870335466537012) (lf 101715094446217) (lf 101715094446217)) (node (lf 12819292327) (lf 9371873840927309676616) (lf 12819292327) (lf 12819292327)) (node (lf 119311441748167) (lf 765690004797308942) (lf 119311441748167) (lf 119311441748167)) (lf 3408169)) (node (node (lf 122608365592719) (lf 1080981571400237142) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341855) (lf 1044916484390002708) (lf 8523341855) (lf 8523341855)) (node (lf 6376087631) (lf 882798990016725014) (lf 6376087631) (lf 6376087631)) (lf 3441009))) (node (node (node (lf 10403029131) (lf 1080953530968047640) (lf 10403029131) (lf 10403029131)) (node (lf 1417261) (lf 6346391613663047041048) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443753096) (lf 1044932977064558625) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13577380161132323012656) (lf 7453376416366379712562) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 114908697059465) (lf 954855490918711336) (lf 114908697059465) (lf 114908697059465)) (node (lf 11879686313) (lf 7895981169550786134046) (lf 11879686313) (lf 11879686313)) (node (lf 7583965257) (lf 7748380183268449107976) (lf 7583965257) (lf 7583965257)) (lf 3514795)) (node (node (lf 87421711769747) (lf 100066497888310) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416622761) (lf 1157533965012746248) (lf 12416622761) (lf 12416622761)) (node (lf 8120901657) (lf 8560036925811680657422) (lf 8120901657) (lf 8120901657)) (lf 3391803)) (node (node (lf 1368227) (lf 139651063988348) (lf 1368227) (lf 1368227)) (node (lf 401441) (lf 130852689133590) (lf 401441) (lf 401441)) (node (lf 14966972575) (lf 945864778902454294) (lf 14966972575) (lf 14966972575)) (lf 3441021)))) (node (node (node (node (lf 1597579) (lf 878296495001272336) (lf 1597579) (lf 1597579)) (node (lf 100617059377319) (lf 7379400270195359711248) (lf 100617059377319) (lf 100617059377319)) (node (lf 1728707) (lf 891802896977936420) (lf 1728707) (lf 1728707)) (node (lf 2105561) (lf 8781397866791225835556) (lf 2105561) (lf 2105561))) (node (node (lf 112710479093899) (lf 963877533110681628) (lf 112710479093899) (lf 112710479093899)) (node (lf 6936768500368374268044) (lf 6198817663272125448220) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724082829) (lf 945866977925742625) (lf 114912724082829) (lf 114912724082829)) (lf 17047683286)) (node (node (lf 1243039680132481045) (lf 954870334929666092) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 101716973740197) (lf 954849990743326750) (lf 101716973740197) (lf 101716973740197)) (node (lf 963886882651390098) (lf 747674506507763724) (lf 963886882651390098) (lf 963886882651390098)) (lf 3326229)) (node (node (lf 15944730714125) (lf 1144024269602144328) (lf 15944730714125) (lf 15944730714125)) (node (lf 102816351084699) (lf 1044912086343491596) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245066907) (lf 6272640663966070390804) (lf 122610245066907) (lf 122610245066907)) (lf 3293515))) (node (node (node (lf 319497) (lf 981891930814890000) (lf 319497) (lf 319497)) (node (lf 128104447402149) (lf 7822131135164449013776) (lf 128104447402149) (lf 128104447402149)) (node (lf 5839118407) (lf 891803996489564198) (lf 5839118407) (lf 5839118407)) (node (lf 136355549880520) (lf 7453286337776762372134) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 1171471) (lf 878300893987373086) (lf 1171471) (lf 1171471)) (node (lf 131403519221903) (lf 7600833263271384809500) (lf 131403519221903) (lf 131403519221903)) (node (lf 61028197523471) (lf 6124958618387998687240) (lf 61028197523471) (lf 61028197523471)) (lf 2080954)) (node (node (lf 30238650343447) (lf 981880387217866798) (lf 30238650343447) (lf 30238650343447)) (node (lf 1499191) (lf 9150485876150976970798) (lf 1499191) (lf 1499191)) (node (lf 14295916693) (lf 7748398199865981878284) (lf 14295916693) (lf 14295916693)) (lf 3440927)) (node (node (lf 8117414157133615939724) (lf 1080977173353726030) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685107357) (lf 1157532865903755278) (lf 12685107357) (lf 12685107357)) (node (lf 8389369933) (lf 945846087204503574) (lf 8389369933) (lf 8389369933)) (lf 3375457))) (node (node (node (lf 92919001325701) (lf 810737553325326360) (lf 92919001325701) (lf 92919001325701)) (node (lf 32438747504683) (lf 6862891440528599253016) (lf 32438747504683) (lf 32438747504683)) (node (lf 110514274869385) (lf 1157533967294447658) (lf 110514274869385) (lf 110514274869385)) (node (lf 1648379043718479918) (lf 8781695105466144456742) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 927837190414786698) (lf 1116982328389730334) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 3288719401) (lf 8855274910680699322396) (lf 3288719401) (lf 3288719401)) (node (lf 8781587041621250719886) (lf 1071931485487022088) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1056893)) (node (node (lf 972865490711117960) (lf 1116991674574110772) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 3825655849) (lf 88520216551438) (lf 3825655849) (lf 3825655849)) (node (lf 14430134471) (lf 945833992576483342) (lf 14430134471) (lf 14430134471)) (lf 3195179)) (node (node (lf 8191210140627843104910) (lf 1144031966183538774) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325179) (lf 91270269943830) (lf 17114325179) (lf 17114325179)) (node (lf 6376054815) (lf 1044928579017981974) (lf 6376054815) (lf 6376054815)) (lf 3539313))) (node (node (node (lf 11476787339) (lf 734173611149213724) (lf 11476787339) (lf 11476787339)) (node (lf 11068316686594672508940) (lf 7379409281792660979736) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 181425459003467) (lf 1157533969039278148) (lf 181425459003467) (lf 181425459003467)) (node (lf 16175194321) (lf 8781560004074392862770) (lf 16175194321) (lf 16175194321))) (node (node (lf 114910844559497) (lf 981877088682983464) (lf 114910844559497) (lf 114910844559497)) (node (lf 16174686377) (lf 7379481342685233922078) (lf 16174686377) (lf 16174686377)) (node (lf 14027448521) (lf 7748398197666958622728) (lf 14027448521) (lf 14027448521)) (lf 3195149)) (node (node (lf 102814874558611) (lf 1080971125435793466) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711622825) (lf 1044909887320236040) (lf 16711622825) (lf 16711622825)) (node (lf 14564384921) (lf 7305676343195658960910) (lf 14564384921) (lf 14564384921)) (lf 3408193)) (node (node (lf 29140078370853) (lf 6346364587667236257808) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564849) (lf 765700457674129434) (lf 1564849) (lf 1564849)) (node (lf 761945) (lf 1071967769371164694) (lf 761945) (lf 761945)) (lf 3359103)))) (node (node (node (node (lf 9463472261) (lf 878300893047848976) (lf 9463472261) (lf 9463472261)) (node (lf 1384489) (lf 7895909104260166680592) (lf 1384489) (lf 1384489)) (node (lf 178126521434181) (lf 1044925280483049505) (lf 178126521434181) (lf 178126521434181)) (node (lf 9445732885817342951584) (lf 8560172045895129923620) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 112710479126669) (lf 1080971123422527516) (lf 112710479126669) (lf 112710479126669)) (node (lf 61026184060967) (lf 7379409283991684235292) (lf 61026184060967) (lf 61026184060967)) (node (lf 13758980237) (lf 1071967769371164705) (lf 13758980237) (lf 13758980237)) (lf 1693423836756377656)) (node (node (lf 99516339626131) (lf 1116987276527599660) (lf 99516339626131) (lf 99516339626131)) (node (lf 12685058227) (lf 8855220874082240544808) (lf 12685058227) (lf 12685058227)) (node (lf 46734814781461) (lf 891789696731103244) (lf 46734814781461) (lf 46734814781461)) (lf 3424537)) (node (node (lf 86322065875085) (lf 963882483530252364) (lf 86322065875085) (lf 86322065875085)) (node (lf 7010609527555859234970) (lf 88520215674894) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 120410684874907) (lf 8781451901190661357588) (lf 120410684874907) (lf 120410684874907)) (lf 3359055))) (node (node (node (lf 581647) (lf 89619862355984) (lf 581647) (lf 581647)) (node (lf 128104447402121) (lf 6420241635954756255760) (lf 128104447402121) (lf 128104447402121)) (node (lf 117661167575234) (lf 1044926379994693665) (lf 117661167575234) (lf 117661167575234)) (node (lf 1117024664621220008) (lf 7453367402570055188518) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 43433863667727) (lf 900809546275553310) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015105904783) (lf 7600842270470639566876) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405666967751) (lf 666607513118081032) (lf 131405666967751) (lf 131405666967751)) (lf 208915800236124)) (node (node (lf 47832447049751) (lf 95668451377198) (lf 47832447049751) (lf 47832447049751)) (node (lf 30239992635415) (lf 7896107283534492270646) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832804037) (lf 8560090967907697573900) (lf 14832804037) (lf 14832804037)) (lf 3195173)) (node (node (lf 52228882915351) (lf 963886879429279828) (lf 52228882915351) (lf 52228882915351)) (node (lf 851282596235411612) (lf 945844441963970574) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 14832853197) (lf 801731996492808214) (lf 14832853197) (lf 14832853197)) (lf 3490145))) (node (node (node (lf 110512261177481) (lf 900809545872900120) (lf 110512261177481) (lf 110512261177481)) (node (lf 102816082665643) (lf 7822122132363240767512) (lf 102816082665643) (lf 102816082665643)) (node (lf 128106595131529) (lf 1157540564364312618) (lf 128106595131529) (lf 128106595131529)) (node (lf 140203773255855) (lf 7748434245155675324458) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 82208726765350394861289480) (lf 878297596123529256) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3288702993) (lf 6346436652957855711262) (lf 3288702993) (lf 3288702993)) (node (lf 1712209) (lf 6567779555349635563528) (lf 1712209) (lf 1712209)) (lf 2105593)) (node (node (lf 1269787) (lf 927841589735833654) (lf 1269787) (lf 1269787)) (node (lf 8120639541) (lf 738678858701897736) (lf 8120639541) (lf 8120639541)) (node (lf 5973401685) (lf 6125057700878335901710) (lf 5973401685) (lf 5973401685)) (lf 3440941)) (node (node (lf 270365) (lf 119857707188314) (lf 270365) (lf 270365)) (node (lf 12819226783) (lf 107756703195158) (lf 12819226783) (lf 12819226783)) (node (lf 14967070935) (lf 909824986230177814) (lf 14967070935) (lf 14967070935)) (lf 3449251))) (node (node (node (lf 13624500363) (lf 783715955829489692) (lf 13624500363) (lf 13624500363)) (node (lf 95119232770189) (lf 7895918115857467949080) (lf 95119232770189) (lf 95119232770189)) (node (lf 8043708269824413548682) (lf 1157552660737228868) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9445818464106941382832) (lf 8781596042767016542276) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 7674638256168252833928) (lf 1116985077504344104) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1378133375436881971) (lf 7379517371482252951582) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 16174948557) (lf 7453286321284087955464) (lf 16174948557) (lf 16174948557)) (lf 3326221)) (node (node (lf 120409073885339) (lf 927851487487967304) (lf 120409073885339) (lf 120409073885339)) (node (lf 11584834534455804051498) (lf 639588115115261964) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 16711885001) (lf 7748524301755060109326) (lf 16711885001) (lf 16711885001)) (lf 3547567)) (node (node (lf 99517413531813) (lf 7526956208386795044880) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548465) (lf 891801247240732698) (lf 1548465) (lf 1548465)) (node (lf 663585) (lf 7305658335394219212826) (lf 663585) (lf 663585)) (lf 3473791)))) (node (node (node (node (lf 10000375941) (lf 900827137522073616) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241161) (lf 9371648630159615164432) (lf 57727112241161) (lf 57727112241161)) (node (lf 7822338331541218279556) (lf 1157555957124677668) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66528037642313) (lf 6567806593440074252326) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112711552835717) (lf 1144021518205829148) (lf 112711552835717) (lf 112711552835717)) (node (lf 61026049810447) (lf 7895918118056491204636) (lf 61026049810447) (lf 61026049810447)) (node (lf 14832738501) (lf 1157555961688080488) (lf 14832738501) (lf 14832738501)) (lf 2040025)) (node (node (lf 99516339626117) (lf 900827139535339566) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973625493) (lf 7600959370658021179432) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544200349672429617172) (lf 6567779557548658819084) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3195163)) (node (node (lf 121506572230797) (lf 112161125793868) (lf 121506572230797) (lf 121506572230797)) (node (lf 8389107771) (lf 747686058359308302) (lf 8389107771) (lf 8389107771)) (node (lf 1810525) (lf 8781596016378737475604) (lf 1810525) (lf 1810525)) (lf 3391829))) (node (node (node (lf 1122313) (lf 878287699444989976) (lf 1122313) (lf 1122313)) (node (lf 128104984289417) (lf 819734305340571664) (lf 128104984289417) (lf 128104984289417)) (node (lf 40136939708425) (lf 801734195516096545) (lf 40136939708425) (lf 40136939708425)) (node (lf 16107798700) (lf 7453376409769309945894) (lf 16107798700) (lf 16107798700))) (node (node (lf 96217938927759) (lf 927831144039825438) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403384938639) (lf 783712105391308828) (lf 131403384938639) (lf 131403384938639)) (node (lf 113813078204559) (lf 747672307484508168) (lf 113813078204559) (lf 113813078204559)) (lf 14093889002892771967038)) (node (node (lf 48929945346069) (lf 900818892459933748) (lf 48929945346069) (lf 48929945346069)) (node (lf 12416639155) (lf 1080963974449463350) (lf 12416639155) (lf 12416639155)) (node (lf 1761367) (lf 8560235083095773691916) (lf 1761367) (lf 1761367)) (lf 3326245)) (node (node (lf 86441664369572614550765582) (lf 1080980471888609364) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4228309039) (lf 1071945231530573838) (lf 4228309039) (lf 4228309039)) (node (lf 14832738461) (lf 945847186716147734) (lf 14832738461) (lf 14832738461)) (lf 3285391))) (node (node (node (lf 900812294115631236) (lf 963859940656201752) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 837765199746654370) (lf 9150287705672744402968) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 7969930299079227113608) (lf 882803388063301665) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1144046262788145326) (lf 7748524317148222898218) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 79724190736521) (lf 900812295390167080) (lf 79724190736521) (lf 79724190736521)) (node (lf 11879702701) (lf 7379472335485979164702) (lf 11879702701) (lf 11879702701)) (node (lf 5436465169) (lf 8781388844198808289288) (lf 5436465169) (lf 5436465169)) (lf 3350935)) (node (node (lf 50031738740763) (lf 963877534855512118) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416639157) (lf 801729253485199368) (lf 12416639157) (lf 12416639157)) (node (lf 5973385289) (lf 7231871352502177021966) (lf 5973385289) (lf 5973385289)) (lf 3522863)) (node (node (lf 1319069) (lf 1144046257687216240) (lf 1319069) (lf 1319069)) (node (lf 499769) (lf 111055640731670) (lf 499769) (lf 499769)) (node (lf 14967038159) (lf 945863679390810134) (lf 14967038159) (lf 14967038159)) (lf 3219847))) (node (node (node (lf 42334217707533) (lf 819744752848519196) (lf 42334217707533) (lf 42334217707533)) (node (lf 11611234445) (lf 711652312329994264) (lf 11611234445) (lf 11611234445)) (node (lf 1679437) (lf 1157536168196784198) (lf 1679437) (lf 1679437)) (lf 2031796)) (node (node (lf 12013756563) (lf 783720904101576748) (lf 12013756563) (lf 12013756563)) (node (lf 819754100241744018) (lf 7527109338470707314718) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 16174948497) (lf 8560172030501967134728) (lf 16174948497) (lf 16174948497)) (lf 3457297)) (node (node (lf 120409073901723) (lf 963880284506996808) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107379) (lf 693631310643806220) (lf 12685107379) (lf 12685107379)) (node (lf 50033349713947) (lf 765693303332192276) (lf 50033349713947) (lf 50033349713947)) (lf 3342661)) (node (node (lf 810740302977712260) (lf 8855121781696298680336) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1515681) (lf 747687708901818404) (lf 1515681) (lf 1515681)) (node (lf 1827025) (lf 8560181047596826542106) (lf 1827025) (lf 1827025)) (lf 878285499884830736))))) (node (node (node (node (node (lf 1597573) (lf 756694357259911184) (lf 1597573) (lf 1597573)) (node (lf 3691323431) (lf 6346382602065745772560) (lf 3691323431) (lf 3691323431)) (node (lf 1614019) (lf 801730896981164065) (lf 1614019) (lf 1614019)) (node (lf 2105565) (lf 7453232293481722200100) (lf 2105565) (lf 2105565))) (node (node (lf 1207006484530167821) (lf 927848736091652124) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12684992677) (lf 7895981166252251250712) (lf 12684992677) (lf 12684992677)) (node (lf 12249052440094493458444) (lf 1157552660871446598) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 17114800311)) (node (node (lf 46731190542357) (lf 918828892922937388) (lf 46731190542357) (lf 46731190542357)) (node (lf 29140480991253) (lf 7896134291938117009438) (lf 29140480991253) (lf 29140480991253)) (node (lf 120410953392339) (lf 666609712141336588) (lf 120410953392339) (lf 120410953392339)) (lf 3227925)) (node (node (lf 8043618171440365453450) (lf 1117002669690388552) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819325107) (lf 891789696731193356) (lf 12819325107) (lf 12819325107)) (node (lf 121510733439131) (lf 1071938082556788756) (lf 121510733439131) (lf 121510733439131)) (lf 3162443))) (node (node (node (lf 13221798021) (lf 954870333050617872) (lf 13221798021) (lf 13221798021)) (node (lf 97318121824421) (lf 6862900443329807499280) (lf 97318121824421) (lf 97318121824421)) (node (lf 47834058006599) (lf 882796797234806822) (lf 47834058006599) (lf 47834058006599)) (node (lf 136905372803241) (lf 8560054953404329705510) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7527046286980976582794) (lf 783715955963707422) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318524510351) (lf 7600815248872875294748) (lf 97318524510351) (lf 97318524510351)) (node (lf 61028197556295) (lf 8781280757807751200776) (lf 61028197556295) (lf 61028197556295)) (lf 16712016057)) (node (node (lf 7822230218758660702340) (lf 954870335063883822) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12685058197) (lf 819750798014988334) (lf 12685058197) (lf 12685058197)) (node (lf 121510330785941) (lf 7305658327697637818380) (lf 121510330785941) (lf 121510330785941)) (lf 3490077)) (node (node (lf 6936696433977169445004) (lf 981897979403911246) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8389107741) (lf 801729253887852558) (lf 8389107741) (lf 8389107741)) (node (lf 6241820749) (lf 765702099425329174) (lf 6241820749) (lf 6241820749)) (lf 3490139))) (node (node (node (lf 84122371432581) (lf 878296495538143256) (lf 84122371432581) (lf 84122371432581)) (node (lf 8560118009301034123400) (lf 6420169582758764707864) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912455614661) (lf 1157532867782803498) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826572574767) (lf 8781559997477323096102) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 113811198828687) (lf 981874339568369694) (lf 113811198828687) (lf 113811198828687)) (node (lf 8781505959783715651726) (lf 7379535384781250838556) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131406606491791) (lf 909801896485765128) (lf 131406606491791) (lf 131406606491791)) (lf 17114718431)) (node (node (lf 119307280490633) (lf 963869287243235380) (lf 119307280490633) (lf 119307280490633)) (node (lf 855785096552530086) (lf 9150666037728258162766) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14564384967) (lf 801718802353143822) (lf 14564384967) (lf 14564384967)) (lf 3424553)) (node (node (lf 855771900802187406) (lf 1117010366271782998) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 12819325111) (lf 88521021014038) (lf 12819325111) (lf 12819325111)) (node (lf 6376087583) (lf 891806189405683734) (lf 6376087583) (lf 6376087583)) (lf 3457393))) (node (node (node (lf 11476770955) (lf 1116982327987077144) (lf 11476770955) (lf 11476770955)) (node (lf 33538124898341) (lf 6420178589958019465240) (lf 33538124898341) (lf 33538124898341)) (node (lf 1663051) (lf 1071954578654478386) (lf 1663051) (lf 1663051)) (node (lf 111225898279995991730552880) (lf 7748524321546269409330) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 114910844559503) (lf 954870334661230632) (lf 114910844559503) (lf 114910844559503)) (node (lf 11879686289) (lf 8043555122140730982430) (lf 11879686289) (lf 11879686289)) (node (lf 5436416017) (lf 8560036922513145774088) (lf 5436416017) (lf 5436416017)) (lf 3547567)) (node (node (lf 87421711769739) (lf 918841538850160698) (lf 87421711769739) (lf 87421711769739)) (node (lf 12416622745) (lf 909815644542287880) (lf 12416622745) (lf 12416622745)) (node (lf 14564384981) (lf 8781397854696597929998) (lf 14564384981) (lf 14564384981)) (lf 3506491)) (node (node (lf 1400995) (lf 5756068777307456864272) (lf 1400995) (lf 1400995)) (node (lf 96718788214909369626001440) (lf 738675003700289562) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587295) (lf 1044943972181000214) (lf 17114587295) (lf 17114587295)) (lf 3473789)))) (node (node (node (node (lf 1335443) (lf 783715955024183312) (lf 1335443) (lf 1335443)) (node (lf 95668787273890) (lf 7526974222785304559632) (lf 95668787273890) (lf 95668787273890)) (node (lf 1613893) (lf 909817289648668705) (lf 1613893) (lf 1613893)) (node (lf 1777825) (lf 7748398213060121411620) (lf 1777825) (lf 1777825))) (node (node (lf 112711552835723) (lf 981874339434151964) (lf 112711552835723) (lf 112711552835723)) (node (lf 1433647) (lf 6346391615862070296604) (lf 1433647) (lf 1433647)) (node (lf 13758980293) (lf 1157540566511796298) (lf 13758980293) (lf 13758980293)) (lf 17047683254)) (node (node (lf 1243039680132513813) (lf 963864889196724268) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 101716973740181) (lf 1144001175227432990) (lf 101716973740181) (lf 101716973740181)) (node (lf 981901281160872082) (lf 765688905285681164) (lf 981901281160872082) (lf 981901281160872082)) (lf 3211543)) (node (node (lf 85837127663781805736280084) (lf 927853684363739212) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12550824107) (lf 1071933684510367756) (lf 12550824107) (lf 12550824107)) (node (lf 14967070923) (lf 7305658332095684329492) (lf 14967070923) (lf 14967070923)) (lf 3342667))) (node (node (node (lf 581641) (lf 1080953530431176720) (lf 581641) (lf 581641)) (node (lf 97318121824393) (lf 7895918111459421437968) (lf 97318121824393) (lf 97318121824393)) (node (lf 118211393167559) (lf 1157533967026012198) (lf 118211393167559) (lf 118211393167559)) (node (lf 136355549880488) (lf 8560090982201348735014) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 25840603766799) (lf 819744752982736926) (lf 25840603766799) (lf 25840603766799)) (node (lf 105015105904807) (lf 7895981168451274506268) (lf 105015105904807) (lf 105015105904807)) (node (lf 100949364644900102929465358) (lf 6272532570977943535624) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 17047437498)) (node (node (lf 47830836387863) (lf 981891932828155950) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339772796967) (lf 9371846805035894243374) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564368581) (lf 7305712370893166362636) (lf 14564368581) (lf 14564368581)) (lf 3490079)) (node (node (lf 8117414157133615890572) (lf 113260637421646) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12685058221) (lf 891790796242821134) (lf 12685058221) (lf 12685058221)) (node (lf 6241755165) (lf 1044925280483049494) (lf 6241755165) (lf 6241755165)) (lf 3408225))) (node (node (node (lf 110511187370117) (lf 819744752580083736) (lf 110511187370117) (lf 110511187370117)) (node (lf 163830319906859) (lf 7379400274593406222360) (lf 163830319906859) (lf 163830319906859)) (node (lf 114912455614601) (lf 909820588183601185) (lf 114912455614601) (lf 114912455614601)) (node (lf 140203907735759) (lf 7231925411090868355114) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 927837191354318991) (lf 89620801880094) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3288719377) (lf 7822338307344378200092) (lf 3288719377) (lf 3288719377)) (node (lf 8781650092566125297806) (lf 7305604282303086018568) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1056889)) (node (node (lf 972878685320454292) (lf 98966986260532) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 3825655833) (lf 725156514947497992) (lf 3825655833) (lf 3825655833)) (node (lf 14967038151) (lf 1044913185855029262) (lf 14967038151) (lf 14967038151)) (lf 3244331)) (node (node (lf 999903581619609742) (lf 1080983768276009050) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12819292335) (lf 93461307203606) (lf 12819292335) (lf 12819292335)) (node (lf 8523604047) (lf 1071950177184858134) (lf 8523604047) (lf 8523604047)) (lf 3252619))) (node (node (node (lf 13624270987) (lf 878288799225069596) (lf 13624270987) (lf 13624270987)) (node (lf 11068316686594672459788) (lf 7526983234382605828120) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 181425459019851) (lf 1157536168062566468) (lf 181425459019851) (lf 181425459019851)) (node (lf 16175194289) (lf 8781596032871411892274) (lf 16175194289) (lf 16175194289))) (node (node (lf 7674566190327676371080) (lf 981891932425502760) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16174686353) (lf 7527055295275178770462) (lf 16174686353) (lf 16174686353)) (node (lf 16174948559) (lf 8560054936911655288840) (lf 16174948559) (lf 16174948559)) (lf 3244301)) (node (node (lf 120407060603027) (lf 918844286085726280) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711622809) (lf 1044923633363648520) (lf 16711622809) (lf 16711622809)) (node (lf 14564368585) (lf 7305712371992677990414) (lf 14564368585) (lf 14564368585)) (lf 3440961)) (node (node (lf 160531650773029) (lf 6420151563962208682000) (lf 160531650773029) (lf 160531650773029)) (node (lf 1564833) (lf 801729254693158938) (lf 1564833) (lf 1564833)) (node (lf 761889) (lf 1044950569250865174) (lf 761889) (lf 761889)) (lf 3383707)))) (node (node (node (node (lf 10000343173) (lf 819744752043212816) (lf 10000343173) (lf 10000343173)) (node (lf 31338833174565) (lf 8043483056850111528976) (lf 31338833174565) (lf 31338833174565)) (node (lf 178126521466949) (lf 1157552658589745188) (lf 178126521466949) (lf 178126521466949)) (node (lf 1597603) (lf 7748524313849688014884) (lf 1597603) (lf 1597603))) (node (node (lf 112711552868493) (lf 1116982328255512604) (lf 112711552868493) (lf 112711552868493)) (node (lf 25841409253391) (lf 7526983236581629083676) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027432133) (lf 1157555959674814538) (lf 14027432133) (lf 14027432133)) (lf 13872528070709319761976)) (node (node (lf 99516339658901) (lf 94568939749420) (lf 99516339658901) (lf 99516339658901)) (node (lf 99517816152213) (lf 9150368779262130241576) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762089264516544363790356) (lf 909804095509020684) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3490073)) (node (node (lf 103914386186389) (lf 981896879892283468) (lf 103914386186389) (lf 103914386186389)) (node (lf 1548349) (lf 725164211931660302) (lf 1548349) (lf 1548349)) (node (lf 14698569883) (lf 7748515297854340235284) (lf 14698569883) (lf 14698569883)) (lf 3457359))) (node (node (node (lf 319511) (lf 107212048400400) (lf 319511) (lf 319511)) (node (lf 97318121808009) (lf 7527046280379342618640) (lf 97318121808009) (lf 97318121808009)) (node (lf 117661570228418) (lf 1157552658723962918) (lf 117661570228418) (lf 117661570228418)) (node (lf 16174915757) (lf 7748515307749944885286) (lf 16174915757) (lf 16174915757))) (node (node (lf 87420906365067) (lf 900827138461597726) (lf 87420906365067) (lf 87420906365067)) (node (lf 131403384971407) (lf 7822203199355556839452) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912858267791) (lf 6124985639985762959368) (lf 114912858267791) (lf 114912858267791)) (lf 1711438235534327868)) (node (node (lf 10256777044239291973655) (lf 107214061666350) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 11437260579666835947542) (lf 900819989354315830) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 121510330671253) (lf 7305793435686459179020) (lf 121510330671253) (lf 121510330671253)) (lf 3227941)) (node (node (lf 86441664234464075638292494) (lf 963886881576763476) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1564735) (lf 1044923633766301710) (lf 1564735) (lf 1564735)) (node (lf 14832853149) (lf 882796790993436694) (lf 14832853149) (lf 14832853149)) (lf 3514795))) (node (node (node (lf 110512261243017) (lf 900827138058944536) (lf 110512261243017) (lf 110512261243017)) (node (lf 96218878664843) (lf 7895909108658213191704) (lf 96218878664843) (lf 96218878664843)) (node (lf 128107132035209) (lf 1157552658992398378) (lf 128107132035209) (lf 128107132035209)) (node (lf 139654084813006) (lf 8781451913285289263146) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 82209907429036952849072140) (lf 810740302842593320) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 7583703085) (lf 6715371534432717832222) (lf 7583703085) (lf 7583703085)) (node (lf 5436465229) (lf 7231862342004387381256) (lf 5436465229) (lf 5436465229)) (lf 2105585)) (node (node (lf 32437673631771) (lf 927848737836482614) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825541145) (lf 747672307484598280) (lf 3825541145) (lf 3825541145)) (node (lf 5973401673) (lf 8560027918612425900046) (lf 5973401673) (lf 5973401673)) (lf 3457325)) (node (node (lf 270361) (lf 1117024659922944112) (lf 270361) (lf 270361)) (node (lf 17114325167) (lf 107762944606230) (lf 17114325167) (lf 17114325167)) (node (lf 14967070927) (lf 1044932977064558614) (lf 14967070927) (lf 14967070927)) (lf 3506553))) (node (node (node (lf 1155085) (lf 878297595318222876) (lf 1155085) (lf 1155085)) (node (lf 11611234469) (lf 8043492068447412797464) (lf 11611234469) (lf 11611234469)) (node (lf 927853687049044106) (lf 1157555959272161348) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 679987) (lf 7748542346939895201862) (lf 679987) (lf 679987))) (node (node (lf 10403094675) (lf 92369916493864) (lf 10403094675) (lf 10403094675)) (node (lf 102816619602099) (lf 7600878300367170224158) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027432081) (lf 7748434226463977652232) (lf 14027432081) (lf 14027432081)) (lf 3375377)) (node (node (lf 102815008776339) (lf 954873083104755784) (lf 102815008776339) (lf 102815008776339)) (node (lf 11584834534455804051482) (lf 725157614727577612) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 14564270233) (lf 8781541969884674048014) (lf 14564270233) (lf 14564270233)) (lf 3178821)) (node (node (lf 6641602578041397330052) (lf 7600743184681767469072) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1548449) (lf 909811792090505242) (lf 1548449) (lf 1548449)) (node (lf 106390194915959185433296928) (lf 6567806586843004485658) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3506559)))) (node (node (node (node (lf 11074117765) (lf 918823943845543952) (lf 11074117765) (lf 11074117765)) (node (lf 57727112224777) (lf 6198817656675055681552) (lf 57727112224777) (lf 57727112224777)) (node (lf 918844288368394372) (lf 765703198936973345) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66528037642281) (lf 7231889380094826070054) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 112711552966797) (lf 756694358199435294) (lf 112711552966797) (lf 112711552966797)) (node (lf 61026049777679) (lf 8855148809891132719132) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758931085) (lf 6051162634893771505672) (lf 13758931085) (lf 13758931085)) (lf 2039993)) (node (node (lf 117108525670533) (lf 918829992434565166) (lf 117108525670533) (lf 117108525670533)) (node (lf 12416622757) (lf 8855364989270316662824) (lf 12416622757) (lf 12416622757)) (node (lf 119311307530437) (lf 7305649320498383061004) (lf 119311307530437) (lf 119311307530437)) (lf 3244315)) (node (node (lf 121508719730843) (lf 112163273277516) (lf 121508719730843) (lf 121508719730843)) (node (lf 4094074909) (lf 1157516373229092878) (lf 4094074909) (lf 4094074909)) (node (lf 6241869909) (lf 747682203089190934) (lf 6241869909) (lf 6241869909)) (lf 3424597))) (node (node (node (lf 22541666230281) (lf 734173610880778264) (lf 22541666230281) (lf 22541666230281)) (node (lf 6789194545579406164104) (lf 7600959357463881646096) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57729259986953) (lf 801734202965245994) (lf 57729259986953) (lf 57729259986953)) (node (lf 1671340) (lf 7748524314949199642662) (lf 1671340) (lf 1671340))) (node (node (lf 113810124972175) (lf 954852741804097566) (lf 113810124972175) (lf 113810124972175)) (node (lf 131404458745999) (lf 9371729701549977747484) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405532717199) (lf 765686706262425608) (lf 131405532717199) (lf 131405532717199)) (lf 2089199)) (node (node (lf 84628054252200188107210772) (lf 918833290969448500) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416639143) (lf 1144014369366966326) (lf 12416639143) (lf 12416639143)) (node (lf 47834326425623) (lf 693632409685639182) (lf 47834326425623) (lf 47834326425623)) (lf 3162407)) (node (node (lf 105014032031887) (lf 116559172304980) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228309023) (lf 738671705165406228) (lf 4228309023) (lf 4228309023)) (node (lf 995415378645057692) (lf 1044926379994693654) (lf 995415378645057692) (lf 995415378645057692)) (lf 3309935))) (node (node (node (lf 900812294652502148) (lf 963877532842246168) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 783720904639398026) (lf 702645113075236888) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8560226109437932765320) (lf 891810593559330866) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139654017433774) (lf 7748542331546732412970) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 97316511015053) (lf 918826693899681832) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879702697) (lf 7527046288075924013086) (lf 11879702697) (lf 11879702697)) (node (lf 5436448841) (lf 6272640657369000624136) (lf 5436448841) (lf 5436448841)) (lf 3416479)) (node (node (lf 1270046982769180699) (lf 981884785264377910) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12416639145) (lf 882794046778015752) (lf 12416639145) (lf 12416639145)) (node (lf 5973385241) (lf 7305658328797149446158) (lf 5973385241) (lf 5973385241)) (lf 3277107)) (node (node (lf 1319065) (lf 1144046259834699888) (lf 1319065) (lf 1319065)) (node (lf 499745) (lf 111061479538710) (lf 499745) (lf 499745)) (node (lf 17114587351) (lf 1044942872669356054) (lf 17114587351) (lf 17114587351)) (lf 3375485))) (node (node (node (lf 42334217805837) (lf 900809546141335580) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 9371657641756916432920) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 945864778902454305) (lf 42336231399437) (lf 42336231399437)) (lf 16644735156)) (node (node (lf 14161240211) (lf 810742501865848876) (lf 14161240211) (lf 14161240211)) (node (lf 837768498751226002) (lf 7822257243650597011486) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1728595) (lf 7748524298456525225992) (lf 1728595) (lf 1728595)) (lf 3490065)) (node (node (lf 120409073868947) (lf 981894680869027912) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916399583387) (lf 747686058225090572) (lf 103916399583387) (lf 103916399583387)) (node (lf 12765570287955625001034) (lf 801722100888027156) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3408201)) (node (node (lf 810742502000967812) (lf 9150269686876188377104) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 2105529) (lf 1157516374705487908) (lf 2105529) (lf 2105529)) (node (lf 2105567) (lf 6272640672762163413028) (lf 2105567) (lf 2105567)) (lf 734172510832263184))))))
set_option maxRecDepth 524288 in
private def p23514 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x292266c29f053a3882164c4d30bfa1332162c2c507da0b22626c1e71ea5311e7998f3c968f079c74b8e889687079c0368f629683079c13e82609667079c1588212965b102c30c4b1f8da61ab258bc06d01a12c566268c570876311a3eec6d70fba2c54311861f16812c5636b86d5168e18845a14b118daa2c423eec6d70daa1f72588cb15163e2c5c30e8b10947f1b5c3698a3e962b1b5c36a8b14964309a41284b1f8c3e18845964b1596662c543118b2a963b00ec61d47dd963e2c8430e8b1c8f771f743dd4f8388fa11b27c0c43b08253ade75b8252968b3adc12849df8c9619244ef4b29893e18e251fcb29168a191c5a04785960228fa0a1c14308861c663c287189eff010416a80791e91047e08f83b31ee90b6636882d90c4219a20d7c60f0c060ec40d74f7d85ce03c23dfc64d08d61e343df446189fa0bbc079445f88be182c2304ef189d63bc27bdc015002e06a27bcc4f30b6a1852333c6d10ccd3dde27d80f09eeb07740d7430d880a0c341464f73820214427abc3a70d6d05762d186cd0b8e074c1ce815d07763d5c35b4f7186c23d9a7b7c5690bba13b430a4f6d8c4a189c02e44898822137c2444f1983a6135c05a87a98bee3c640de439b83aa0e6c0ad818e8e6306e42c087a90e613dae2ad812f027d1ae636685a90d713b2620680fb1d913da603484749ecf15b40a74f6580a203227b1c2b104c53cae79584149ec30a3425186408923124403480a28f0b1dd43c24f5f8f961bfe3db86fe9e5f01947974e8d83d20ffc1fc81e306563a3234cc1d706b6159409f87d70d311b962d883a70dc93d763f487278f6e1c9a7adc44d00bd3d6620486189eaf1fac0dd86e78dce1cc2760cec10cd11b960c787270dca1fa435c4f55802e004a374c6e90f46160a7a9c06d00253a0e36a86d31d053d4603280128e2b1f5438a4f4f803a03dc0094f4d8ede0f9a4efc6d70da627744ef86189e97131432b4f4983ae050c06d87150faa1bea3ebc7d70e2f1edc38b4e8585a219a2614cc291e8e10ec7428c369e8f30bc6268299191530a66238c77053230a263ac06f002531b61d3819296c303ec286477b8ef62d84636843f18e93d1636b863a9e331ca43d646fd81ba132a371c6e30df91ea637387a88f831f04394c7ef0e511e7678c879e8dbf1b7c3ce851c9e7f08ac0fe47618ec20c22790c1e700253a2636a86d30c1a17fc744477b96c2110479f46db9e52144c20a877b0db61cec79081f09e3b3c7420a41fd83c607f27a1c1210cf53d062fb86990dc21ec279fc43d190d3cf636b86d50c22183422e862c9e773cdc2094f39882e3cde78e81f09e6b1b5436b862e9e671b5c36a82350c5d1c0637387009e631b5c36a822d0c5d3cbe07f80129e5b104c795cf1d03dd1f1e37187c696c32d945b0843b16e11e063c087d50f891d2637387489e531b5433d4f2785b613a43344f2587421ae23e8c7d10fc31f8c3f04f239e3e105a790c3030cf93c7e3be873d03e53c7639d8f1b8f561dea20cc41908b51d863b08f198faa1f9278bc1f504810c060f4839106013c5603581889e270e440c14f1181fe01ac0094f0f8da6178c30a4f0d8b6e05cc0d64eef9dda3bba785c3e70d2e1b843b74437881210da77dc4f31df505b60b8816d00250c0607e83009dcb17dc772851c9e0f17dc78386ba9e1317dc35e8f079dbe1eb2782c3b103ba04540b781aa9df3077477c4f03881a154277cc5b71df11fb63f687ef0fbd3c060ee83ad078e101217fc3cf05fe1f4a77fc50d0b353a061fd83eb1d013bf605980b114cd3bee20c845c9df3175c30a4449880e13b42eb8ef308921854238856f08453bde2ff860108093bd620c85b909453bce2d985b508453bc623884ca951329c40578a888edb1db41f3444989da112430a4b01960202cc0588aec96032c040578b289ddf084c11f4421880e1082776c1e303ca08fa224c44909953bae0f482fe9dd3019405047d3841a0d1a370c6e10fa53b9e0ee85bd013e06b2772c7af1dc71f8c3ce47b58dca1ed42fb4ee18bf6132a76fc7ef0fd93b76238859a9db71c74387c7dd0e1d1c7e3e7871e9db30b941d781f505193b5e3ea87609dab0ebc17284048297077c0a541c783b6071a61fcc43187e1012611cc2118461012769c3c707290c760f1831d045207f2768c57302a13b3e2358e9504a13b360f4831905f905460ef81509d97076c1e581c688f7102c23d4ec98a5a143a763c6bf0d253b160f4838f04c510c620484308d7b1b2c35e4ec38da2199c760c3e70f8e1f243b84ebf80ce09d40504ebd81f2004a75dc7c10f2b1fbc3ca4eb983d20c0275bce9508d92e9619481fe8ea70a6414f8ba48dbb1b743a947898046004a3a7c7cf0f111b663a781ef0db21cda39ec6dd0e793ad630c81e907293ace2058eb183ce1862757c1f30fb71ccc3a547038fb61c0a756c2770c753aae14c824e9d53086c0f84ea7804604a2752c18d021d3a8e019803b17651cce3ed87329d43045400946eb8fb61baa74fc6d50a5a19ea3afc7bd0ebd3a7606e8e9b80c6033274cc1e91d2f103430c4e958ea21e363d5878c9d2711b420b8e918f0e1dde3ed87769d1f018c0094e8d8daa19f2745c7cf0e9d3a262a8868c8e831f743a04e878532094a742cc5705323272741c3430d1d3a060f281e7058139fe27282d90c42199a73ec42f08b5) (ReplayFast.packedGroup 6 0x1b5c36a862d0c5e2ca45dc86111fb617fc61b84c91d3a2da45a3840307fe0fe41f88c23173e0a743bd4bb98dae1844306840307fe117411f849f05121902594c6d70db62ca46234b69986e1b6c63e803b18663ccc0178b6897670a3431d4b2f8f8e1fd236dc6db080e2d1c51fc6d708060fe431c863b093e30123f7c22b041d06060c080128fbb18447ed85ff186e13244918f688fab079430c477b8dae18e431d847d04ca2cbc12746db8c223f6c2ff8c370992183422d86db147e1dec6498c7d087631ba3bdc6d70ef611f431c477b8c1a184422d8fdb0bfe30dc26486db147e1f543bd86d30fde3a743ee8b2f1723094c1b886ac965f1b4c3a8878d17211f76306861108b63f6c2ff8c3709921b6c51f87d50c0e0a743ee8bad08762ee23f7c611186e1b5c30384a30c711f76306861108b63f6c2ff8c3709921b6c64387dd147e1f543bd8b47053a1fbc5d9822b1d3a2caa36dcc371fb631dc64b8c8b193a10ec36d8c1d165e104c36987790e9e2e46236857b0d552cbe36b847d08fe19041448b908db73f6c63b8c8b08761b5458886da96571b5c308860708060fe47b04b11843608541078c3a93bf1b5c20183f9182e18ea3eecb1113be1f7251fc6d70da628fc4ef8b2b0c8a2cba61bc40b07f22d1c36b863b0806305e31c8495180b3bf41464bff97fe305c60e8c0505322c425b8cc3716e2086c5ac4c378432087c61b4fdb8dae1b4c32c40ef800203c407782eb00bd3f660d481ad0762049a7ebc5bb075a06b27eac0f9062e3baa5d6cbab175a18527e9c59701fe143a7e8c02d006e33127e7c4a708d53f362f184c89f9715ec0c581868f070f2c1ca476786ee16043c187669f93165c07f85109f8f0ea41ca4f2f881a3cba788c40d1e213f161d782dd08093aee2588ebb0ccd3f0e0168cf29f8315cc0a74cd1887a33427dfc22d041d3ef617780cc863f0c7c0fe4fbb8316021a7d4cfa90f1d02ae1478252814f02ac00080a69f73143c28685451f5d3ede25a8fa49f6b04047754f838af63e0a398c5c70e61149e07d85270a1d3e1621c8f849f6713e42b7845a9f63086c6524faf8b0a162c30a40df81be02827d6c2e501493eae0c281dd033a185237ac413010a1bd43be4fa98dba093a7d3c01b089a10827d2c44708653e8e22584329f4308640f74f9f83d218623b6c44b08691d963b2876c9f3b1f6c1274f9b9d2211aa7ccc297049d3e5e1948f3e999f11046674f95845607da7c9cf3f04560c941078211079e10127c8c37d1dd53e361c18f8c9f1f0c7c11481fc9f1b0e2c2024323864607fa7c5c37104a13e26113820e9f0f0c6c7a34f859e9e10ca7bfc25103e631b61b88c6c9efb0af41074f7b8426084414782151ee53dde25284329ee71b641274f71845e083a7b5c1ef049e0854147820e9ed3101c30c4f5b88123bf278cc3c31e313d5e18c8f469e9f12942354f4787223c9607e8eea9dfb078c30c4ed580ca03dc0ca81869d0b113402d4c6d86063baa614c665162b1f1c3d841438ac6050a398c1d30e610c361d7830c9513139c7bf47ef968e30a217fc35f05fd1b960ea86e48fc73bf454447d5968e2c5234cc6cf0d311f4e00d8f5a8f9f075c7b544898b4e12223e4c6cd1ead1ef63678f248f732d1c7a347b78da23a123d9c1d518d91eae0328f4e8f4f0d9476a477586be1f4a34bc6cf0d2d06460ea8190831f07540c7419383aa064a35dc6cb0d7503560ec80d48d2b1b3c34a40db83b2036a06bc1d901ad198e36886628cd31b44334413f83ae04fa0a0c1d702811ad636686b48d6f1b3435b46658da219923b4c7750ed11d763ba875c8eb31dd43ac47838f6e1e9a3b5c7b70f051cbe3db872e8e1b1dac38646f58ed61bd2385c7ab0e151bce3d586f28f2f1f243cb47938f921e4a3adc7c90eb51d5e3e487568f431f543d0479f8faa1e7a3b1c7d50ec51e963f187a48ecb1f8c3b247a38fde1e8a390c7bd0e411c263de87088ddf1f3c37745f78f7217da3d8c7b30bed1ebe3d885f68f5b1ebc2fb47718f5a17da1f3c77107cd06de0e981b68373074c0dc41bb83a606ea06cc1d901b106f60e981bc85b3139416c411f83ba3dea04cc099023d3bc62eb8ef09ecf07847be449183c23dda010c02109213d8e2068f729ea7077c7b34ba588163da235cc3a10d7116960118ba4873716941cd4f278da23c9a79fc0191e7d2d862068b609de7101c7794efb8ade3bea786c1dd1e193bd62798ef49d7f007c75f431d80460c7207ac1e101e903be0f080ee81e7078407941ab83ba06aa20fc407083d03c60f080f0835307740d441a783ba069a0d6c1dd035911de2058476839f076c0e741cb83b6072a12ec1e704b919d636b8674883b101c20e4423880e108a286c40d0a19142e206850a8a1310342844e7f8da239fa20dc407083510d6204843488671024219450f881a143a288c40d0a2111ce205847282a7077c0a9414d83be05320a7c1df029d083e0f2820e88eb102c23a4479881611e2108c1e50421084e0f2821283f7078c0fd41f783c607da0fcc1e303f107fe0f181fe85fb07a417e42fb83d20bea0e4c1db039107360ed81cc84c3079c130426383ce098a12fc1e704bd2d060338b4088c307842304f3d83be3dc2782c5b71e093b9e1d98ee68edf088c1f3876f0e8f1f543a3477387ce1dd43b94c57898a10da269c06301ba)) (q (ReplayFast.packedGroup 6 0x86c5ab4c358432087c61a50478b6e06b2822c5e10395410e2ab85c90bed14d617380f48a5f14bc29a8614a083123c23c503f856e098a81ec43509da10da757ceaf04a140ee1d7832aa07311e4275847aa06f006c20e503589de19d2819c513025140c600c8c4ca05f0ad41538404a05b19ec1b48682a05703f4775835d1d713c7e1e381ff1e3e07f2814c0151d1d409e63e85d708f13c4e07e8f12a04b079416180c8a0470d0c10950218cee317a80fc6bf0cad407618c81fc960f076c0ef8a7102662c1a80dc1e103b6032a80cc1e103b612f4065501784323cb280ac69b0cf9404e18c86829897312c21e8b5a9e9b07840ed80c88e47063c0dc87290e452eb630786010c2618245d6851517691c5638a8f4ca0232d440158b94a01f00ac5eb500d894a032a805c69b0c65402600380050c31401e17b832aa00b110421d8b62a0070df435640c189e20302800c36506ba08427ffc01f051207fa594c5b30baa2ca27fec45308653fee02c805f09f63d9a37ac47f0de93fe61ae81fc9fef017c02c856909f618527fac00d05d60b7c0664ff385b613a43334ff18812102c32784ef09913fbe20384090c06181422d4fed8812102c27684ca9fd7101c20485fd0bf6116a34ac35b0d293fa62f381ce9d9704047f48ecb1d713fa608083d11e0207342ed85109fcf084c10882fd1d720f2416f8365062a10127f2c56f0ace10d2142c2870502101213fc27f050a10127f1c06f097a11da7f0c4370d1619723a2c7e10e893f7e7c6867509fa01727eec70d0ef93f6e10883cf06ba05fa7e2c361042139b673684ab095a3992736ce6d095239a2623c3d90bce07325accf2906ba2d62306c27504be0984623860c81830b8406080f08c230f3c1e386109f7310cc21b8f358baa3cd27d5c47f08253e4e13b863e8c1b007c13a860d1f263eac0ff4faf84c2097c0fd81ff1f2a0ea47d74fab87523eaa7cdcf9b082d3ebe1e48fab85be10127d4c5bd1ee93e560ff836503f53e4e13a801f0c1a0d940ff4f8d89f219d27bcc2bd04253dbe2dc86149ec308b41084f5180ea11da794c0191f292d0e7948b429e97164c2884f4584c60eac12f4f37846a083a79ac56917fd3cce13d838187020982798c5b509453ca6107825f078e3c7e1af8eb69e0f098c75b825e9e030f442f081ce9df70f2c0e74ef98bca179c32f4eb785ca0eac2024eb597962d4c115c1e103be006411580589d4707840ed8e9f85620322746c5a50a753a2631f863b1d0713d433a4c9d8d7e1a3264bc59308f1324e1e585db02fa072a647c06301ba005426980a319170ecc0d54c878b6201fc3a9435586aa1a5216bc2d70cc91b5606780cd0bc20f4436a478983c61e2263ec48f08ed054e2bc836f02a531de2bc814e98df005c00a8f7498c7068462dc01d024531562c984790012143a623c06704be0f241304c438b6a16e42874233846630ee19f821082ff05fc7e24c3782fe3e4a619c17f1f5530be0bf8fb8983b05fc7d74c1782fe3e325ffc17f1ef12ee60bf8f6e861b05fc186444982fe11225d9c17f1df11e9e0bf87a6973f05fc780461582fe1852202c17f08092dc633a82e316d309cc12f4b6588163e7a20acf3708292d661158210878b174c1e28f0685f30be47694b47953a04b452b4a4b952604bc5254b2b81fe165c0c24b298a0e166a51bcadf146e2c7e05880af08052c46355817d0d59277e06e805a8db70e4c1304193874e16c436d81928fbb0e9c2d8875383221b6e39387e90d6d1b5e00a8f2e89a7005426946d388fa02a2308c07504c5183613a801f03f5181e1e286ba87f3006411581fa87e309f4251417f82fe0ffc5a3417f87f205fc14786d70c0e18e423e83f10c221b4c2bd8b1f06e2183433b8eb718c518361fc860d191d1b4e36986aa8c23315433b8c4287e33a0c1f88e888c1b05fc14786d70da63d1431c86ad0d56099412a847d0af631547d4846c8c0f103474f8e8d0c31100e7d4846a87e305fc36b86d308060fc41618f4b058117fe78f841288ab09940f743f98dae18e424a8f450816100c1fc8efd0c32079c146417f8bfe05fc22a840913bd17fe22a83ff88123ac20bfc45508123ac422a84091fb61844306840307fe1f7436d8b11165205fc11f8f3508ca2ffc5b886190dae1b4c47888fb0c8e234a0bfc6d30d5a1aac30385ff16b2166c0be87dd16222cac0328b290db611542048fdb0dae184400a817f0c7218ec04b80c9099e1d4c4918939927219144984b598da61aac356845508120fe41f885971d692ca622a8b1d88121f520bfc17f1ea12c467ad84548db711542048fdb0da6316c35683710db63bf460e46db8db63d1413286d98db2094236dcfdb042a2c4436d4a3f8fc21eb23eec455081228fa3dcc0710726098a3a9c40307fe0fe41f88753173e308a3bdc38d04c51b6e79a8c9c8dab01ac0e5445588aa3f6c6458b1d168e1b5c36d840307f23cc45948bb288ab1b6c36b86d50c5a30dc5a3840307f21dec5dc84550f723cc414686411df63ca23dcc6db0dae1b543168c370ef62ee422a87b9007600bc5ac47b99fb61b6c36b86d50c5a2da43bd8c37177211545b287b90fb92d962538c2f005a2d925cfc29d05322e7a5dcc6d50dae18bc3168b470c22183422e823b16551dee36a86d70db618bc3168c370c223f6c2ff84c916522ee474e8ea30db6) (q (ReplayFast.packedGroup 6 0x61a8a9c1e503d219dc70e4e5b9cb60a7c70f5151852e0a74725514f83ca004a78cc297053e395a08ec32903f9026e04d811d1f5117462e88f188cc7007c3314b1583b22c52614c6d118513b063688ec0878b1b2c1e2427580ce09d285bc015216d45362068eb0a04f136c8134e8580363a1223cc07308f1419603890649d47005406e805c9d1f10247474b339d4601b4599514b87560e528a4c2770b4911ee25d86bf08f6197c1f7840105813d562048f54a28f054430181ac989b005c626514583ca31d62058c74897b01bc25e4f0580060024782514384fa18fa8a0c6c30d59042e0ea81d7021544fe2b386908cc707f40ff822904fd0ae61a282b90425139627284430f02198a89ec69b0cf51a863508632a277181433a506584f60dfc1304f05a0ca12541448f051ffd442e17580f29fc3131462b8f79057a442c21985691fc2119289cc3191ffd44ae341867d212a44aa89bc2eb0481446e289911aa26b166c358422d845a07ea899c747044544c623f826916893ebe001800904ee3eba897c5bb0a7544b61048252a25715c429d510f9baa0804887420583de081412751298a263ce2150c7f50eb60a82893c6771b690fe611583f89c5b19dc71651258d7a06f437387f899ef00b467b51238d361a32890c4c51ff93f6e7df822d03fa3f6c0fd511fa00205fa306c3d3068d09d630682752175447619281fea2370c0c3414c37806e372a3f7c011001e18621fccf8f07f21fbc16e8c36a233004475851179bca03ec6c04df98cee37e288ac6771ced42fe2be8e929ee70a647b94fdd9baa04046f44c1d893642fa2a7c47f1fb9130e2a784c3086d1426228903d086e307426185090a4a1852889c73b1f0b3c6c3c68f850825421e843805ca223062c08744798b3211e2157c2a5055d429e33b8e64855f0abc853510f806e38b2886c0dd0145442e62b84c5057a3de47be86d500aa10ca228c54708a210d283ac3cf058112f680c84bc9fc7179c0e544bd9fc612f42199075086d44261e581ca9d233a447c0410983aa075c0845107a0a21f5c0a051058f3e14627eecea51fba105a881c0391bd1440601c8d18a1ff17940e546e98dd21ada87ec0590922017a87dc22321f31d243e646e98dd21f7a87bc56f0ae61b9287ac0391b4943ce01c8db4a1e30c1c0f850ef807600bc67250ed8072370a875c0391ba143a61ae8690a1cf037405050e5867e084a871c13902192d0e2ed81ca96670ac45a18b32a1c310ec66d50df807219dc6d450dd807236f286dc02f0072330286cc05b00b210e410a8f2c9a8f00e46a350d78cee384a869d0d31bc94216842805ca1ab17e430284c8a1a700ac67f50d1829601626f8c0391be1433e01c8ddca19b0b8420250cb871e0982864c0391b59353601c8d4ca18f00dc6a4414b8296053c2bb805ca18b159c29d50c38bf2180c2a850c1814202942de81aa9def101477b860f0aa142fe2508614a17b0ba417780a4a17707740f080a0a1630ec41d790b107ea0ec41d780f3014142e61e7817e9e0b3c1405450b7893603ac05242bb868a0aec10950b588ae0172859c3d70d1d42c605484f7014142be1e38404a15b08d410850ab878e42a27f2c3ad035515162a28fe50a1942a61e48212a14f101419f90a2a14b1afc35550a384620842850c3d5039d3f8625a866d1fc1427e0ef81dd024542763be84168703019c1c0509b85160a0c2024f459e8a10127dcc56d00bd11ee25d847b1f7211da84cc44f0865425e08082fca12b16cc2dc8478a12716cc30a509188a610d2792c38d1e49423e1968690870309e41c050759e6a11ea768c1231da204a258ac6d116293b060ec8ec0985307646144f0b83ae3c2a1e2c1d3078930ce0328c328287075c0a14f4183ae3d02821c4d920853a360f18e8c9513158c544506985b641a2813c2d120e93fe61af8ff8990f123c81349df874a321a372c01513bd091636686e4822715cc0894243848a0fec121508d86c2053a751c06d1d453a7e0368e9e8ef701c43bd47c98b621f223d9c5b10f651dd61e78774a1170f44822503f80da40fa80cc06f20313fc62f18ff09fd30f647f446db80e21b6a844c1010a1931de1b78c76813316ec04c45a583c61692843c01300b603dc842c36b029d420e27880f0a10301d423c507f8cd618ba83ec3ed07f60d1a1bcc379205d41a627480d71ebe41a283dc5610c3a1a5a83cc2dd058141de00f828903f541d63248666a0e70b7c1e7820d0581401e1fd83f5200d41c63f0906e8e0317dc38080d89d830b6c2748ec0a0df168c35a4b1589d22c5479347698ed21faa5fac03917e941b63358658a0d71534288506783c2076c833506985b619927aecf5d0321419e00680ca98530b6c2748c28a0cb01a424a8478a0c7102c77e50618d7e1aca82fc5a30b05417611d81faa0b71a6c31650598d3618ba82bc29708054156255829d08053c2e1ad85651e15414e14780c8a0a30d6c2b28696a09f1dcc3ec86958aca1a52826c1011d721a2c7b14f418d9e0d6c2b28f4087cf1b8c1f341138226053a155c34303ca0aac17e900380221862155c3430d7e400c34783011d8e07941b486ad0d560e1c2ea8619081610342cd82130c120aac202504b8b6a1ac2645c5b71915412613481ee952b07540ec81d31406014c54a4c358baa15425b6c1d503b202025abcc3516da) (ReplayFast.packedGroup 6 0x74c0ec86ef143d096e0ec81d314422894036800903ce096c17f871b943e1c460fb86ef83da1b5a152c06d00ce0d8402885870dde0d1c2c582a504ae1c1e078870589ee1902381cb7500622de2377c6ef03a204a41b087030626101417382e104b91c0e0048eea8ddf01441b0825b071e162a36bcbc90b1b00c45cc458b841e0d1a157c1d1010204a4158836103aa07640e982af10de20141bc8b9f06ff0b9c170825e86f3098c13082e107661012157c08103a204a4158801703aa07640e98379229e04445018051041e3ccc1574379810204a400b836103ce3af41a342b186c20f4415881c7039e01c407b85db06f2162c1528405032e0dfc0c3458b9e0e083a1bcc0f700e20d841a3838d1dd6045c0c342b187a20d84036858b056203342f281cb01ee1632158d02f05620d1c1bc80f906263baa2c6c06d16660d1c1c6877b1dd605fc130458b80da02f40718f4482530d847e081288b0f13f42c5454b884e320a287c4110a0231c2284c0ff0a190c3e1b081a90303180c0a7415f99062f8c29f8c98825331dc33d411b8632152a041c3b3080a0b94041408181022f3a085cb9f1dd504260b483ad1da5020e1738058810302046298037183e19dc1a18c3c8103075c0e9832d081a020461e808302122f3c08d8bc101f6005c2968ec902522d8429e81370e221c7c0af914f0215057e2bd81d503a605cc0b08bea82370c1c6008f3f021700dc60f4109865a04245e080fb03aa074c2968ec91fa615ec5f5810b179d04260eb81d103a60422041c1d703a2074c196830301062f04084cbcf02121c1438781370a7a00c401c8ba10a123122041c52d1fa603ec0ea81d3065a2fac041811b179e143c2bd810b82c2075c0e9871d0e1e04dc29e850c8107005c07d80830a5a0492041c0fb081a04841d8850f208e020c845850c8107075c0e9883f02bd0206196808101062fac085830f062606042c3858d0242411c6f9458d83ae07540e881d903a629044f383d11d96038c20245878202075c0ea81d3023614346f98bcf0a7a15ec09b8edb02c106060f4840d0202057a085c0830102005c08081e9081a3ed40858df302520eb4823815fa0522f3c0188ba0821714b40404083810204040f4840d01063ed40c08ec881070c6c040c10b06062f0408081d703a60cb408487050e1e0204381850c81032f040f4810b060604240af86d717021c1c37781d503a2076438d85950b1a161c62780810106099423e847f188a006c28f8641083e13e430a471b9782042c18181090e0a1c3c0eb81d3065a3d8c381c53d026e2f3a0afcbc102160c0c08487070e3e075c0ea81d317d605842bd8f631be6422c79e8a4107622502085c1d503a63ed41b88f4717d6057c38d870302163f942db90ca82172f047a3810122b6422c085515b978204040eb81d503a6290479e810b8a1a144c08550cb8b7637ca292c5250a1d060600b8180a15f0d748574fe780223f9a7c4c2a91f1142e61ae90cb21723b128abc6b10d5a17642d9859aa1ff0cf418782fca0b7048c09385bb03593fde1a18fe69c4f046c0a74e23804e07f26f9c1010a1d363607e81ca9a47032487f80cc929713f433a49418b7606aa386c5bd03591b4e08b81aa8b170bbc078454b9e3e3baa290c3cf05c61012086c521021a04c627584ef0c71043608685210016122c23b410d83d2078c4a0870d0cf23fdc348835d0a9614b481d81e51b1a4594711858b1c3e144c098810d0af6001400585971be6153c69186d31d2525060f2810d0e1a04c40f48e1d1c4e416c710894122ae141c8b0494183ca389c82d8e21026225042c58e1f0a42182c2fe810d1842002c5ff84f909f611dc49f894b1026388c23f84a9094e41a282dc1e50a4207a48ad8e1c9c4f07942c58e1f0a4204c40f48e1d09da13bc49e905b1c4e10ec710915ba07a15348b0458b83ca07a470e870d0a524582290c54b021a162c086870d0b66079461081e91c3a18542909160a2a716cc2b385d50c291c363868ff783ca07a470e86771c4a15346d980391c41337e8ae84208e1b07940f48e1d001e14348b0454b83ca152a384c47f08d9152e8a98e248263079418181e31bfe07a470e83071b1a459c341410d83ca07a470e9163021a45a2087c3710d61043608687090e72152a086c1e503c637fc0f48e1d060e458c289810d021e1c342a587390ebe0bd40988db28a9707940f18dff03d23874183854b03e6099431f470d8316337c00781e500160dc40ad870c99bf458c0f281e31bfe07a470e916b1b1a0c1c4a4854b1842001435886ab075219dc1958e2506ce456c1b285250a4221842ef8ff711da185466f804512fe45b627c8638a2d7458c8b3c1e503d2459c70e45bf834616fa8b4cd8d22cf14b48b0454b83ca07a470e800f0a9614448b051658cfa19ec34883b106ba04841954f3986ba0d8c33e470d830e37ca2a5c1e503d23874007854b188645822a5c47d03ca07a470e854b22c207940f48e1d03c637fc00780050a1e3b2428985291b1a387c18384171e721df410a870d021a04e402f8cdf043e0114713893d0cf218ca2a5c1e5184207a470e84f30ad2185433b854b1c49458e0f281e91c3a003c28791618cee38928afc195030945762118f350a1d456e1ae83690d2145662eb8614a2af24f44a08427128d3dbe210841f0ace3dba8aac1830bb6)))) (q (q (ReplayFast.packedGroup 6 0x10c463c40918102074c04882a505ae011c0288053071a045c08c81f70dde022436b8add15c61bd420e8adf08222ea40188bd48deb13dc08583f501e11b5e36b82690e051bbe152809105ae0144023838d022e07dc08881d30c6a1bd445086ef11591bd60e982a501220b5c023838d022218d4028811703ee0d840408013229e07a4455889f20fa07b45cf8be7180e0dcc2a5463591462294009454b916222cc009438d812213941d8838c89cb0d840c081aa871b02441bfc3611f820de663b867e85af024416b830f05ae07640e982a5144202441b080810496005c08b811909ca41cc511824d144e0eb45cf81ad0a9616f451542d783b2074c4028803012200541bc8a2b011a0b5c0ec81d306f228ac2de8015054a288404883610102092c7f28a27049a288c839814a86f300540ec81d3054a288404883610102092c23e80a500120dfc51383c7075a0e545cf82f7144a0e3479e8fe5145e0de42dd85b7144628b42858a310a96140450f81f70c2307b4609438d83a607641bf8a27078e020412583ad072a0bdc0488361173e0a9400a8119071a288c272854b83b2074c516847d00ae08bc514841d08222ea414b8c2489cb074c0ec8a250e3628821c6c1d303b2289451090730e350dfe152801503b2074c51080910102092c1268a2320e6287c02e8577211a045c3888a2486f311f40e885210c810a960488361010207640e9826507663b9c1528a2b0562005404583790c06068c0a7437983b2074c402880303560b5e08880128563092c2f783e307be07640e981a7208e040c08b8119146228945168a33054e289c1e3839505e21d8435b42a78be617bc1f183df0bd6076435b87df0fca1e8c76b879f061214741b9841116fa1bd482f409183ae07640e989e901220a961d9809304de18140d6409183b2074c0eb89e90102092c2fa83e507c60f6c2f581d1007a29940488a6b049a299c83983cf05c20b1c1608a630c8608041528405076229a40f682210e8e1fcc3e286bd05ae29fc3288a78854b074c0eb8a6501020d7419d8b5914d209ee0f68be706e6301a048c1d303ae07644f48841107e020412583c7075a0be41ca82f702520244044801284df024c7b340ef8102075c0e980ef04db09345334129834e3f5c00b81268217025438640ef8102042c0ec81d303ae27a417080c100ee03ba085c1d903a6075c4f484f104960fa41fa83b3075a03c45328a6b012a093453382c70ca61902077c081049617d41f283df03ae07440e99073079e0b1c160865314c61014321900114f229a416b81ed0f9a1d6413740818102042c094807100ce01b4136827b03a6075c0ec89e90b0e000415280ef0c0a13dc0d683b30c810a960e981d703b227a42c3805509223fec1fa871f035909ee1368081025201b403380710012000408583d1188e07342fc85db1fb23f5c357426d810204a4036806700e201d408581d703aa07640e98a4113ce0f4462381cd0b0e29842fc85fd0bb6179452d80f101de2964529864505c219745dd8c95095211a46448a51089a128a135c3d102d62d0a12ac05906be020a094c12907a2042c04081d104aa2d04131826105ba09ec202836306ba0d7c135826d054a005c02c42a59eea0a862dd867e84db02f47b385fd039d09ae16e81d703aa07644f380bd092209b212ac0810252042c0eb81d503b209ac13d827d054209544f342a187a205a40d685f90395095609483d1010209ac12a810b07ca0f6c2f581d703aa291c15282af015a02fc52981cb0bce298432582a10d790a960ea81d702520f44040826b04e6074413d840506be042c521836314ba42bc524883d04ee05dc1c68f21002e012c52786230c6630545e2830718c909b60ea81d714ba290c52786231e02161c8418a570c6a294c218854a84d7020409483d10216079c1f283e307be075c0ea81d1007a097c13682a5017a0a9c41e8a45055e05dc83290af080a29241b1835f14ba290c0f6826b0eaa1d1c1128623149e012c00942af87a2071a153c0bd04bb0f4412e42a5821617bc1f283df03ae07540e881d913ce27b41d68b9f215e0d8c1af89f113fe27ac0f6826b0eae1f9c3de8a0084db075c0ea81d905c20a9c4f3825d82d2071a094c10b0102075c0ec81d313d204a41bf825d03ae042c0ea81d314820eb40ec89e9108202040f381d1173e42bc1b1835f14f6298c13681d703a629ec53485f30bde0f8c53e87bd0fa21a5a136c62314da012c0b68fd70cfd09760eb810b03aa074c52083ad03b227a41f283e307be074401e807701ba03a40498b9f215e29941af8a691ffe09b4531875503da1d1c5cc8033044104a60ec810b03a6075c4f481d10102075452081291e720de212cc35d0cf904a61e783c704c5042e04081d102520ac408583e907da18441e783c707a6098c2f981d503a600f4038806700da09640288587210603c432e8605035a2a545468a9f15322a4455186210c8e32545dd84a909c909660ea81d903a6280c12bcf0d0d5d042e0e8808102520ac41b081d503b2074c1578009054a280c08b810b04ae09641d9840505ca096e775858a821704a40ec81d10562074c0ea82a51406045c036806700e2002400b836104b609740fb8f29046e042c1a3425d83b2074c0e88129056228840ea8a03022e28941b0871d04ba0eb45cf81ad05da1c7e2de86408e3b) (q (ReplayFast.packedGroup 6 0x3f43ba419f8102024405c81d303ae092c08f817114ca04dc420883f02da020404880b903a6075c125811f02e2299409b81d913d2210441f81d114d6093453381af06be067c536849102be1fbc78a419f8872017a0b8c3b3051904de0e981d703b227a40248a63009629b400b801b000600040e8803d0dae04dc0cf83ad076229ac0c48a69049a07b45338bbf0442030453c8a7109fa05c4539915314ea10c42138c0a82e307640e981d713d2104428a8a6f182616540d4413783ae074c0ec89e9009629b400b8c6f1f5204da08fc1d903a6075c05c89e901020fd417382e114ca299c1268a6b023e006c00b804b18de1b5c7d48a6d026f16ec537841114e5047e04881d303ae02e4420883f02d902e60488081049607441b080b9002e04440ca8199032e045c08c82a500a206bc09b8173023e06941f6825b0b1605c40f481fd04f50696040809101720a941258195032e04dc0b9811f03a20d840d780530232045c0a381990222005c0e98b9f0dda069413d818909ee2ecc06880f0826f005c09b42a587be17bc05c811703a607645128a3307c6040c15281eb05610a9605c811703a607645128a33100a200c0488197032a005c081808104960a9c0b682a514420b9414642a78bde0f8c1ef81d903a6287c1538a2103da0ac615886b6854f0d84040824b0bde0f8c1ef828d07da0b7435b87e51dae0c24178858a854b09940ec80b903a6045c51288030122044400b8081144e093451182ff143e07dc0f68bc9054a01ac2c6422187ca0f8c31082d921f208920fec0130816101c0d441a583a605c403984210dae06a40d241af879e433208fc05300a204640cc81950206092c2fa85f30bde074c01e811f00e601ac2c38ad515ba2b8c5748621035e111436f877e835f103c2088adf035313dc251417385ce0a3208ac36102e502e605c8361022a05ce0d7814e822b05cc05c8361022906961858411071906060af86b082e70eb433e816f8d0e1ab20b0c2210e8a1ada0afc17302de004a08ac1811ee902ee319815e817302441b08f3d017202ec0328015010207640e9811510062014152816d01fa052c5138775049a288a08ac09106c23cf405c80bb033602040e881d301ba014402980e9012a2e7c20283cf022a22cc12688a8822b074c04086ed061600541b081151f820e3208ac06503a6144c208841d175205844538f2f002603f408a4161852e083c612411598e219dc62e40bb80ca00540ec81d31442228c4528ae500a60254797801315ba2b7c0b7811315ce2b8c20e850e8173024400a8f3d06c207640e9809f012628ac517814f0aee15cc514841d0a1228b42088bd518e214fc21a8c688123020412581d903a6024405c80bb022a047c0b080dd14420ecc27241618102092c05c80bb022a0c3c08fc1d3002e044408b8635054a0ecc173809300a207f41464115817602e404880810496075c0ec81d3108227a4532809301c60ecc77381a7208e06b41468a6f0206005c53b85bb1ff21e245398a7d173e045453582a714d102ee05c809103ae07640e9826501760ec408f883f108227a406e81a7002e3a8208fc3b1022e1b4c0d385bd09a502ee05c809103ae07640e980bb002a03744f482a506c204440898378817702e4048808101760d840d2811f035206b40888119054a0394029827b02c2102c8a2801303d20fa41a342a583b2074c40188050025069605d80b9010216ec2de82d70222069413d82a485af180c84680ba84f709940e9804700a2014c0fb841d0dae095c13d8411117222ec009427b918222fc0094257916a22dc00940bb81720244040824b03ae07640e989e914d2038c05d8a6b049a299c1e780c104ae09ec2dd85bd14e60b5c537427b817202440ec81d303ae27a40718081049602ec535824d14ce0f3c12b83f314d2210441f8265023e06a400980f9068e1dd4794827b14c50b5e0e981d714fa210441f86b90fbe1f9c3d1879305ae047c3f7801285af11f40e981d714e217d42f785eb034a16dc23a8a7708d22f0c2bf85150909095e0e881ad080a16ec1b1867e81770eb417c81288173024404081d703a207640e9800900c602ec12b89e901c602e4533824d14d60eb4857812884af02ec132809100de018c000808103a60d8416b80e301ca02e40288053173e05841858257034e06a41d885bb03ee10741c686d708221bb657d824d15d9095e04882d701720d840718b9f00c60144004811704b60fa41e982568daf2e0c1348c08871b2bfc1268af086172bbc1268afc85af074c0ec80910176018c15283ad14660ec40058009061e074c0ec8081144e09345118a2507c60f7c081811905fe28b450f86b903da0ac63f28ed706150a962f985ef07c60f7c0ec81d3034e06b40818117023216f45128a2d145628cc35c87e51dae1e7c185851d03da104450f8057145102ee04880630102075c0ec81d3017627a451083b31dce0ac451540bb8122018c00080810496074407180bb07660a347868ff9173e10141e986ae826f014408b81fc8177024405d80e500de018c00081d703a62994029813702c316f40d484a30232108209bc1d3012201bc0318001065a2b7c152816103a604dc57042a596fa2fdc23f841f17e105865bc8bdd08fe107c5ea4137807204dc5b68433170d04de0eb81d503a61bb4378870f0e4204dc0b0853d08d2) (ReplayFast.packedGroup 6 0x3c040e781c702be22342fd87ab211902a65018f011429012e29e84370092020c0ea81d300962a5454c842701132ebc0188bd880cb0a3c14b820f1855012e0248361010607540e881d907a2057c0e781c70bf6176c8468ed50f5620040748c168093020c04081d703aa07640e98a4113ce0f440448f0114ae01240e78fe9038e17f42ed85e514b2294c0258065148a025c5288ba508d22f74054843718f102a60eb81d5107614fc7978c8c80cb075c04181d503a6290404483d1038e02047808a5700923fa40e785fd0bca012c03281d913ce03a42ed8a5902aa29842fd824b0bde0f941f183db0bd609940548109148e0b041638201086e190c35e87f10fe61e943a385810a022954839803d1486017c111861b0831042602481d703aa20ec0e98a41107a09345268177002503be14b8c2a809707540eb8a5314c207644f3858701e23d9c52d82eb05c22914322865d171e09a40fd8c18809307540eb81d913ce17d42f9803d002a012402585871486293c52d862101de291411082690c622e32077c58714b61884173908314a60b6421387cb0ed6110a044c08303aa075c0e98a4103b2279c05e8a4701c60f4404081d1011229141268a4d1e7210141be81d503ae020c0ec89e703a6290405e8a4701020224522824d149a0f4479c8c93016e20ec41e858b0092004c0bb81cb0bce1aaa044c1d503ae076404189e701ba0204125808907e60452048c5db0bce1aba044c1d503ae020c0e98a4107a207644f380e303a210141d78a4914be17cc2f783df07b617ac35b87df0fca3b7c37086bb06aa29843438a5c810702441e880890106059413581cb0bf204da046c20d0199020e046808901220f44040824b03ae0744088835d07621014084808305ce038c08f816701de02441e88111076207441ae84050106038c136411f839a17e40d64083823e023404883b103ae0764040824b02120f440e8835d080a07f404181a482130bdc084411f811a024404483b103ae07641e881d106ba10142f783df07b6006400b90070656069c4f982f102aa280435b876906ed044604685ef07ca0f8c1ef81d703b200f40b681110402047c0b0811f035e04a41d683f301220f4405e825a823f06bc09483ad022205b404680910102075c0ec820d034a02dc024811e835f04a41d683f502da0444100808d011202441e880810496075c0ec81af20e6069407880490bfa047c0b381cc835f023404485ef07ca0f8c1ef81d703b200f412e816193e227b44f58a0103da0582094c16d011a022404883d10102075c0e8812904aa059c0fb81af080a03bc136cc6f0bf2073a0d7c3d107f60d7c0d741f781120234048812902220f440e8833f080a08bc154825a82230234044809107a207dc1368129022109b60fb809107a20eb4088425d8b0e1c1a077c0b901de0b840fec2df00b107de0b6808d0112024404083fb07e60d8c1af81f703fa43f20fbc12903ed09560d3801720b504a60b4812883ef07dc05e80b703ae07f408fc0b901df03bc08f801283fb0a8463741f783ae07644f889eb13da01640f6801917f600dc5e441af839e17e42fe8c6f01e201620d2c9ef13da09344f9416d811a022404883d10102092c0e883b3022a020c0e88081049602441e88089076604540b68017034e05a4088416d8766101416e8f70822b0fec14680191ff10236044809107a207441b0808d02da05a408a8111034a0ecc202822f05ba096a0d4c6230d2e088c3a487d8834b02240488115011a05b40b3819f0349045608b8114834b0f441b0815f0026005c1bf419f8816101c31d863f0b7a060627a84a282db024404483d1039617e42ed81378bce06b41d686ae82233bac1a3408981220f440e8808906c2057c08880dd01d204da0afc1e903ca0d1a088c091011202341b0801507a202040e881d90222072c0e78169033606548148819080a052c17282df101a09344084111812202240468361002a0f440e881d90bf6176c2f285e1211a065408b81190342071c285840520523a744138ff5105620b440a82dd03fe14044048611101902361e8811102ca42342fd81ca8113005404883d10102092c0eb81d90112037403187fd00b21fec135801302ca072c2f28e9d05be083485282c2811302441e881d1011a03a40448137880a066c0e340898102092c048808d01d209740448093002a0f440eb82af02ca02e409b801301de0cfc16041379d02047e422824d109103be423824d109502e642888530025023600a809107a2020412581d703a207643fe825500b21fec4f6835f20e627bc12689f302d20eb417c8b9f188e073400982ed0bb61794046806913fa19744fd89f713ea19242348c948123075c05c81d303b227a408f809514de024c53280e901ba02440ca819b00ca0054420883f0102092c0e8815f02da004c53b8a6b01fa09340778a6714e22e941e781af058211a41ae8b59178631845348307181d047e0eb81d30172047c00c8ff903b227a409b8a6505ce07441d9840507a62e7c420883f0122057c3594137823e00640e981d70172210441f80910102092c09b816d14d60694136413784ca047c00c80811ff207640e981d7017227a4420883f012207440fb83b1035e299c126816d14d5047e0e981d70172210441f80910102092c08f817114ca04dc0cf83ad03010696839815f1e2a))) (q (ReplayFast.packedGroup 6 0x2c4834414f989640142018bb7095232120a5c215041a3cb47bd8c4a821f119c300861308020fbc264901b058e083c10a81ef1e5a1cec39b8c4b0f1a3a2c23682510af6043a094c6090c26103c23384a3011e027431b827d0512099423e83ef029e04a483c865b094a052c5fe8c0320ae2e6a0a5c26508d61e1c399877703e6446c20b41298c12184c20784670946023c0f081db019611f43098609081e119c251828904fa0274047814f04ca12942628f4d051e100c60181290295053e0f081db08020fbc16180c904ca0ff42008161025208fc0a741619806306c82a8b9a829f18043098467099e10041f782c307fa0fdc0a78c5916b6308c5d184ab053e0864589414f829e41545b98c391f421f6c7cc414f977a2d445ce82991f3a3e820a5c3fd07ee10041f78b5b1846312c80b412984ca04da08fc265182204dc6088129163a2d9c207860f0c26117463d843d1e5a085410f811e826f07840ef90d882532d9c60883fd080208fc61890170872110408fc6311921045629885370c29044e1b58f52822308a4108410988fe3a4a061c0c3029d03d60138e231d6e07fa078c21105be084a077c22f0552083a062c367212d030e2b685730a19030622d84630036108a05dc5691cf902de17580f4811335846b384a71abd020e1e783c907d60fa475c832a81030d9c08b814e809f172c35d87ed0d6d013620f853a809716bc2d58992809311a42d087ad0f4a160a023c1d903aa020c0248361009602241e8815f01de0d1c06080471002013c02680570026283406180c500d601bc36a8a11086e072c50a84270bb631e45f98f63142e15f463f404f810601241b0804b01120f440af80ef068e030402381d503b228140408017009e3cf48468c77141a28542b984510175020604483d100920d840af804b01de0d1c06081d9010607540408047100240a405685f50be617bc1ed85eb002601740a580c3018a01ac03780f10206282436a8a1103960a6450a85f90bfa176c2f38a17143a1af43f887f51dc61e5c2578469141e3bd42518a13081e140428b404783aa011c02980bf016e004c204840d1102221c0848427111a17842b6855082132f6401b8c2a81df012404483d100960d8408480ef00a202f42c540ef809202241b081d903aa0f8c1f285f3010608041e881090222057c02580ef022a004c0898a13023e052c2c580f701f6031c84581cb142210dc50a85db142e14042168c7e823f020c024808906c207640ea83e307ca17cc10083d10222057c02580ef022a004c0898a1300ae083450680cd0bca072c78880f7210e05e479e8451142e2854280842b18fd04560848201009202241e8804b015a0d8404185f507ca0f6c2f581d503b2030c062806b016e28242c58a112116072c50a80570bce283450e84270c9612c4151875d0f31044601e8017009a013c0238c77140a28340d48a1a821307640ea80830092012c04480ef04020f441b0815f018203c40098017009a013c0238f3d211a31dc5028a0d142a10d42b980bb9436422431180ba81e30f4405683e507b617ac0ea81d90186031403580b71412072c50885e7143a192c151875b0fea1af2077c80100a202f410740c187a2363407c85fb211902a6213844280cb109c258404b8092020c04085f507ca07540ec81d3007a012c0328a03152a01442c38a8d153e18840548a99210603041738a91151e03bc3a387c50cd103be1f283e30446089414b826916e902a631081d903a60754501824b0bea17cc0548aa307a603bc8138e7f1522190c17082c681df1f2c3b58443084e1a2c54e40a98c4203ba032c04b00920d840418081049617bc1f283e307be0f6c2f581d503b200f41e88f01039e3fa40e3815f0bfa17ec2ed85e502aa423400b80f7021201940888a0d100228545088a1d142e015c0098a0502f6045407780a905c60b1c83a864304021af411187490ff103be2fa83e507b617ac3228667165e1af2032c04907a2071c0e785fb211a03dc00b8f010bca10dc2fe836102be3fa40258083010207540ec80ef00a2161c0788f6701520b8432e811f00ca221c55a8aad002609340bd8ac880cb109c032411f911a2abc55c8013049a05ec565406583aa2ebc64480650c8a2afa077c439021201241e881cf0bf6423400b8f010bca10dc04181d503b228545088427190601745d780830102092c0ea81d920e608d40778a08821301241e881cf0bf6423400b8f010bca10dc2ed836102be071c7f480830102092c0ea81d90212014402b9073100228545088a1d142e28345049087084e192c0bd8073191231e4505865d08d209345078637140d042602483d1038e073c2fd908d01ee005c2fe836102be012c041808103aa076408481111002186208aca0b06c2162c12d82f11c4e1d9c2808a128223014c0788f6711020b845558013156609340bd8ac682133c041e881cf0bca10dc2fe804b010602040ea81d9021228145548aa701e2109c1708baf00ca2a92084c43900920f440e381cf0bf6423407b80170bfa0d840af804b010602040ea81d90c4202a42c3805c8153286444a80f11ece004c1708ab102f62aec1268acc8097012c04483d10bca073a044c08303aa074c437886d0c31012e024808303aa07640e9804b015204240298a950866012c04481d503a6020c024810908522a62084c36107a2) (q (ReplayFast.packedGroup 6 0x78430981df0252164c7a5847302960aac268842f00b6404204ec085026e325c04e8bb5203200e4640409d826e11dc042807508020fbc33b809d203212ec5d382c7006e088a04ec137010a00e433b8b6518bd01d609b86010c26420403a8f51038e164c1108bb50cee2e9c1ff8ec509a22ec415981fc811f04dc047808504422ddc80c809c811f04dc034808e834b0694135422b83ba077c52881e103be2a1403c89f4834b07840ed81dd034a2a5c03c8a2a834b07840ed81dd00fe01f450141378546071c09b81e103ba012c0538085005600dc0ef8c5117162d9c618822b182209a4135812b049d04de0f081dd0546071c02580a7010a00dc09b8b7f1842093423f825104d23d6c5fe41378546069458e8136834b0a8c0e3804b010a00ac01c8613080200040d2822d04562d8c7f086750c7906960f081dd0546071c02580a7010a00ac0d28b4f16b62d5423f826904a1069600081e103be016c58e81a4854702140188037173a00e458e8bb0854300dc5f4427d826e0932136c02b16bd093e12789ec84d707840ed81dd15be2a3c03d8a2084bb095412dc031175509560429019007231aa128c08503b6077c542812b15bd093e0ee81df148a01ec5424223a0462e72110c031010905b65f6829917f105860b08b76813b00e45c44085810a088412d408582da2f7c042847d03c207745eb847f16f6029c144809c844305b40e3808508fa012c31f416d96ca05b4042847d044614a462a416d82da002c596416d84da2dec0428bd7081611f40f081db08020fbc135816d172a12fc75990250c3105b61368b2d015a2dec1fb840107de079c0f181e517a22f2c1468bcd058209a414b88fc81ff03fc12a4085810a05b45ca408584fa2dec12e8bdf03c2076c1fb8401015a01bc80c8bdb04a23a7c5e880c901960a3c15e84a517ca088401781eb04d20a34127874d0ea21eec3798f1b0c9a021427482db01b21bfc3e5866104ba2f7c334863d1f02123c5eb425184ba2f7c80c825082db05b401a8b1d17b509f612e8bdf04db07840ee802100d22f5c047d009011d0976233825d009609b413dc27b0c32002c00290ba84f7003400390ba84db0a8413e81e908ce184c304826d08ce0974025827b12120a847cf827c854309ec233825d00962f440f081db0c2618245ca82a103ca3da42518a3685432e54233825d00962f440f081db08020fbc5e682c1052e28d458f8ada84fb09ec5e9825d17a207840ed827d0d6215ec2368b450f1e0dcc36e8bc7049e01ac829427d83c2076c1fb83ef06e20e54767806b201909ee5bd825d17a2119c02586130c1209a45e581e30c7e09b67b484a284bb071c5ca825d08d612a41ff8bda84bb09745e5826d17ae071c5ca81e103be1e1c3998777082e104c28984390d060c0c0f8821500c200a45a9426d838e096e12d8b9484bb079c2338f6903c2077430986091d7e128c7c9422197b60884017825c84d711fc23b8bde84ab076c0ee8254813b09f404e425d9d6a2f3212dc1e103be00a401a8b531d0a2f6a0e3c06d038d09562ca80730309088e1118bd2849b0934128cbdb00762f32126c037007230b2111c67717c1071e1ff8eb10816071a0fbc38f1d7107be01b8c2c838f18040f081db0c26032c06482b7099106be0f081db03ed023e0f081dd2176023c051412987ee0fbc2c986b1072a04a40f741a58c1e078430981df034a1172094c3f707de01cc03a8394823f123c20f410f9d622cb40bd404b813a088c0e3804b049a04da025c1af038e180430984cb021e088c04e860f0456184c23181e307fa07840ed81dd07ee182420083ef0c321afc80f8007080e004420681290a76047c77b863712ea207444088b712f226344be804b09ba15541e241af838e180430984cb021e19ac80f410f88020fbc3008613038e132412882c7044602741158fbf035e184c20086750c1e118c203811f12ea24744c2810f0c922ef2128c09d20ce3bf2112c225166a04bc57a4225826604b4581411f844a047c635424d801a3bf211fc47d1689089608f8c73087e2d7a111c1c7044630b401c8bcc8447071c110c03b006e2f6a0fec03b173907de5928a3901622baa0bdc60107ee18241f7817a83df076c0ee8b2a8297052c5ce41c7881206be77e809c835306cc0ed8b0715ed027604e840107ee0a340f081dd2012028c005800d0c31069602c823508b502760a7840107ee0a3424f809d0c1e078430981df034a2d7c0d4805b00b208d458e845a8353309c1fe81e10802077c02d80590482114c01d8c6a834b053c1fb8401051a127c807417b872a44d20b6c03300622f320a7c14f1d6605b20bcc125060644a20bbcb6b0cee2d720b6c14f081e059e309860907e10596808802900622d4a0b0c03116f5053e1fb8401011e1824309840f0946418c146414b806e2e52087c1e103b6043a047c289011d04a6194909e823f40145b7843d1909043e580810f147602d4514410f83c2076c3c2408f813a023c23e84950c6e047a047c40f04ca11f430086130c12119c251828904fa18dc04e808f02522c740878c03181a04dc0b08b9b099612a4201828f0cb504de30081e103b6184c06480cb057a1322087cb1d00ee07840ed87d5026e043c0a582bd0191052e3218613081e183c22e84670c0207840ed84cb0cb60a3c0a58631029e22dc40e898512ea) (ReplayFast.packedGroup 6 0x3802135c155020609aa150c1030cf6079c086815504d71aac31d82ef05c60bb4343826b00f2091441a418f80a6245c0cc8873074e09fc2da8911017219ec1b4859d001e002c0f481e303ce412c35587c907520f343f4832b072a1c9c081818f030909fe029863e833302e433d836903d2078c0f383b10b6e0cac0cc86b1072a0f34355426b90e221f41018874817701e403d890680a70ebc05c81e903c619ec1b4832b00a615ec05d85bf04d902ee1d786030bf2078c0f380bb038e0a320adc05d02a102ee05c815b03d2078c1d7867b06d20cac08180530c6e09ac05d85f90c06071a05dc2e505ba0b9c0ea859d000a12740c989bf13b220d447b86d109d20a144e4827f0176262402e86310086188465240bb8c0a416405d427f926a20d44ec800b0cb626bc06680b30c923412135c6370b7a014c2bd83af0c0617e40f181e7038e12742498ed902e60a3416582dd04d5068e34286aa80a709fc02985bd0b6a223a029c1e903c60ebc05c867b06d20cac081815b0b3a003c002800b084609b40d180a3024a2224441863900a60a8443f427f83d2078c1d780b90cf60da4195810302b6167400780050016062c092827f13aa26fc2da8ef3133a09b4051863900a62624150c55d0822122428e879f0f21014e302860300a61894232426d83c6079c136427f8326056e1d781e903c6079c03b8ed902e60a341f682cb04ba0b7417481030c7216f42da849d092609ac0ad89d5048a055413f415b875e079c03b8ed903c605cc14683ed05960b7417486390b7a16d424e849304d6075405c825d0cf6040c2ce815b048a26fc41a89d909d21b4435582850d0a2722142c5c30a02155488287ae84ff0e54825415b801e17e4002800b03d2079c0aa815b02b20e540e5854a84d7181430185f9111e226443887ff10ea224c274906f0fce1b8c3e3866505b21edc321864910fe186c4428465099e00f405680d88173078c0f385b9017201dc13583af04db18e4174828c817316cc2dd85b90016425400281e903c6079c31f86390a7219e481d83af05d20fac1b3828d014602e444788991076225c136906e817318142fc859d001e002c0f481e703aa02e4142899d13aa278436785650d620e540aa818504fe1aaa142c59d03d2079c1d386b70fd21c9c0c88155072a1ac205cc00f000a002c0f481e710c221a41d386b70fd21c9c0c8815502b60e5405c427f809226bc13ec0bf0c9e133a024c5c509ae012213dc6771a6109b63f286e10d2909ae2dc863e84bb07a40f183f507f60caa0c7c1e903ce0e6c0c7890302aa096e1e58fc684ab0d6430f869684a3151c268423185b60362117c22f046203fa111c5290445093e07c8eb88447088c286424d89da13e480f411b92de25c430c40218042046a115c0211fcd088e0108cde8443008488f41fd80423dba08ac021022907be010852083c3008485c41df8042454a0eec021215d03d601080f483b700847fb41d18042198a0e3c021183906d60108fda836700847d741af8042426a0d4c0210a5d0696010827e831b0084142417f804240ba0bdc0211e6905de0108f1e82db008475b4167804205fa0b2c021185d05860108c16829f00845ff414b80422ee209ec021061904ee0108448826f0084787412b80421e9a094c0210c2903fe0108404813b008421b85d7207a14342a29092810b025c29a407580de321a025c0210b6614ec2a6903d22b210da010c0850072008404e804b03ba01cc07f81db1e2604aa025c09d009607840ef8074813b00840ed81dd013a01ac7898b2b025104ae8108c8082530084035804b010a07840ef802b02ee3a1413e409d810a02740ef804b03c23a140b2410f968e2b0a03ace8500e9008601081e91ed2012a010c021026e3acc0944021826e0ff41f7812b068e021430786010c26100409d810f058600842128551029e052c268813d035212b464d867718cd053e0f081db00de0322087c04b080e0ff41fb840107de1864763800b1dee406423d4021826e04ac0428021203207ba010c13b080204ac1fb8085009607740f081370042101c0b0814b029e043c0f1828d034a06cc150414f8096123c09b413d88020fbc16183fd068e02145cb8be917de05b419a81ae82773acc09bc04b080e04dc758817a826f0fbc095804b080e18041fb8609229a0e543588137049a153477f800f1ed104de294804a8257012c053c4070fa902760188bb080eb40640b2404b810a012c03a9019006200dc58e8b9c80eb01d40f2824c811f006482e4075965a012e309860900ea128c025814f04f5012e03a8085014e2e141108bab00c60274025808f2175029e304861300ea01dc251809d84ba0212025c1670095023e00a826c80eb021403a825b00ea095403a808503c207740ef82211756071c02580a7011e2e14095822b013a01ec03f89ec813b07840ee81df0456291403e89e6811f01d40f081dd014e06945c24075810a00c409b8479010a01d45cb901917e901d603a808f00ee04dc23c808503c2076c0e881dd08020fbc0ef809d000200240378b4d03fa2ed433b8ba704460944092824f17260b040c68a1314aa2a6c5678ab7027a04ec0da848109060b3c38042518c1e0fdc30481df0a760c6c82d424f810a076c0ee81df024a2e4c0c68a55153604b41a18ac0844707740ef8513175a04945c941fd8c02))))) (q (q (q (ReplayFast.packedGroup 6 0x1c404c8012848f1bac3bb8087082e062c8194047808e091a137c427058d091e176836d048d09261098240848f3bf430c81e50481011e023868282bb0e0c356404785da19d402385b321490136204840b017e132a023c36d05da19d428e86370ae210242038fb304de10340088007025201340818123008e014405b8fff0491011e363863706da0aec02383ab0d59011e36382ed01fe011c027c3c90d59011e1db86c70b82190c77c865f0bba175c34983c7068a091c023804f133e208449088bb1332259c057815c809f142443d88911136223444e83a10b42013a284c4df0b5e145c03d8193139627942ab85088a2f20dc4158839074e013a15dc11b1102145c03d881c84df103400383b30b7603fc094804d02320714137805b0576091a0e2c00d098e071415f80d08a3b10342038409000e102c176836d03fe18fc12486830b7215c47d9853b0a3a128c08c809500b514762068011080e001c006840b0b7215c429d84a30246014405045179102064c4c54043880e10242208043061233f2021c043008a1ff2287c011001a4552285c40708120e3422045098d963c221bcc3c308850dde34e86c1025104e609c837706f113a634e812889cb0bb4120448989b21b2c2e784888883139417f8441087a3862272ccd71c2a0874701441989be169c20c44898b4e15743d88793091110ee21d8cc289c7086410d8cee89c30a6414f8d44871b12cc1c68ce88967086410d8d0281370ec404d41a98bfa182c2a8417789ea04a203ac1771fa901be03a806f035212cc63e40f181e2084c800822086270c4c7c844dd832a316a18bc5490a4604a20bbc31702ee0bf226dc0a31916029226bd00703b9134623e863e899f13b427d80ca8983179406390a08563130415844bf857203c407f44bb84420f540c140df80c6037a19dc1010041044619d8110896b182c77044b1800612be2a6809c893f1adc3ce851883bb0ea40ee44958bae13ac09440c58ae244fa061c0c30ae64234062444b8f361d3c7bb846e88430fa41fa82c0804b1db47d1844b0bba009208ec02302390456130825f03fe3e5416f8220804b009420f842109d60452185c0c906160342248c49108763342248cccf1bf9123602f805909f6116a243c57b1d2502660388fd30b2e1b6c1c98099030d121621e82191e75120e2a68de2890314b47e9409d813a144221bc437207a04da23dc0fd1dd640ac0b3447580e20c040f08f2488e70f647f144698b961aea232c7cf0776173409787130e5206e2231c2ed06be03fa22ec6bf0cb10ce61a682030671104e273841288931364032444585b2010c31090fa8887174c05a864b22490f1681380b507860f1221fc4db1d7510d6020834f0ac60502217c6d10d9a276a216c4e70ac601041a981051e9108c67f98f5f046100860108ecc885718c431682df08530db407f41d583aa16c451f87c8883b0bb43148f8c883315742088ee4882702bc16780d8880b04b41a7814088030dbc2bc815087fb16e42798128810b13dc04243f7802a018c26983b301450fc61f883f7150604d454043f7825a04bc58c43f195b2298c0998ad687df138433240658b9201921f2c5cd026a1c8a118c4e904610f8e6b191511c4908861d483c901fd05b6854816c82770f3c110411f98fa410409d811e861713c405b42f985f20c2c3fd43df924626ac32389b287b72554101892285670acc42743c58f8206f21cfc00500b213ec02f439b909200fc407438d9c9a087c706437f816602221bcc807000a0164470884311b2002c44f80cb025a02c4654404983d2079c1ca86a902aa01244764377900e010446e436383ca078c6658cbb043632f21acc21f1b7d0c3e2838682861b25cc27d88228617010c42a43098436338421d8ce285ff33648708cd685f300fc022881a85b7177c35542d785ae256c09688c285af04bc09988ae858f376c6f3844119890ace42182031091045e0f481e3022e0caa158c4b502510abe27185ad01ae1adc3f086f885573c740f942a789d60292152d1151cc909fe002800b091a11dc27880a284fb13cc27a862c833323c447a861d11b90646002805b03c6219c42a88430c46336c02187fa831f0b947764053831e16e413f863f0016063c84a85bb0b7216cc02986050bf21674007800503d2079c1d5863904da1aac03b80a3079a0e540aa8185033209f40c888851132220c23485c507421ba20c8c199031e16e4029859d073e064439287270f261fa43e4899d135e11a426b84868333063c2dd85b300a616744ea888f07421d4a029c0530d06014c2dc85bb0b6621e4358863f03d2079c1d586ab079a0662151c1e303ce0eac1464199872a05540cc427f831e16cc358426b83ca079c16e82c28333014c49f894f074e16741c189df0f9223fc3f4826d0e4e01dc0c8418f80a61a0a05cd0bd0c71014e30185f9001e07940f481e303ce02e4029867b06d2066413f8c430b6a412c35583a9079a0cac1ca80ff020605540c7826b0c76071c33982ed05460a9469486771a490a9610d8d3d0cee34d2151c8f7048a21c2150c67719d509ae0c7827f001e310c30185f903c609ac0e38d2084d719dc0c7827f0c0617e40f481e3038e34720c7c0b90332003c0f481e30cf60da413f904b07520cac2da86ab079a03fc0f38395031e310c02981e5054209a41358e090cee) (q (ReplayFast.packedGroup 6 0x30d220cc7ad0fc21ad21c5c8c5132a272c4db897d139a074c2e986cd083108ae1d7827301fe0e24356816704c5027e3418045075e19ec1b4816f0c7208ac1c581670f72027c89e842e813f0ebc09581f5013d059e1eb8166885f19ec3418369008a0ebc0b7863904560e2c2228409080e0fc4008800708161ee404f81af0946412c2de839102e610ba222c011001a04740c690771f520f341ec8182813f004400683ed079a0f64146809f03050e2e203840b0d5a1aac1c585b5035e128a115c67b0d060da402283af02de18e4008800709ee126c279822b0d5a1aac1c9838b072205d476c818d085f40ec092805d080108ae31c84f309ee13ac26a842f000e0ebc1b486850d860634095816701fe18c402e865b05961a1c0f783b9060240ec081822b12ae24944718825135a0d3410184448457083c11586a90922117c4958927125e118c4084491937a20c44e289d108c716a40ec828488bf1924332850b0f8641c447743b992fa25e44ba891d103a26142e48555077108ae107822b11d623cc47388d51012155c2e483b98b520e963248c288457101c20484410a162d5c115892b124e204449985570b9216a43108b14845719244b68963137a27141ce83b9069a16a43b9904283df083c4c589db136224dc47c86490a1505be1748161228203fa06bc6ad0d5616d42ed817d0b35011602280d70d5a324c35540d7808a035c006863b0cf61a0c1b48ff108e63fa40b7816105c63ef20b7c0450cf618fc31d84f52096179c27440458cf618ec3418369008a05bc1d483c705ee07bc231858a833f15ac0d185b50baa04a2022c6830cf60da431f863b01ae067c08a8044833f1034204840b09ea067c11586ad08be175c1d284c90cde058222fc00d01a2032c1708220845713d420584070b6a128c2068011001a3fc42ec86a90196166c04a8182833f003435586b11fe20ea41e680d101960b8407f4115881a10242b58c350345011606b8409081618fc31d84f50a9e132c022913d01ae18fc31d84f50cf61a0c1b4819f05da045433a80f104261944356419f8cf618fc31d84f501ae102420383f1000e07ec115819e822b1034003800d0c7e18ec27a84e505da0454192867501fe1b1435686ab02c213621f8c57508b508ae02e805f0b0e15e40e3419f81ae10342038007001a102c31f863b09ea19ec3418369080211840cf85b50946166c85882230655067e06b8011000e003431f863b09ea19ec34183690d561ac41d483cd065603fc092866f033e06542a3404581ae103400884070812001c006840b0c7e18ec27a847d0d060c0c33d83150636404c1808eb9070e08ac63b85350ce60bb417182ef218201640cf84a308be16d40218037090a0114112810f84de043c4d442259256257410188ea821f101c204826f0a02268a022c97d12f214044c040438812101c003805908be02e41f8810f008a215c42088630086056424840458812101c22f8225008a11041848ce68a9f1b0434940d7a27a035a24fc6771ba904ce3f189f713d202d44f7410f821e292c09a81331481110e5688ad315422af456283c10885035e31f849f0d5616d434186ad0752035c27f863b09ea19ec1b487ef20123ac430c851b03d2002c2a784d8893f19ec31f863b09ea1b04085c69d0215035e31f863b09ea19ec30c805301ae0ddc35540d78c32014c0f480d70a7a1fbc75890090c7e18ec27a867b0d060da424f86ad0752146c2a78ed30d25153e2c88175025215e409244d989ea0e541d285470792197a24fc63f0c7613d433d85d909d112166d68dbd1bca37742428cc8874b16d42eb8edc83ab2bdc57a8af90b92136436681d481af18fc31d84f50cf61a0c1b480d7074a16d424f81290bb21ab41d4851b9dfa18640f4832a893f1a7433d43a586d21aac35883cd075203fc12e861881af18fc31d84f5074a154c06b86ab0d82042e09480530c31035e1d285ed0bd2154c3418327020618fc31d84f50b6a04a42ec85db0baa035c5a48b0b16961ad43ef8edf0c0d035e27a85530b6a04a42c785d50bb6164424a85f10bda157c24f86b50fca1f9c3f4879f0dc61c9c28d840f094601dc3d9854f0da6042c5438a75151627e405882d501ad153e4458618893f272430c43a58206127c31f863b09ea19ec1d285b509d1151e33a83ed16e20e521d2c1030cf61aac34283a4893f127c29fc6c10d55127e2ea83a58c3226d44e4890f074a16a424f413fa0a215943eb813e867f0d1419f80fe8a6f005c788453586220c5407f4531802a3a3a297c59707224134357406980d2007c0f18f050025148e05c8efc89a31fbc01040b9881a36f489384d10172148a268c30306360c446bd852f081a36f42038db70a2a00442058dbb06023ae46cf83870afa153c68681af09a23a4a297c40d1b7a101c6db831b1af6145418a8311081636ec17b83410d6203fc2bd8e9308fa11fc31f82831a19148e2068011080e0bf4341867d0ae21a1c29d85b30d551486188851d867a0bf205cc51d080e36dc003840d1b7a19dc6da8011004236942058dbb001a0c6c18990ff1e8e3bac6cf8371071e0e1c2be8db301fe3a4c898847d0172343228ec40d1b7a19dc6da84071b6e144c28a8d7b06361a0a28bc38901fd14261948ea6858f018c06e8d22857718343484223832a3ba204cc0090002088a038c40d03ce) (ReplayFast.packedGroup 6 0x1b340e981e503ce0d9c1b5894711d20e8435b87df0fd61ca43b981bb059a0b4c056892920f2243a0dec9c90d9a0f340e981e503d2079c83e834706be1afc0ee82c306920d844748947125221741d083c3059a413a040c1b1118605d41e686a9138205640f281e90102423c4ad907d037902060f3810d001e002c0f4869f02be256c16b833510ba37dc2bc8c77030a020408c8682836305d4354800f0a2207a40f381b11b9619dc6e141b1918605d41e686a9138205644e481d512b606c40f7415983d2079c0aa8159072a0eb444541ef877e171c2d181b90e561cb43f087630d6e0f7419b41d583ca07a483e8687037b077433e41b18d5227040078511079a07941df86771b7a0cbc2e389c90b4607a40f381b1128e0ea41ca81550cee1cc20d8c9c90d9a074c0f281e706060e8433e86b70d3e1f7c3f587290ee606f41658291015a067e07f8421125105d6346869f0d261ab41e3815e813f07a40f38175013d053e1ef89390c9619244ee410b897204a204fc3ad0729011636886cf13ad010e0f181e50882010c10f82191c71010e0f281e302a633f2003c6830cf60da402283af000e010c17480ff22820f34355809f0bae13bc085409f80861a0c02282e90cf60da41d780ff228207741e5814f013e0f34027865f227a252a0a7c683008a0ebc33d836900860ba407f9141079a013c312865f1f19027e3418045075e19ec1b4804305d203fc04f819f000e45041e683890c6e1f5478b814e833f1a0c02283af0cf60da402182e901fe001c8a083cd071218dc313814f8c32301408388df11c2239446e88fb00ee1222027c3d7009d027e10a867b0d060da402283af008618dc0a7800b000a09b4219805d0146045c17c800f000a079400581e3008a010c31b841b227a0d8c04f815304ae2544096885482a70c2417f414f800e1862021d13d0085045635885d90d59043e2758495026e1aaa083c1d303b2287a032c2f906c5010e31c80070d0601141d7867b06d21a74032804301fe1b0c3568389020e071c60241078d0619ec1b480450c721a740328043075e03fc36186ad0d5617540cf40658916124c094858f0a7d010e022827307da19ec34e80070c72019424e849702521b0435686ab0b22010a04fc0391a01019602282dd08ba0b9c17282830cf61a7431c80070d060ebc1b480650d621ab482587ef0bb21254342868709463bfc0a790090c3210c426a800b019a017404f8107138624a44bd89a5105223a43248621016635e2083c00b019a10047f4883f116a22f416b826e813f002c0d881d3021e060c2e6811702a6059c04f89a104de25da04fc555020d019602282dd08ba0b9c172827305060fb433d869d0c72001c34183af00ca027c30c8f9f00a60e542518fd30bfa13ac27984330aa2043e0d8800b0192270c494897b134a20a447486490c42035e0578d78813f019431c804504e60fb40038683075e19ec1b486190a363e7c081839502aa3f4c04f824501ae1a1446181691115035e0aa86ab01ae05d4087409f9392233c34280d680cb011417382e505ba0a0433d869d0c72001c34183af06d214f404f83910656040c07b80650d521b0434390090c32014c21b8129022a1354275805d03aa07bc4df89af126a20d44ea89d90aaa17242cf83a483df055412282250aaa16a40f787e50fce1e7c3e385190a02273c4bf82d911d9089645f81691111075600581550362074c2e68185022e054c366816703aa0efc0dc872b0fc241bc0f789b883ab257c4ac859f0509059e0d8853d05ae04d44274153931226bc4b2813504dd01963418045075e19ec1b4828107220cac0818fd302aa0b9c17282dd05961a7400387d50c721aac06b85890b2205d40948495029e135483e8064821f233c122886c80cb043c2aa8153044a059c0ea83c108d21fc43fa87e10f2e07bc5828af3161228cc059864b00c908962aa81d30b9a04d40838b3716362ce45938b3d147a2cfc213864b015e188421f41538aaa054c0ea81d30b9a041c59c8b2706f22cfa0eac1d51525054e0a98167078211a42e585550fe21fcc3f087a10a8607bc5828427161107be2d486b482cf2c3c1228aa282a715540e985cd077e041c0dc84430e5216ac1f283e10ee1043e08785cd02a604d41df81b90e5a1cbc3b187f708d22c8c19c8b3082a72b041228b3a821f2a6c1228b0c820f1b342d48418813f011413983ed000e010e7cf914a800f1a0c02283af0cf60da4181840b001a001c2048407081a027c115913d022a059c083853d033e0fb4174828305020b7417282e7229618e4107805d05ee0c6c23e8ee7088a054c35584731a46010c85282c9006e07bc242810f0771069e301860b0945067e1b480ff03ba0f3434941678d621ab42ec859b0c0a16d431c86bf05d219d208ac3f109e645b2083c6830cf60da4022809f081a102c1d78107079603fc17486391fc6035a083d13d0d0619ec1b48045013e0ebc0cf842f02ce069c31c82e901fe0f3463b867b022a0e2c4db888d020e217a0b3c369001a08ac2178ed9081a101c003840b075e3b9c22286ab02ce0f34107818d09ae05cc02e8153022a089402144458b6a166c2fe84a2885f0ebc14481af070e0caa0cfc6830cf60da4022800d0456027c1d7831b06520e5476983ed079a0a34355842f0936067c349442f82061034204838b0ad6))) (q (ReplayFast.packedGroup 6 0x331409c8cc68267079415981331a8504d60f281e31b8236c410c8ccc825b07940f382c5113e201c47888e111a619240588d5080cb001431880651086201c46e8135008213ac6658cc5083e10ea06cc1e5001613bc27a84fd09f2087c23b80d9080204b409a82f9197a33146638ccd0273129c1ed41358272210a096c69f03ca078c09a40d989fa1a7c00281e503c604b47b684e480af05d402286870d7e1b0c34f813f207a02040f281e302ce100401e80ed022e057c02b805101b204d631384e481b304d445388b51006232c2ab80d9117a192421380b31aed036636882cf03b21354007800503ca002c0f384eb059222e481c86a9119e152c2d6839d0d6e1f9c3f486e30f8e1ed406c83ef0a82133209ac4d503a6173409a891912c2254440b86d10aae02bc20986f70dc61e543d8819112aa13ac4a985ad12c90646324844882bf045c01e84d5000a06dc096812f026a24644b0815f00ba254427885570c4225540548781204d057e0f2800b03c613ec27684f3102e255423b80af0c9208c4044821b1ab104be0f2800b115e229c101812f09f613b42798803117a11dc1bf412f9196079c08681e5116a18c431081bb1ac904b600284fd09f20172022c13f207a02040ba81e503ce04b40cf86c30d7e1a44162815f06be0d241ae8361037a08ac1cf8191025e156c44f804509de13f427c88bd05f2200c45a8427016632c20c8c39f037a00140f2884310ce156402284ef09ea13f427c8859083e0be40c88855084e0c24680419f827e067c0ba41b791b204d444f412d827e05d4096819f83720f5c112412d83ca079c0db819f027e02040ba81e70d861afc348815f06be0d241ae8361037a0e7c0f7889f1086236c46b88d3025a04342708dce825b07940f1812d06e611941838da5006635020cfc13f02ea0f34122819f0d22057c1af8361037a23d41cf81ee848b04fc0ba83cd0372089664e81e503d2079c161907d0d2106e600580c909e203420cfc1e503ce067c0dbcc9d0589067e0408559033e170c09f800b02ea1aa481c83cd207a13540f281e9036e06e427584f309ea09f432d82450b461a4483e815f06be07741a48361073e011442181991e8106e62ac86cf0b86267445c891f0b46074c35f83c305921ea405a898e836f02042ac86cf033e04fc00581750d5240e41e6903d0b421afc34882c902be0d7c1b081bd073e07bc44f88e10ba2234a0cfc1750d520f3409f84d50102003c00581e903ce231c4e989d503a617343678559044a265c2d685f70f5e1b9c370835512920ea41ca8155030a06e40db819f07860efc056835d1d022462112c08102ea1aa446385cd13a604fc1e684eb09e613d41128c9d043d089646389a712fe273c112892c848b233c4f08989135e276449a82258c3a0f1210fc1e50016079c16182c505c2032a09fc17500a60ddc09f869083df07941b18245043d059e0b382d7107d04fe040817500a607940f383d303aa0fec1a4869f06be0d741b086c10d7e04a4161813f03de18ca09fc553000a19d409f804503de017a022c1e503c608941c6804506c6091610c8358808b07945ab804503d2079c11582cd048a043414d8255025e233445588cb0c3e38bc1828f0a84ab01140f281e9109a219c432861f04aa38bc3ec83050ee5091614c84e28457229c0978848844b07940f181e7043e08ac09788cd114e0894465422b83ca078c0f3886710ca2124112c61f1c22386c14c8e0a843f07940f183631b4a08746d7413f83ca078c0f3889f1086234c097813f1b4e36c414c8da4827f210c46b88f503d204fc0cc81ef8ade1a0209fcdd7060e04fa0eac17507a6057a0dec63309f218ba0d8c1e503c606c410e821f1aa906ee14b829d1c9906c60f281e31aae08646b2412d825a07940f481bd1ab504b60f281e9052e0a747184117801607ba076c1e503ce06ec1614081918605d4029808112d2045c36086c30d7e057c4ad8691036204b442e8579080204a417981e5001607a40f381d5021a38c407682c312520a746ad81ef81ca0322076c1e903ca38c40f3810d001603b40dd80c912520a746ad41d5918604b442e83bb03a6002c0f481e7066207540f780ed037603244948f191ad107be0f481e71cae31040f28c3f05860e5c4948375052a1d920eac1e5001607a40f381d5058624a41018297053223a47b28d7083ab002c0f480ed037624a40648297037b0a646b841bb81da00140f2800b03ce0b1416f84cf00b906c608b81750d86057c4ad86bf118602044b483bb03ca07a40f181e70362370c6d48db51bb20a6449482c304d60b7c17082e3121e23a441489c304ce0d3410d8ec0836302044b4811702ea1b0c0af82f312b5067e0f481e307623d0c19541178d3e045c8748946822f045c42e869f138e1b3c1fd83eb118602044b483bb02ea07940f3839902b20d7c35f88e9058624a41668f0b0c36187c31189c31f1a25ea0acc69f0d21045e34f83610d21020604081b1118605d41e686a9138205642e389c90b4606ec4e3869f02be256c16b83bf10ba045c4a383a10696067a08bc00f001607a40f383a9022e06141ca41bb810206c44618175079a1aa44e081590b8e27242d181bd12b60b5c1df835110ba07540cf839707420e9c4a381171115067e36681d303ca079c35b87df0fd61ca43b981bb059602b4149819e83ab) (q (ReplayFast.packedGroup 6 0x1e40b385510d1e1afc2398fd300fe033427580a90902044a054c03f0ada185c002800b03ce01740a8811907f60fcc0518c050c7d01fe002817501520fec0ad4079808a05ac032cfe90d1d011601f8685162200fc2f0847322121ab2020c041008a001c1d880530242015c0d54045808200fc02b867d0296014c1e581331fc90106002803f0bc2003c0058041014601140918683007e014c2b381290932431433e85070345011600580050082028c01f85e100a60194022867b0ace126c0944065807e178402980650d62126c09481df0ad619ea032c1e903ce096a020c041007e178403f807907da0ba40e6813f00ca02062b3800680cb014c032812880ff00fc2f0807b807e014c003863f0c76159c0bb4079808201e415186ad007e1a1433e407983ce078c01f85e100a6002c1d7812f051a0fb416e825d05d2073400386b10c720334299849480830104022c03f0d0a2c42020c15500fa001402d816b0c2e003c0f281e303ce020408b807b00fe090c17683f306ca186c6028123016601044c3885512a221fc40d893d00f2041408d80db1a1101060b5807d02aa020408b807b000a016c03f836503ca078c121861b03ce185c17683f3180a02cc02088671066225c0a6894d05aa10b2020c16b00fa001402d81550102045c03d807f06920d940f281e30486186c0f3861705da0fcc60280b301a6003c09180450082057c096404183ca078c0f380410ffe204c082811b01b6043468482691b11046e0f481e303ce342c6c582691b21034e427881710fa24ec0828a88808b050408d85610d9e056406987fb1076139c022414183ca078c0f3810d19a609a4650411b83d2078c0f38cd519d609a465140d3866a441a059c005001e048c02d81e503d2240448a8905016621140698cb71972036e19a869880f7001402d815911ea236446e8843100e21c4367835b0082139c022807b11a101160f281e907460b5403c80db19420114651407b8c6e23dc46f85ad074e1f2403d8f5c822f020403e800500b6085417c8633022e05040a6862310fe206c03d8079023618dc482414d9066225c03d8079133618dc48a414180fa001402d82150c660be408b808102d6078c0f38cef19b609a40a0881710fa240403d863712a5050603e800500b6085431982f903ca081c673408180fa001402d816b03ca078c0f3862d029a0be4076811719ce33bc66d821704d205f404082d902821f1443386e120f502060f28ce702d62544482820301021afc0a7891a82fb0794673816b12c2244c10180810d7e24c40a7c3d904d505062b182d90f961c5c01b8140829b0794002805b03c618b412181e911b223744218807033223c40208f2719ce33e43e583350e2e10d208bc1e503c6045a0a5c6850d5901f601f85e100a615a409484f309f2052c03e83ed039e04fc31e412d90d21f7441d41198232053203ec03f0bc2014c2b4812909e613e40a5800503ca002c0f181e7049a05d406681c91fd2073c77d812d029e0fa435980a30b2e0a340d4807d089e329c0168d2a82eb07940f383d5058505ae01f81e903ca0f441a3835d0d1219f20b3c4b7086504ce007800503d2079c1ca83ad0752048a03fc1e503c63bb412182ed0c5900fe03f8053007e04a434e813282bf20ec42280790ff504ce09981e503d20aec346415983b2075c3fd413f80160b9c16e80cc827314cc003413583ce0a7c14e810c81230bbc4a5403f826600fc0f281e90bce02441e583470d2504ce34f825902b1045e6508fb1193d03661c680d91c1a087470d408183d2079c35686ab079605f48a5407f8102045c349407d80fa01fc483412f83d2079c3c1412d82d605a43594117822e1a7c0ea411781021a32054c1e503ce0f5405440ed81da275c310898681db187c311898281b307940f18cdd096633a2059c87311fe0414422407f80fa01fc439407d80fa01e4059407d8ffe01f444140bb887a0864720405782d6015a059c81f00ff02ec03f880a810302cc35f803f07b2002c09886390c7613dc135808081a7202c020884481671afc01f83d9001613bc27e808103ca079c17182c2810303347f44051800a07940f1805080af05a4358405186d6016c121404586660f9a01fc0450d3e04fc81e808102ea1b0c35f868700ae036401f806500a102a616f82c280cb13ac31c405183ca079c10f81b900ca22f449189ab0da20b440288823015e35146a182991aa101464aa8923077a074c0f180d305d60c3477780ff0aae00f4028839710b210141a7871480cb087c0dc84d503c6019405884fb05d63bbc12480ff007a014430d8397016602d448c891b1092155c0548719080902ce45788a7119620fc1de82d10c92075c1a78ec2816302c445380b3100501960f2800b03ce35246a18d51084e129c2708d4b123613cc23b403f827e40f402281750d861afc343805701b2020400281e50016078c01f80ed022e04cc02e84ed09e6115c0968477025e019409a81390162350410d8d4e816302d4058880e827336ec2548d42826b0794411892307b602bc6a14133808a04fc81e81750d7e1a1c02b86c301b213dc31c406583ca078c6dc8dab0436379a01fc005080200fc27d84f709e218c420f81ef11ba09bc470403f83ca002c0f38065099e13b427982c508ee04b409a8133027200fc1cd88230c9220ba09cc1e5197a) (ReplayFast.packedGroup 6 0x75435f8f79057a3df432f8659098e19bc35690a503ba166c0ad90c31939075607884ff016207548a583950c7e18ec1fa8e8283c3068405041df833e07643f781db163a37e20ecc14d019a37ec01c8da283ab1a6c058867d21563f1a0e9c7ef095d073e01c80351a7d07361a181f683471614293419f8346067a0c7c06d031e07da0cfc0cd033e37d20e4c21b1ee5068e06681a2837700740dd4005800a14c20dec0050a6d06ee0028e8e837300147aa41b7800a31d20d8c005165906a6002902880270014009417b89fe1a6c058867d070e05ea0d1c037007636820cfc0391b3d06663ed8eaa832311fc7c2418f871e0784775417d8a2615ec6f9417b800e0c4429a86790ce618ec31781af1db105de29a8eea82eb00147b44173803200820b8c019067505be2c2852482d704a4158909882cf09a4757415fa10a016a0adc4ef008d03c61a180f10fde3ae2078c34302b603c417e415b83d2400a0acc4ed026d054e888818682a313cc22d414f888e40dc2758fa4829b001474b414b8a52001a0a0c227045203fa09fc2270452074419280fe826b09a439e86dd1ed504ce06e83f680df123c03784228263105c791877906063a2c7c58fb4825f0c6c775412d85ca10a208dc01903f504662be844b0a09045e3378658819f0ab406741138872020204dc00300020e447a384790b32026c0c3410f800a1862086c47f22264122085c3a905ee3b4a083c4091e0504161af8365212d03de2b4855081cf0fb407340f38142028c132823e81db00c46e940e785d6348a070c56d0dc9036e1b58fc481b3162409440d7806e3742069c3cb0191003e069800f1ab9034e72d8297053a38ea068c513000d03360028f58817f0b7417090c081770aa419f84be816b018c131838102fd01d601180f900e902ce1f684ba8163455c00340af85ca3c5a054c0f709b901a62058068809b179402640478c4e011a04fc01d0445025e07c90fe8113007c13a408580320fe2040c4c5086501f607c831280f716d424a40798ade0ff2032c6910bbe1a3a02bc37305e9015627d80552215014e33b8e4e80a306a40ef40458d261a3c86181a90bc215ac09440438cee38a201fc5dd0bbe197a002c03f019a001403d404189de197a007c0af1ae5002e2b5868e800b00fc0298045000a15a427d800a800b003c022800501d600fc02980d300ad002e0698128800b0014005804f04d5002e002804500fa0afc00780e1007e002c32881af0d561a7c0ef867a8017003c02280970c710016002800f008a025c20f82e7008207940f1800b08c203cc032809f0c6213c4219865b00f2246c49888d30882188402180bb00a101e609a807911c202d444f400b808200fc029800b037203442ee805680cb001404b841f01260b9c0f281e308c203cc278827f0866196c04280811236248c044809f11a618c4032821d02a5027e0f281e30486063c34f862c810310cc0f281e70102027c054843d1aba02be14c8d6a815307940f38d5f053235b204fc9830c9225ca042cd67007635da040c1e503ce32bc14c8cac808b00fc040804480ff0f3c859407d83ca079c042405183ca01940198ce68093032c263810a808b003c03b804100a600140f2800b03ce034c094804509ea42f427784f90146032c1d9866d0ce20b1404f80a907d6014403f8fdf00fa041c47b88df11ea237447080af0d9a1584024407d83ca079c00580cb058a078c03c807d03620194655821b195902be44f880711a623dc46f88db059e02bc1ce82ae81530114002800f0016014c069812909ea028c1d9809f035e1b0c00781af0d5a0f1c347409f80a6034c094800b09ea13bc23b803f0d3e1a14003816f16521aaa022c0d3008a003a03fc6ab013e1ab2022c1c70c71003e020805303ca002c0f3800f0c6e034c022807f015204a409880cb0cb60216027907880ff02a405f4045801e02c401f8005016601140428fb9017d0116059800f0162034c020803f00a60014005804509d6036423886ab0d620f3413580c900fd02ce0f38ed9016501160f281e70016010406582c5001e02c431b8045000e19e405940b1807e15a4058404581ae011203fc4eb00fd035e002805d0c5e002c064807d01ae234c478864911c103660fe84a281af03b403240d3807e03362ea82da817f003c02982e709ee0a8c05f40b3815202ca05fc115025102ce00780b1007e014c33e810f000e1a1421986ab0a0e30d2058c03f00a613cc0bd82db025102a6040803e801f079c0f1803f0c720ba413682a302e20fa435886ad0152003c27e81df000d02a6328826a801f1ab43588115008200fc029800b0192003c23b81310c9e01fe1288128801f0104005800f030600fc594800680fb02c409a892280f307940f180d880cb06c465940458c62001402e81e503c60114076838d1c350116318800b0192227c40388d30332035a020c041007e17840298045025213dc27e8638808b01140b5803f0ad6019202bc0810251011601f8081008202fc0b5803f0bc2014c005812909ee039c23b80450d1e1a7c02b80ff07961ab202bc03f00a6057435686ab07520c3c2cd4045808200fc2f08053025213ec0b380e101ce010401f85e100a604a42a884730b2e01140f381e307e605cc27e8704808b003c005816100ae061a020c16b007e1784029800b00fa01042b68129008a)))) (q (q (ReplayFast.packedGroup 6 0x25e04b80cd020a038c28a8025039e06c468a8de7043600b466281131e8e0c0c13341138a2a040c0ad857d04b5041628a8025039e06c40808deb020a345c002802d198d041610d826903923cac0898dec820306c46f14097839e06c46e480971b8e1024016824e819f11fc13481de812f145401281b108fe105c749877d0afa1cf40ad8f4706063aa46e6401d803a01f60668dda803b033c00e8d7f039e370c0128dd30376375c10d810d1a2100760678101020a00b40668f8701c6025c03e81e701fe13fc01281cf0362056c2be8d15198a379c163801d01ba06a410d82df00ba23bc7f78feb0b3504160668dc6820335f401680e3039e360465a80051a0d038e23f810504ae3c6c0cc40cf805a00940e781b11b06038c0ad80cf1bc606ec68b40e380d6331c0dc8de2819f37540aa807d012e079c07f81011bc6331c26180e31bda072c26280ce820337240b28dea80a7081467a40519ba604046f240258fde009402981cf00e203343dc82b5072601ac00386b103fa3ce402886a70d2104c6134847f1e45046601d809b806e374a029c14d02ea00ec02980cd1fa1014e0e7802500d6014c0dc809b043219dc04d816b039e0094029806b0372096204dc03b0136014c0e7802500d606e40ea409b8cee014c0b58119039e009403581b901350466098817d00a605ac08c41c1802e01ac0ca910c823300ec00b81cf004a01ac0dc81191a5e06540f480dd02ce071c051411984d211fc08c81dd0efa0666281841682fb073c012805302fa01ac0dc821682fb19dc0be4107807e041a0bec1cf004a01ac02981b902d609420b3c06b0b2207040c241318076014c0e7802500d606e40b581b10549014e01d8052810f16e429d405382fa05ac01281cf00a6021c0f240d79cce0014699408780ee035c0438e711cb2365c8908307033239d2043c06b08fe30dc1348131060e07cc0b381190e760dc43c786f30e123f2c043413184d211fc6cc91211f0a080c6ce40d79cc6399c72a91211ffa1294098405382fa05ac0e780530cee073c01b8d11000a374a029c05303b219dc06b41d984d211fc33b81d90a2a077e20b81190ef9076623f82691b2644847c282031b29014e029847f03be145420b87790e9e19dc7288f4f1ff905f60b581cf036200ec0be81d91cee001469d42059a62001473241d984f60014853417d83b2081473b8d9b1cd64484183817c840b00dc24f41d9848a394a0b5c03b004a3d1c18d816b004a073c10381d903cb073c0f2800503a9078e69680051cb907660e7820503c600140ec4205839e00947a3830304ba145401b8255040a0854133c1f1082a1cec21c870b21c61b9212ac0cd1a29081e1038255006e377212ac39100d611fc61b826904ae04142bd86f31f76061a103c2071e8e0c0c01b8ddb1b8a44840cc8de0840f3d1c18182f108fe095428a8f23006e09a4066820684ab00dc6c08d7d224206646c3420581ba00541808f4706ba43420bec1991cf504163a8873b0209009601d802482f714d428e80fe804b033401241319cde34cc14c847f04d2100a08cc73d0dba0812012c037029a00946f240f3826205f412b40258cee00ec0bd81b102b6073c08c80f3081e009412a40f38362056c0bd80f304da073c89081b1221e15f473081dd08fa19ac31c41dd81a23a4a079c1b1039e056c0ee817b0232443c0798fc3037609bc2be802d19e2099c65140f38362073c0ad817b0232443c066801703ba06c40ad857d02f613fc0e78e611cd2099c697806301ba02c4003837101e6048480a411982ea098c08c80cd1cc104662be82731d2611fc136857d04d60462139c515019a364a137c02d19f509b601680cd19e509ae0028d930a2a096e749847d04b504666858d2f0a2a0462133c2690e123a547554263819a39920bdc1dd0362092c0bd411988a6424429e811884bb073c12e8005006e341a12ec0371b0105ae01d80cd036205aa12dc063002a03740d48c8f09b6028c2dd89ba84af1c243c3878f0e661b74082424f997e06a468741dd8362056c0e7825d03ba096c12b803b049d07760c780cd0076077212ed10f031e093212dc0371b85096601d8e60849f15f406680070a263a4c23e847f049d095e066803b04ab05d4730425180763942127d1431a5d02d61c085170169093601b8dc8849310e480542458cee397a121c6b11f0618fa0e6c407039908fe27584ca846300c46f2422b85fa3ae4181837103e21f6c12940418d7e010422e416b806e378a0a7c4b10025012e295814e8037103400d804a813311fc84e401b80360264009404ba0d61534228804b0a1902762a2809d0a9205aa112c5dd020d073e01d80cd039d088e33b8d38843f00dc6a0421d806e36b210cc03b1ce1085e01d8e5c813700ec733407380e603f404d42079ba611d46e3409b8816026c00942038ea23aaa0fecf3301fe05fc5b441f7806e36aa0f7c5350cde18ea0f4c459028e1b920f3c341070e093a0f2c0371a31078e01b8d1283bf19dc6c841dd806e371a0ecc0371bb5075601b8de4839f00cc863419984d206640f9416584d20722082c2691efd030e0808fa7089a006c28f80c302be1f4c0829136826309a423f8130829f053c0b241cd8036004a0cfcfb7062e05920adc1df03b21fbc0cf815b039a2ccc33b80351aa5056e0ef81d9033e073c21284ff0572) (q (ReplayFast.packedGroup 6 0xec1ff81d480d700ec2d28329019e19dc07d810904ca3aac3a580370512099401181031eb6445c0358d38821319dc7ad8e5c81f700ec0ba80cd1ce1033e01d807504c600ec33b80ce81df03ec296850880371afc08785a5023a0ca400386ab050e0a0433e86ad0a721a7c0968161003503b60d281fa8083010426540e580c64432046c039011902ce20680b281af005406b40d9802e3822030c0610179005e00b80bc80a3014405e821f1aa9014605e803300a102f63f781db029a036405e8d47017a036433b8d4c81b700bc65440d9806a02f606c8b1d0179036606680d90cee05346ba40d9819a19dc0388230817b03b46b740a78052331204cc32718c50236018802b196101ae23f824680c3053400bcb1d002d011e190867c802f2ccc02381db002e011e00887d4802f005c0d88046802f0ae400b81530362023472e8e7702ea39c404c8d39000e029c289863f1bca11f4749802b0af633fc35880ef00d6018204cc0d10131023600b8155002e054c0ba808d000e144c86780992202029c31f847d1f36129c6f840a784ca0a0c145833f1ef5026609a8098811b06c488180178362005c023c2bd1efa3de405e8046802f039433b80170362029c73082b901b2402415c80070a26374c0158cf301de01ac358857b02123a4c697847d01ba036a00bc67701ca042c0d890ed014e0ae406c810f001a4024003851321d6436c00b80ef00d61ac42bd8e9308fa18fc31c826501223f7c81a808d1ef504a6855914a81cb19dc0d880e4822b33cc0158dd2821703cc70940e582963992023c0b10216117433e866d008d02f615e90e508ba1afc05e40d9816201841fa8394817b19bc0b086ac80d70e0c0b0833f21450186058839500c202c48a58e8880c302c41d49014802f03bc15c8233046a42b40b080ff01ca005c03086b1022a036200bc2351e6e01ac00b819701ca059c0c381830b1202f485a812881b704cc06d41558072372a0a9c0f31c2d036e11780da829f037400a90d0829700e46ea412f81ba005402c40e5846a116435040618c16115c072908d00c1047e1928682823706245cf8184822744640c7410d806e369a080c10101e204162048f9e81e303cc07881f71c0903c60788101829a040206dc05901b603fa080c0cd01e6384c33b8e1681f309c412f40f38fde053486490df03b600ec87a406f80060024037811e81cf43d470240e399da00ac6e54025804a380206bc0630b6a16dc88640c3836640c205fc3fb058502ce07d8788815f08dc08d409d85be039a040c3f5017d01f61f580b280e310343ea405786ca02ba029c0f9025d0136278804c800b07ac002405180623692012c0cd0049012e0688108804b00dc002803b1b550076002821c803707142cd4005829a001400e8025006e37ba002c03b0096006c20680050fde00dc0e7802d095e36046e38c4d1989012e0d881cf0096086c01b87ef000a006c01d802d095e103403e8d81198a09a40de86d906e6056a00dc0050fde00dc10d804b003a073c0d88d85007600b46f28cc9037606e468c806d00d6372c0ad826906e61b62002c7ef006e0014028840d0036073c0d8824d00da00ec00984b11bc5014601b8005003a06c46f4401b8096086c87887390ebe1cdc7458307003a06c46f4803b09063f2402940058096040c3f780370436073c0d8800500a200ec016805702b601c400d4057a1e21cec3858307081a040c00d806d002612c402b807c8037371c00d8cbe80a30014025821b21e21ce43af87371d161cec38583070fde073c0d88051013a056c104806b0b2e3f4c17a851306e2054a002c04b043643c439d87ef006e00740e781b10102056c035803b005a37946648005039a34640c88ddc813b1cdc74587350e82082c17982528103086c87887390ebe1cdc745873b0e160c1c016803b00a202041ff8de4810333b40f1805781a23a92029c15b00a30dcc8968056809700dc01d801d00960334028404b80a600940e7804b013a030c06b8dd71bb2086c0408c57098a15a42a4819f1ba203cc6e1810d01c503ce03882b7207e442458b40d780a602746e980c3819a073c0c7840d1b8e030c016807c818703cc0a58dda813b033400e8de48097073c025821b013a103406b81c904d2030c0718d2f03523f0a06bc1cf013a035c2068dd31b8601b40a740d79d320276025821b003a073c04e81c904d2030c06b8cf681870a64115832d04161cfc3a187331d1607c46368e86813b00740e7809d0812030c7588e548187073c00e818f1b950276733818f1cb9012e0298025039e02746e681011bce375c2068025039e0804025802d199606a468d80f30186377a025c1bb1a3603cc0168ddf0096332a080c025003a37ba04ec18f1bad014e00e81b11fba014c0168105036204046f68cc702de0272082c01d0362033e0668e7680a7033c00e81b1039e3f74029818f1ba9014e7ee8dc9005a086c14c81c904d2014c115832d04161cfc3a187331d1607c46368252819f06c40128dea803b1fbc33b80370039025e04f90d0803b00ec0ba81cf003a063c04b80e3039e01b40c78025036237546e88dd708fe086c0168cc1037235fc28a8e93082e15f43be815b0e7a115436d4097839e00740c78dd280fb34540d48cc4803b05d403e801d039e06c428a80971b8637540678dd301c7344401680051981) (ReplayFast.packedGroup 6 0x374006801502690086057840d0222003c018840908160084023813e80431034088800d01ba3a7406583d5025a0b0a007c031015e025c2068111001a003c0a2805501ba015c01084a501960f54161834705ba027c23990450d250086057840d0222025c205803d004238b4722403d815e003c0a3840d022200c402a805701ba02b40a28097001a01dc01e80cb104a0f54161834705960b7c0af895701aa238c30d834d22661bea010c40d022202bc018800f00aa051c204840b21aa008403d85d70382166a010c40b0812435400780af028e103408880310172015402b84c1028a101c02f815b00b211bc464878b0e4200840c581a102c60dc435983d702b23fc4215813280430054010889102ae06bc1e4896a80bf0044006915e80b315f401c8e3e80af0374204800d08163a7406485e5099213ac0e080fa80ab1024205813f0592011e1628059124a00d42668e42801f00c4057840d022210242058015007a011c02b80e901ba04fc02a805f042a090430d800f00b3016471e84ab1c85016625684a91c8d003e028800f0812102c164813f020625d442d805909be10444d1806b12860d4c01a814280d7040c03b8121012501660088991012a05e4091400f858a102420582c9027e101c71a800f00d6249202ac4090816015c06e82c9015e1034088813f00a203a40758139008e040c01880970022101c00a8077007a10e402a845b0c36016431f847d012a048c09283030a26026433c80ff0c5e0edc330807900fa105416980931cda026c43589e31136075c1ab86cf07461dba04dc2c5081a064c43b867707c5024e4438193136101f60a5813e80f3102420582c9027e0144203890b025617fc035405984ca024c09181250606144c08c40578272011c2068111080e1024006801500b6016402b824102a23eb202bc01500b6016420e8639002a016402d823d008e04e402b8513042a10e401880af081a0444008840708120034205847d00f2026407f809b0152065404f81c3060601f4287826501920dc4095816500a204fc795806a8137102c0678b290135015e00a805900b610340888011080e1024006812700ae18ac33d405780ae03da0a5ce35001e38ec03587be808f0054070804682330aac0a540f98cee38aa073c0431c6d034e08c80e6816b251447381ed121900c6057840d022202e405a8031027d02d6032800d01a603e405a40bf87d602fa0afc4070812003400a80e905ba017407bc15101490386203840906da0dbc35286a3091901962068409025e05c434880650aa203dc070412f86da0dbc097411d880e10240af90d10c560fc207dc40d0812003406e82c70192059c239804481a7003400a817f04f203ec1304097815e025c04ec40d022203ba04bc16b012e103408884070812003406983ed07ea0fec04e812f1d460b1c2bb817f05ba0ab4269811d02a10276006809c81a7004406982fd02de05c61b0835f025d05be1e38015173e03fc1d5802081a7037400683a902da088406980fe82db0d9c1b2812e82d7025c0b44167801a059a0b4c40d081602c20b3c3cf07a203220a5c0351c65037e1c886b0812f1034088809701be03be09f84090295039601a813e81bf073c04bc097001a005406e80c9037e03941fd80ef02d2037a0b2c12b1d9e387c2ff81528257381c2ff8e3481df03941fd8097001a037406481bf1d3a179400884090816005477580ef032a434409580a509d607bc2644149807238f2077c3fb002a037e0d780de81cb025c00680dd019206fc008801501ca3bac81580ff03360ebc01040e5812e003406e80c9037e3a742f2840d081200541bd816901fe03940e381490dca0cf435280f70d21025e04b83912055025e0778475081a044400a8097058203fc1bd819b08f6008204bc01505be03a416e809681df0f3c0774111810a005a01bc031006e04fa001c11106860bf410882fb000605b40ff415580460c740c6815503f504fe6a18039019a357a077c0fd01dd036e04680db1a9103b600f8f8f027e03b205ecb33017905560a0818d0645035e06b8c3282a7005c6ff414f9b7200ac671414b806a00c46dc413581921794264860b09da057a099c0dd00c601fc16182dd013a134c0978ea3028e054203fc3cf07aa0f5c03f80cb0d261a74112412d87f60b7c0a7411d8d3601fc16182e3013a416208cc11903d6453400b4119819a04648798e2a82330ffc08c914d023904668a68118823b19dc71f41198cee4372085c0391b6d0426002801b03ed03ee1d6802081eb06bc31f40af800a006c080402d803e00b40d2911d015d033e35583cd0d61006e066801a81371b0c891406f84ee001c04d81b304ee3ab40b781810c7d00b611c831e8037033c00d81188043018c873401b803600b4004c31901ea01bc89580010012008207ac3190cfa001c89c8f5701620e1c1be80f5010e18fc0969009203903d6711836d01e903b600f80ec80770e1c01d406f804e01bc010403b86823ae2016c171007600dc01681d3198902be07f81a5015d03be1c28eb8819f0334067840d1df9033e01d80b38cee075204dc0870c7d022e11d869b20fd021e0d3808680d712a42558e728067416c8a38ed08037006c0d184810b4a03bc1d981ad011602ca00dc1b10076006c03a8f5b0135006e035867700763d6c73c8033003635d2035c06b0cee))) (q (ReplayFast.packedGroup 6 0xe60a680030212005c027814d0006005c0188029005a0424710803716421d4478d81751c6638fc23f8199226100c6057814d0042000c00b803080430534001801703620082014c14d0006005c69380051a3d000e00e814d0036000c33b80091c5600e40d8802d02ea01540948044801305340044003829a006c71f8003029a006c71f808519fe007401d80291ae900ee0a6802d003638fc01c81b1057205d402a914b008900e60a68039007635d400790d2807705341188039803e134401c80850cee045201cc14d0362006c00a80319c7e00c42be803a806f0534024402d801a001401b800d003600b47094037829a02cc006403588fe00d2016c113039d009e01c804080270014006c0bd0362009c0448057001a101c2078012804f009c8a6800d084a0162013c027001b0ffc125800d02ea00da006c04b1b1e453471f81b1002a14540068d2708fe00b485f8df4809706c400a80671bea45340ba8e3300960034693404b9c7e15f4025406780ce453471f86771e4a38aa033d14d1c7e0c6c07c40359d2211aa013c11301c9004e01a802f027e01b40618013004e3382032c7ef02f500ce3f7803280bf1fbc7c8405d8fde06da007c7ef001d004e3f7801280b71fbc7754037806e38ca02cc01701a5015e8a4806e801301d40044055803a02c2027c1b1002901363f78172806f36dc70f804d0fde063c01b404d83a6039a024c0171c09011e0fa82110276083a020c0af1b6900f601e80da805736dc0158ce080070c64001403f819a042c719403d815a00d404680a6806305d4719803108fa0772006c7ef00ce00340a740318fde00c201dc03d1be900c633b8e2b0076148407a401d819a05340208031007e00f400d800521ae007201ec031007a38aa01fc047008200fc01890f2807f010401f804780360014079401d80360072020c1b102ea0184020814d00920112020c289003e41dc020863e807f19dc0a690dd019a00f402481b1008e0184038803f00d2445201fc03f0093018414090091f1e06340b09140807f119c01f8077008f05d40388017008b001c31f85a5010d00fe0ba803f1a6e18fc0a68017003e41dc020cf95045a089c0b08040807f18fc23e803f029a001c00b851301da121c067404181da18ec35686c51d0500fe0a68222807b19dc0a68e3e806305d47c3852f1e8e0c0423a80730722037c35683d3006200f409e82e90c72021c003403d8c7e18ec27a8f3080630c041c886ad07a63d1c180835d035e04140f783911e8e0c041ae81af0a5e3d5c00b847500e603f40bb8101000a18fc31d86ad09360b8c1778fcd021e3a6c02a402d88fe03e428a8f571c0a105c3bc874f1e8e0e441818f2304ca090a010c0af002b36ec0668148801f002c0d4400d802a004c005c00f001a002c06e8021019206fc07d402180160374007800d00fd002e20681110016006c008c0370a45003e016800b802200f4206811100620084056800f0cbe195c17190750d260b0400583c9081230d4830403d8d7e003a010c0af081a044409f800f00223a7415f800d01ba032c04b840d022210240328044802300f420580110042003c04b840d0222102407d84b5007e041c763403f8812102c1a383d3078e196427784cb0bae418201ec0110042003c018809707d60fcc1ca82c70812102c83085d700810046010800f0812102c00a803d01d603a406e804d099600fc2eb85e30022038434640118022003408d8692807b00840078097081a0444204800d007a03240df8047008b0d1c35f8044808f05b4097867c807b00840078409001a102c00a8047032a00f40518ef9047d011e010800f012e005402383e907d60cac3648409081612d420684070cb213bc26585f9009d011e204840b096a0084007840d080e003400a8049008e015c051819d225e0164276815920da030202cc05d06d6016a02bc4eb094218dc09b8658808f102420584b5001a0284052819d09d63bc409b80470cb10126204840b096a0084007800d002a06bc31f80a1038e066c2f1811701fd011e7f886aa807b0654204840b002a017c2eb803d01d61bf201ec409001a028c0648ef08043003c018840d0222005401e8021008e037415f80490382017c09c807a809300c404b800d002a05a48a581e10729011e057809c807b1024006840b07aa013406385e520f20a9c2654021815e003c204840b007a03ac06e8021099500f60078031012e10340888011080e003401e80470bf217ec26385d70a760144210818907920b0483c83fb05be0cac06880b4808f103408884070812102c00a8047096a3fb4265805d00b618141b582df0a7644f41204047807a003c32a8011001a12e415682bf008e01240ae80ff02da43dc0978680808f180c06b403d801e194c01e84a10c7100f6007801508160034204840d022200c40578021007a0afc329804921ee18ec81681ae807b1084265860509d606ac0514021881a044426380ee801f00c420681110022101c204800d0816005400780210592435406e803d017e011c647808109d60b0c26480830bf6013e29d811d0d01011e204840b00420b24007803d018e00c4203840d022202fc06e90d50202025c008800d002a011c05090b70336132419585fb0bae14ec0c4816101a20b7c05a4047806200842068111001e00f405f804f035d00f6204840b0592) (q (ReplayFast.packedGroup 4 0x1433b80cd004e000a002c00d029a006c00a800508fa11fc31f82891a510016066814d00360054008877900060014252802f19ca003c087800b1a52022c01a8e48801f0534001801b002a0b247c0800f1c9234a411d82491f5500160a6801b002a00443bc8005005e33947c08e49011e08ec08790590c6e2642002c14d000a006c2538e4b0d7e197c14790a50af611b43c786dd172100460a6800500363a2c3a7846d08d615ec25280cd00063f3c72586bf20c2197c1b880aa801b006c006801900ba0042006c14d1eb643bc0014007829a005c00680af1c06001c0098014800f053400b8025029a001c06c401380a212f4078400d829a02bc33b80d8800b0014006801b00260402002c0cd000600bc01b900909a20014150802c800b05340028031005a19dc042801b201200a201bc14d000a00c60868152805b05340028e0f00363894042814d01c500a62688e1c800b05340f58017000a008601480cd004100a60ba81b1002a00b40828029000500b601f8007829a119c00e815b0afa00b402a8007070e01942898e9308fa18fc1748638805b0c5402f4029829a4372010c14d00064374001867721e5000e0a68003002e042471f80f9029a0424001801702ea38cc01880291c7e008401c8371005a388401b805b00a60c0c6c785150261) (ReplayFast.packedGroup 3 0x2bc010806103d605d4003800300020014042803c800b2c740014001800e000c004800b00023de425f83f51ec200140a6828720c6047c04380c50c8244ec746400180020c947c4833e8003003c042800b07a200340fc820d03fe00040088141000a0e0c0a6867d0d3a047c89783b48023072c69185fd016d003e006800b010a07e40ff820d00020c2a006c00905720632005c00b05720742005c047003e06d4031800900163de410980bb076218ec04880a080170d140764009845230ea002cf97003a0c740aa83e90652008c7ff80328007000c003814d003638dc021801b009a00aa001c0070012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23514 : (runProg 6 (evenMask 217) (s23514,get4 s23514 0) p23514).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  intro h3 h9 h50 h57 h75 h115 h118 h122 h123 h125
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u114 := (R u122 (R u118 (R u113 Z2553 113) 118) 122)
  have u117 := (R u125 (R u118 (R u113 Z2712 113) 118) 125)
  have u54 := (R u118 Z2734 118)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u61 := (R u125 Z3105 125)
  have u126 := (R u125 (R u122 (R u118 Z3189 118) 122) 125)
  have good : Claims4 f s23514 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3980,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z936,(R Z4749 u126 126),Z936,Z936⟩,⟨(R u96 Z1655 96),Z6353,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2476 112),Z7490,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R (R Z268 u2 2) u5 5),Z4152,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u118 Z1134 118),Z4940,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1937,Z6574,Z1937,Z1937⟩,(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩,⟨⟨(R u65 Z452 65),Z4322,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1306 u121 121),Z5269,(R Z1306 u121 121),(R Z1306 u121 121)⟩,⟨Z2084,Z6850,Z2084,Z2084⟩,Z3399⟩,⟨⟨Z664,Z4572,Z664,Z664⟩,⟨(R u125 Z1501 125),Z6053,(R u125 Z1501 125),(R u125 Z1501 125)⟩,⟨(R Z2318 u61 61),(R Z7179 u75 75),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4016,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1010,Z4769,Z1010,Z1010⟩,⟨(R Z1762 u114 114),Z6402,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2647,Z7569,Z2647,Z2647⟩⟩,⟨⟨Z294,Z4192,Z294,Z294⟩,⟨Z1172,(R Z5071 u126 126),Z1172,Z1172⟩,⟨(R u118 Z1970 118),Z6718,(R u118 Z1970 118),(R u118 Z1970 118)⟩,(R u123 Z3086 123)⟩,⟨⟨Z504,Z4388,Z504,Z504⟩,⟨(R u122 Z1349 122),Z5394,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨(R u122 Z2165 122),Z6952,(R u122 Z2165 122),(R u122 Z2165 122)⟩,Z3446⟩,⟨⟨Z714,Z4622,Z714,Z714⟩,⟨(R u32 Z1532 32),Z6121,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2350 48),(R Z7298 u75 75),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3719⟩⟩,⟨⟨⟨Z159,Z4056,Z159,Z159⟩,⟨Z1037,Z4904,Z1037,Z1037⟩,⟨Z1834,Z6451,Z1834,Z1834⟩,⟨(R (R u118 (R Z2786 u114 114) 118) u126 126),Z7599,(R (R u118 (R Z2786 u114 114) 118) u126 126),(R (R u118 (R Z2786 u114 114) 118) u126 126)⟩⟩,⟨⟨Z336,Z4228,Z336,Z336⟩,⟨Z1195,Z5131,Z1195,Z1195⟩,⟨Z2020,(R Z6768 u75 75),Z2020,Z2020⟩,(R u125 (R u123 Z3249 123) 125)⟩,⟨⟨Z590,Z4438,Z590,Z590⟩,⟨(R u123 Z1399 123),Z5764,(R u123 Z1399 123),(R u123 Z1399 123)⟩,⟨Z2207,(R Z7054 u75 75),Z2207,Z2207⟩,Z3500⟩,⟨⟨Z765,Z4674,Z765,Z765⟩,⟨(R u32 Z1579 32),Z6185,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2401,(R Z7328 u75 75),Z2401,Z2401⟩,Z3826⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4102,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R Z1093 u117 117),Z4920,(R Z1093 u117 117),(R Z1093 u117 117)⟩,⟨Z1868,Z6501,Z1868,Z1868⟩,⟨Z2840,Z7688,Z2840,Z2840⟩⟩,⟨⟨Z383,Z4282,Z383,Z383⟩,⟨(R u96 Z1235 96),Z5214,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2044 48),Z6808,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3333⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4498,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1445 96),Z5992,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2259 48),Z7099,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3566⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z4722 u126 126),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1635 32),(R Z6266 u75 75),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2434 112),(R Z7358 u75 75),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3988,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u3 Z953 3),Z4754,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6361,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2480 112),Z7494,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z275,Z4162,Z275,Z275⟩,⟨(R u118 Z1140 118),Z4971,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R Z1950 u54 54),Z6585,(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R u123 Z3035 123)⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4336,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R Z1330 u58 58),(R Z5290 u126 126),(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R Z2130 u121 121),Z6904,(R Z2130 u121 121),(R Z2130 u121 121)⟩,Z3417⟩,⟨⟨Z670,(R Z4582 u126 126),Z670,Z670⟩,⟨(R u125 Z1507 125),Z6066,(R u125 Z1507 125),(R u125 Z1507 125)⟩,⟨(R u125 Z2331 125),Z7202,(R u125 Z2331 125),(R u125 Z2331 125)⟩,Z3665⟩⟩,⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z4026,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1017,Z4774,Z1017,Z1017⟩,⟨(R u3 Z1772 3),Z6412,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨Z2673,Z7578,Z2673,Z2673⟩⟩,⟨⟨Z298,Z4200,Z298,Z298⟩,⟨Z1180,Z5082,Z1180,Z1180⟩,⟨Z1990,(R Z6732 u75 75),Z1990,Z1990⟩,(R u125 Z3147 125)⟩,⟨⟨Z510,Z4398,Z510,Z510⟩,⟨(R u122 Z1353 122),Z5543,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u122 Z2170 122),Z6964,(R u122 Z2170 122),(R u122 Z2170 122)⟩,Z3460⟩,⟨⟨Z719,Z4632,Z719,Z719⟩,⟨(R u96 Z1546 96),Z6129,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2360 48),(R Z7309 u75 75),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3741⟩⟩,⟨⟨⟨Z179,Z4066,Z179,Z179⟩,⟨Z1041,Z4908,Z1041,Z1041⟩,⟨Z1846,Z6457,Z1846,Z1846⟩,⟨Z2797,Z7612,Z2797,Z2797⟩⟩,⟨⟨(R Z347 u67 67),Z4236,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1200,Z5140,Z1200,Z1200⟩,⟨Z2024,(R Z6772 u75 75),Z2024,Z2024⟩,(R u123 Z3255 123)⟩,⟨⟨Z611,Z4450,Z611,Z611⟩,⟨Z1413,(R Z5841 u126 126),Z1413,Z1413⟩,⟨Z2226,(R Z7059 u75 75),Z2226,Z2226⟩,Z3515⟩,⟨⟨(R Z772 u75 75),(R Z4686 u126 126),(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u96 Z1600 96),(R Z6237 u75 75),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2406 48),(R Z7335 u75 75),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4114 u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1101,Z4924,Z1101,Z1101⟩,⟨Z1873,Z6533,Z1873,Z1873⟩,⟨(R Z2866 u54 54),Z7701,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z391,Z4290,Z391,Z391⟩,⟨(R u96 Z1242 96),Z5218,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2050 48),Z6814,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3341⟩,⟨⟨Z647,Z4530,Z647,Z647⟩,⟨(R u96 Z1452 96),Z6000,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2273 112),Z7107,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3596⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4734,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u96 Z1643 96),Z6298,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2457 48),(R Z7370 u75 75),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3996,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z986 u67 67) u115 115),Z4760,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1723,Z6370,Z1723,Z1723⟩,⟨(R u112 Z2484 112),Z7506,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z284,Z4172,Z284,Z284⟩,⟨Z1149,Z5059,Z1149,Z1149⟩,⟨Z1957,Z6606,Z1957,Z1957⟩,(R u123 (R (R Z3049 u115 115) u121 121) 123)⟩,⟨⟨Z486,Z4350,Z486,Z486⟩,⟨(R u122 Z1337 122),Z5330,(R u122 Z1337 122),(R u122 Z1337 122)⟩,⟨(R Z2135 u121 121),(R Z6921 u75 75),(R Z2135 u121 121),(R Z2135 u121 121)⟩,Z3425⟩,⟨⟨Z695,Z4592,Z695,Z695⟩,⟨(R u125 Z1511 125),Z6088,(R u125 Z1511 125),(R u125 Z1511 125)⟩,⟨(R u125 Z2337 125),Z7227,(R u125 Z2337 125),(R u125 Z2337 125)⟩,Z3674⟩⟩,⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z4036,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1023,Z4779,Z1023,Z1023⟩,⟨(R Z1812 u115 115),Z6418,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R (R Z2677 u114 114) u115 115),Z7584,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨Z309,Z4210,Z309,Z309⟩,⟨Z1186,Z5098,Z1186,Z1186⟩,⟨Z2002,Z6739,Z2002,Z2002⟩,(R (R u125 (R (R Z3156 u117 117) u121 121) 125) u126 126)⟩,⟨⟨(R u3 Z520 3),Z4406,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨Z1368,Z5571,Z1368,Z1368⟩,⟨Z2177,Z6984,Z2177,Z2177⟩,Z3467⟩,⟨⟨Z724,(R Z4644 u126 126),Z724,Z724⟩,⟨(R u96 Z1557 96),Z6134,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2364 48),(R Z7316 u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3760⟩⟩,⟨⟨⟨Z184,Z4078,Z184,Z184⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4912,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1853,Z6462,Z1853,Z1853⟩,⟨Z2822,Z7634,Z2822,Z2822⟩⟩,⟨⟨(R Z352 u67 67),Z4254,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1210 32),(R Z5170 u126 126),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2028,Z6787,Z2028,Z2028⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R Z616 u75 75),Z4474,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1420 32),Z5958,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2237 u75 75),(R Z7064 u75 75),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3524⟩,⟨⟨Z777,Z4696,Z777,Z777⟩,⟨(R u96 Z1604 96),(R Z6246 u75 75),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2410 48),(R Z7343 u75 75),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4126,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1124,Z4929,Z1124,Z1124⟩,⟨Z1899,Z6541,Z1899,Z1899⟩,⟨(R u118 Z2878 118),Z7734,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z403,Z4298,Z403,Z403⟩,⟨Z1254,Z5228,Z1254,Z1254⟩,⟨(R u112 Z2065 112),Z6829,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3376⟩,⟨⟨Z652,Z4556,Z652,Z652⟩,⟨Z1466,Z6008,Z1466,Z1466⟩,⟨(R u112 Z2280 112),Z7124,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3617⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4738,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1647 96),Z6309,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2465 48),(R Z7379 u75 75),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4008,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z992,Z4764,Z992,Z992⟩,⟨Z1749,Z6385,Z1749,Z1749⟩,⟨(R (R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117) u121 121),Z7533,(R (R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117) u121 121),(R (R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117) u121 121)⟩⟩,⟨⟨Z290,(R Z4182 u126 126),Z290,Z290⟩,⟨Z1161,Z5065,Z1161,Z1161⟩,⟨Z1963,Z6629,Z1963,Z1963⟩,(R Z3078 u58 58)⟩,⟨⟨Z498,Z4374,Z498,Z498⟩,⟨(R u122 Z1342 122),Z5357,(R u122 Z1342 122),(R u122 Z1342 122)⟩,⟨(R Z2159 u58 58),(R Z6925 u75 75),(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3439⟩,⟨⟨Z704,Z4604,Z704,Z704⟩,⟨(R u32 Z1520 32),Z6113,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u125 Z2341 125),Z7258,(R u125 Z2341 125),(R u125 Z2341 125)⟩,Z3688⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z4048,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨Z1029,Z4814,Z1029,Z1029⟩,⟨Z1818,Z6434,Z1818,Z1818⟩,⟨(R (R u118 (R (R Z2781 u114 114) u117 117) 118) u126 126),Z7591,(R (R u118 (R (R Z2781 u114 114) u117 117) 118) u126 126),(R (R u118 (R (R Z2781 u114 114) u117 117) 118) u126 126)⟩⟩,⟨⟨Z329,Z4218,Z329,Z329⟩,⟨Z1191,Z5109,Z1191,Z1191⟩,⟨Z2013,Z6753,Z2013,Z2013⟩,(R (R Z3184 u54 54) u58 58)⟩,⟨⟨Z565,Z4418,Z565,Z565⟩,⟨(R Z1385 u59 59),(R Z5685 u126 126),(R Z1385 u59 59),(R Z1385 u59 59)⟩,⟨(R u122 Z2181 122),Z7002,(R u122 Z2181 122),(R u122 Z2181 122)⟩,Z3493⟩,⟨⟨Z747,Z4654,Z747,Z747⟩,⟨(R u32 Z1574 32),Z6148,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2385 112),(R Z7323 u75 75),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3764⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4090,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1076,Z4916,Z1076,Z1076⟩,⟨Z1864,Z6478,Z1864,Z1864⟩,⟨(R (R Z2835 u115 115) u117 117),Z7645,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨Z378,Z4266,Z378,Z378⟩,⟨(R u32 Z1219 32),Z5202,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2035 48),Z6797,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3322⟩,⟨⟨Z622,Z4486,Z622,Z622⟩,⟨(R u32 Z1431 32),Z5980,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2248 48),Z7091,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3534⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z4714 u126 126),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1608 96),(R Z6257 u75 75),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2430 112),(R Z7349 u75 75),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3864⟩⟩,⟨⟨⟨Z261,Z4138,Z261,Z261⟩,⟨Z1129,Z4933,Z1129,Z1129⟩,⟨(R Z1922 u117 117),Z6569,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u122 Z2988 122),Z7778,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4308 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1292,(R Z5256 u126 126),Z1292,Z1292⟩,⟨(R u112 Z2073 112),Z6833,(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3393⟩,⟨⟨Z657,Z4564,Z657,Z657⟩,⟨Z1497,(R Z6037 u75 75),Z1497,Z1497⟩,⟨(R u112 Z2287 112),Z7159,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3635⟩,⟨⟨(R Z931 u114 114),Z4745,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R u96 Z1651 96),Z6334,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2472 112),Z7435,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3982,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z941,Z4751,Z941,Z941⟩,⟨(R u96 Z1656 96),Z6354,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2477 112),Z7491,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z4154,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u118 Z1137 118),Z4946,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1942,Z6577,Z1942,Z1942⟩,(R (R u122 (R (R Z2997 u114 114) u121 121) 122) u126 126)⟩,⟨⟨Z459,Z4326,Z459,Z459⟩,⟨Z1307,Z5271,Z1307,Z1307⟩,⟨(R u57 Z2089 57),Z6870,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3412⟩,⟨⟨Z665,Z4574,Z665,Z665⟩,⟨(R u125 Z1502 125),Z6061,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨(R Z2319 u61 61),(R Z7180 u75 75),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4018,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1014,Z4770,Z1014,Z1014⟩,⟨(R Z1763 u114 114),Z6404,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2648,Z7570,Z2648,Z2648⟩⟩,⟨⟨Z295,Z4194,Z295,Z295⟩,⟨Z1173,Z5072,Z1173,Z1173⟩,⟨Z1972,Z6720,Z1972,Z1972⟩,(R u123 Z3087 123)⟩,⟨⟨Z506,Z4390,Z506,Z506⟩,⟨Z1350,Z5402,Z1350,Z1350⟩,⟨Z2167,Z6959,Z2167,Z2167⟩,Z3451⟩,⟨⟨Z715,Z4624,Z715,Z715⟩,⟨(R u32 Z1533 32),Z6122,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2351 48),(R Z7300 u75 75),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3733⟩⟩,⟨⟨⟨Z160,Z4058,Z160,Z160⟩,⟨Z1038,Z4905,Z1038,Z1038⟩,⟨Z1843,Z6452,Z1843,Z1843⟩,⟨Z2787,Z7601,Z2787,Z2787⟩⟩,⟨⟨Z340,Z4230,Z340,Z340⟩,⟨Z1196,Z5132,Z1196,Z1196⟩,⟨Z2021,(R Z6769 u75 75),Z2021,Z2021⟩,(R u125 (R u123 Z3250 123) 125)⟩,⟨⟨Z591,Z4440,Z591,Z591⟩,⟨(R u123 Z1401 123),Z5765,(R u123 Z1401 123),(R u123 Z1401 123)⟩,⟨(R Z2214 u59 59),(R Z7055 u75 75),(R Z2214 u59 59),(R Z2214 u59 59)⟩,Z3501⟩,⟨⟨Z766,Z4678,Z766,Z766⟩,⟨(R u32 Z1580 32),Z6201,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2402 48),(R Z7332 u75 75),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4104,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1094 u117 117),Z4921,(R Z1094 u117 117),(R Z1094 u117 117)⟩,⟨Z1869,Z6504,Z1869,Z1869⟩,⟨(R Z2861 u54 54),Z7690,(R Z2861 u54 54),(R Z2861 u54 54)⟩⟩,⟨⟨Z385,Z4284,Z385,Z385⟩,⟨(R u96 Z1236 96),Z5215,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2045 48),Z6809,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3335⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4500,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1446 96),Z5994,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2260 48),Z7100,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3575⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4724 u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u32 Z1637 32),(R Z6269 u75 75),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2435 112),(R Z7362 u75 75),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3990,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z958 u17 17) u51 51),Z4757,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6365,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2481 112),Z7495,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z281,Z4166,Z281,Z281⟩,⟨(R u118 Z1141 118),Z5030,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u118 Z1953 118),Z6588,(R u118 Z1953 118),(R u118 Z1953 118)⟩,(R u123 Z3044 123)⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4340,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R Z1333 u58 58),Z5292,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2131,Z6906,Z2131,Z2131⟩,Z3418⟩,⟨⟨Z671,(R Z4584 u126 126),Z671,Z671⟩,⟨(R u125 Z1508 125),Z6070,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨(R u125 Z2333 125),Z7204,(R u125 Z2333 125),(R u125 Z2333 125)⟩,Z3666⟩⟩,⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z4028,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨Z1018,Z4775,Z1018,Z1018⟩,⟨(R u3 Z1774 3),Z6413,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨Z2674,Z7579,Z2674,Z2674⟩⟩,⟨⟨Z299,Z4202,Z299,Z299⟩,⟨Z1181,Z5092,Z1181,Z1181⟩,⟨Z1993,Z6734,Z1993,Z1993⟩,(R (R u125 (R (R Z3152 u117 117) u121 121) 125) u126 126)⟩,⟨⟨(R u3 Z517 3),Z4400,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨Z1354,Z5547,Z1354,Z1354⟩,⟨Z2171,Z6967,Z2171,Z2171⟩,Z3462⟩,⟨⟨Z720,Z4634,Z720,Z720⟩,⟨(R u96 Z1547 96),Z6130,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2361 48),(R Z7311 u75 75),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3756⟩⟩,⟨⟨⟨Z180,Z4068,Z180,Z180⟩,⟨Z1042,Z4909,Z1042,Z1042⟩,⟨Z1847,Z6458,Z1847,Z1847⟩,⟨Z2807,Z7614,Z2807,Z2807⟩⟩,⟨⟨(R Z348 u67 67),Z4238,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1201,Z5142,Z1201,Z1201⟩,⟨Z2025,(R Z6773 u75 75),Z2025,Z2025⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R Z612 u75 75),Z4454,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u32 Z1414 32),Z5842,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u123 Z2227 123),(R Z7060 u75 75),(R u123 Z2227 123),(R u123 Z2227 123)⟩,Z3517⟩,⟨⟨(R Z773 u75 75),(R Z4688 u126 126),(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1601 96),(R Z6238 u75 75),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2407 48),(R Z7336 u75 75),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4116 u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1117 u54 54),Z4926,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6534,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u118 Z2867 118),Z7705,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z392,Z4292,Z392,Z392⟩,⟨(R u96 Z1244 96),Z5223,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2058 112),Z6818,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3372⟩,⟨⟨Z648,Z4536,Z648,Z648⟩,⟨(R u96 Z1456 96),Z6002,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2274 112),Z7108,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3613⟩,⟨⟨Z883,Z4735,Z883,Z883⟩,⟨(R u96 Z1644 96),Z6301,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2460 48),(R Z7371 u75 75),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3998,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z988 u67 67) u115 115),Z4761,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6373,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2485 112),Z7513,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z287,Z4174,Z287,Z287⟩,⟨Z1151,Z5061,Z1151,Z1151⟩,⟨(R u118 Z1958 118),Z6608,(R u118 Z1958 118),(R u118 Z1958 118)⟩,(R u123 (R (R Z3051 u115 115) u121 121) 123)⟩,⟨⟨Z489,Z4354,Z489,Z489⟩,⟨Z1339,Z5332,Z1339,Z1339⟩,⟨Z2136,(R Z6922 u75 75),Z2136,Z2136⟩,Z3432⟩,⟨⟨Z697,Z4596,Z697,Z697⟩,⟨(R u125 Z1512 125),Z6102,(R u125 Z1512 125),(R u125 Z1512 125)⟩,⟨(R u125 Z2338 125),Z7239,(R u125 Z2338 125),(R u125 Z2338 125)⟩,Z3675⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z4038,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1024,(R Z4782 u126 126),Z1024,Z1024⟩,⟨(R (R Z1814 u67 67) u115 115),Z6420,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R (R Z2678 u114 114) u115 115),Z7588,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨Z310,Z4212,Z310,Z310⟩,⟨Z1187,Z5105,Z1187,Z1187⟩,⟨Z2007,Z6742,Z2007,Z2007⟩,(R u125 (R (R Z3157 u117 117) u121 121) 125)⟩,⟨⟨Z522,Z4408,Z522,Z522⟩,⟨Z1371,Z5581,Z1371,Z1371⟩,⟨(R u122 Z2178 122),Z6985,(R u122 Z2178 122),(R u122 Z2178 122)⟩,Z3488⟩,⟨⟨Z735,Z4646,Z735,Z735⟩,⟨(R u96 Z1559 96),Z6136,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2375 112),(R Z7320 u75 75),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3761⟩⟩,⟨⟨⟨Z185,Z4080,Z185,Z185⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4913,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1854,Z6465,Z1854,Z1854⟩,⟨Z2823,Z7635,Z2823,Z2823⟩⟩,⟨⟨Z353,Z4258,Z353,Z353⟩,⟨(R u32 Z1212 32),(R Z5192 u126 126),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2029,Z6793,Z2029,Z2029⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z617,Z4478,Z617,Z617⟩,⟨(R u32 Z1425 32),(R Z5966 u75 75),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2242,Z7071,Z2242,Z2242⟩,Z3525⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4698,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1605 96),(R Z6250 u75 75),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2411 48),(R Z7344 u75 75),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4130,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u118 Z1125 118),Z4930,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R Z1918 u117 117),Z6546,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u118 Z2879 118),Z7737,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z404,Z4300,Z404,Z404⟩,⟨(R u57 Z1267 57),(R Z5233 u126 126),(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨(R u112 Z2067 112),Z6830,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3378⟩,⟨⟨Z653,Z4558,Z653,Z653⟩,⟨Z1483,Z6014,Z1483,Z1483⟩,⟨(R u112 Z2281 112),Z7133,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3619⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4740,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1648 96),Z6313,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2467 48),Z7411,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4010,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z993,Z4765,Z993,Z993⟩,⟨(R Z1759 u114 114),Z6386,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2628,Z7553,Z2628,Z2628⟩⟩,⟨⟨Z291,(R Z4184 u126 126),Z291,Z291⟩,⟨Z1163,Z5066,Z1163,Z1163⟩,⟨(R u118 Z1966 118),Z6638,(R u118 Z1966 118),(R u118 Z1966 118)⟩,(R u123 (R u122 Z3080 122) 123)⟩,⟨⟨Z501,Z4382,Z501,Z501⟩,⟨(R u122 Z1343 122),(R Z5361 u126 126),(R u122 Z1343 122),(R u122 Z1343 122)⟩,⟨(R Z2161 u58 58),(R Z6926 u75 75),(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3441⟩,⟨⟨Z705,Z4610,Z705,Z705⟩,⟨(R u32 Z1522 32),Z6114,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2343,Z7265,Z2343,Z2343⟩,Z3701⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z4050,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1031,Z4816,Z1031,Z1031⟩,⟨Z1821,Z6436,Z1821,Z1821⟩,⟨(R (R u118 (R (R Z2782 u114 114) u117 117) 118) u126 126),Z7593,(R (R u118 (R (R Z2782 u114 114) u117 117) 118) u126 126),(R (R u118 (R (R Z2782 u114 114) u117 117) 118) u126 126)⟩⟩,⟨⟨Z330,Z4220,Z330,Z330⟩,⟨Z1192,Z5111,Z1192,Z1192⟩,⟨Z2015,(R Z6765 u75 75),Z2015,Z2015⟩,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z567,Z4422,Z567,Z567⟩,⟨Z1388,(R Z5691 u126 126),Z1388,Z1388⟩,⟨Z2184,Z7009,Z2184,Z2184⟩,Z3495⟩,⟨⟨Z748,Z4656,Z748,Z748⟩,⟨(R u32 Z1575 32),Z6153,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2387 112),(R Z7324 u75 75),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3820⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4092,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1082,Z4917,Z1082,Z1082⟩,⟨Z1865,Z6480,Z1865,Z1865⟩,⟨(R (R Z2836 u115 115) u117 117),Z7648,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨Z379,Z4270,Z379,Z379⟩,⟨(R u32 Z1221 32),Z5208,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2038 48),Z6800,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3326⟩,⟨⟨Z628,Z4490,Z628,Z628⟩,⟨(R u32 Z1432 32),Z5982,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2249 48),Z7096,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3540⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z4716 u126 126),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1630 32),(R Z6258 u75 75),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2431 112),(R Z7353 u75 75),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3866⟩⟩,⟨⟨⟨Z262,Z4140,Z262,Z262⟩,⟨(R u118 Z1130 118),Z4934,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R Z1923 u117 117),Z6570,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R u122 (R (R Z2993 u114 114) u121 121) 122) u126 126),Z7799,(R (R u122 (R (R Z2993 u114 114) u121 121) 122) u126 126),(R (R u122 (R (R Z2993 u114 114) u121 121) 122) u126 126)⟩⟩,⟨⟨(R u65 Z441 65),Z4310,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1302 u121 121),Z5258,(R Z1302 u121 121),(R Z1302 u121 121)⟩,⟨(R u112 Z2074 112),Z6835,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3394⟩,⟨⟨Z658,Z4566,Z658,Z658⟩,⟨Z1498,(R Z6038 u75 75),Z1498,Z1498⟩,⟨Z2295,(R Z7175 u75 75),Z2295,Z2295⟩,Z3639⟩,⟨⟨(R Z932 u114 114),Z4746,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨(R u96 Z1652 96),Z6349,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2473 112),Z7454,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3984,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u3 Z942 3),Z4752,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R u96 Z1658 96),Z6356,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2478 112),Z7492,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z4158,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1138,Z4957,Z1138,Z1138⟩,⟨(R Z1945 u54 54),Z6578,(R Z1945 u54 54),(R Z1945 u54 54)⟩,(R u123 Z3031 123)⟩,⟨⟨Z471,Z4330,Z471,Z471⟩,⟨Z1312,(R Z5275 u126 126),Z1312,Z1312⟩,⟨(R (R Z2105 u9 9) u33 33),Z6897,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,Z3413⟩,⟨⟨Z666,Z4576,Z666,Z666⟩,⟨Z1504,Z6062,Z1504,Z1504⟩,⟨(R u125 Z2327 125),(R Z7181 u75 75),(R u125 Z2327 125),(R u125 Z2327 125)⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4020,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1015,Z4771,Z1015,Z1015⟩,⟨Z1765,Z6409,Z1765,Z1765⟩,⟨Z2671,Z7571,Z2671,Z2671⟩⟩,⟨⟨Z296,Z4196,Z296,Z296⟩,⟨Z1175,Z5074,Z1175,Z1175⟩,⟨Z1977,Z6725,Z1977,Z1977⟩,(R u123 Z3088 123)⟩,⟨⟨Z507,Z4392,Z507,Z507⟩,⟨(R u122 Z1351 122),Z5524,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u122 Z2168 122),Z6960,(R u122 Z2168 122),(R u122 Z2168 122)⟩,Z3455⟩,⟨⟨Z716,Z4626,Z716,Z716⟩,⟨(R u32 Z1534 32),Z6124,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2352 48),(R Z7307 u75 75),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3735⟩⟩,⟨⟨⟨Z161,Z4062,Z161,Z161⟩,⟨Z1039,Z4906,Z1039,Z1039⟩,⟨Z1844,Z6453,Z1844,Z1844⟩,⟨Z2795,Z7605,Z2795,Z2795⟩⟩,⟨⟨Z341,Z4232,Z341,Z341⟩,⟨Z1197,(R Z5136 u126 126),Z1197,Z1197⟩,⟨Z2022,(R Z6770 u75 75),Z2022,Z2022⟩,(R u125 Z3252 125)⟩,⟨⟨Z605,Z4444,Z605,Z605⟩,⟨(R u123 Z1404 123),Z5767,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2217,(R Z7056 u75 75),Z2217,Z2217⟩,Z3509⟩,⟨⟨Z770,Z4680,Z770,Z770⟩,⟨(R u32 Z1582 32),Z6209,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2403 48),(R Z7333 u75 75),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4106,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1095,Z4922,Z1095,Z1095⟩,⟨Z1870,Z6509,Z1870,Z1870⟩,⟨(R Z2864 u54 54),Z7697,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z386,Z4286,Z386,Z386⟩,⟨(R u96 Z1238 96),Z5216,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2047 48),Z6811,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3337⟩,⟨⟨Z645,(R Z4506 u126 126),Z645,Z645⟩,⟨(R u96 Z1450 96),Z5996,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2261 48),Z7101,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3591⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4732 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u32 Z1639 32),(R Z6278 u75 75),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2436 112),(R Z7363 u75 75),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3992,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z967,Z4758,Z967,Z967⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6366,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2482 112),Z7497,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z282,Z4168,Z282,Z282⟩,⟨Z1142,Z5057,Z1142,Z1142⟩,⟨Z1954,Z6601,Z1954,Z1954⟩,(R u123 (R (R Z3046 u115 115) u121 121) 123)⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4344,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1335,(R Z5296 u126 126),Z1335,Z1335⟩,⟨(R Z2133 u121 121),(R Z6919 u75 75),(R Z2133 u121 121),(R Z2133 u121 121)⟩,Z3420⟩,⟨⟨Z676,Z4588,Z676,Z676⟩,⟨Z1509,Z6077,Z1509,Z1509⟩,⟨Z2334,Z7215,Z2334,Z2334⟩,Z3668⟩⟩,⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z4032,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1019,Z4777,Z1019,Z1019⟩,⟨(R u3 Z1783 3),Z6414,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R (R Z2675 u114 114) u115 115),Z7580,(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨Z300,Z4204,Z300,Z300⟩,⟨Z1184,Z5094,Z1184,Z1184⟩,⟨Z1996,Z6735,Z1996,Z1996⟩,(R (R u125 (R (R Z3153 u117 117) u121 121) 125) u126 126)⟩,⟨⟨Z518,Z4402,Z518,Z518⟩,⟨Z1360,Z5548,Z1360,Z1360⟩,⟨(R u122 Z2172 122),Z6975,(R u122 Z2172 122),(R u122 Z2172 122)⟩,Z3463⟩,⟨⟨Z721,Z4636,Z721,Z721⟩,⟨(R u96 Z1548 96),Z6132,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2362 48),(R Z7313 u75 75),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3758⟩⟩,⟨⟨⟨Z181,Z4070,Z181,Z181⟩,⟨Z1044,Z4910,Z1044,Z1044⟩,⟨Z1848,Z6460,Z1848,Z1848⟩,⟨(R (R Z2810 u51 51) u53 53),Z7619,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R Z349 u67 67),Z4242,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1206 32),Z5144,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2026,(R Z6775 u75 75),Z2026,Z2026⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R Z613 u75 75),Z4458,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R u32 Z1418 32),Z5883,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u123 Z2229 123),(R Z7061 u75 75),(R u123 Z2229 123),(R u123 Z2229 123)⟩,Z3519⟩,⟨⟨Z774,Z4692,Z774,Z774⟩,⟨(R u96 Z1602 96),(R Z6242 u75 75),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2408 48),(R Z7337 u75 75),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4122,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1119 u54 54),Z4927,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6536,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u118 Z2869 118),Z7708,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z398,Z4294,Z398,Z398⟩,⟨(R u96 Z1245 96),Z5225,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2061 112),Z6822,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3373⟩,⟨⟨Z650,Z4540,Z650,Z650⟩,⟨(R u96 Z1457 96),Z6005,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2275 112),Z7109,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3615⟩,⟨⟨Z894,Z4736,Z894,Z894⟩,⟨(R u96 Z1645 96),Z6302,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2461 48),(R Z7373 u75 75),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4000,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z989,Z4762,Z989,Z989⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6377,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2487 112),Z7525,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z288,Z4176,Z288,Z288⟩,⟨Z1155,Z5063,Z1155,Z1155⟩,⟨(R u118 Z1960 118),Z6613,(R u118 Z1960 118),(R u118 Z1960 118)⟩,(R (R Z3075 u58 58) u59 59)⟩,⟨⟨Z491,Z4358,Z491,Z491⟩,⟨(R u122 Z1340 122),Z5336,(R u122 Z1340 122),(R u122 Z1340 122)⟩,⟨Z2145,(R Z6923 u75 75),Z2145,Z2145⟩,Z3434⟩,⟨⟨Z702,Z4600,Z702,Z702⟩,⟨Z1513,(R Z6106 u75 75),Z1513,Z1513⟩,⟨Z2339,Z7244,Z2339,Z2339⟩,Z3680⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),(R Z4042 u126 126),(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1025,Z4799,Z1025,Z1025⟩,⟨(R (R Z1815 u67 67) u115 115),Z6425,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R Z2679 u115 115),Z7589,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z320,Z4214,Z320,Z320⟩,⟨Z1188,Z5107,Z1188,Z1188⟩,⟨Z2009,(R Z6748 u75 75),Z2009,Z2009⟩,(R (R (R Z3179 u54 54) u58 58) u61 61)⟩,⟨⟨Z531,(R Z4414 u126 126),Z531,Z531⟩,⟨Z1374,Z5666,Z1374,Z1374⟩,⟨(R u122 Z2179 122),Z6986,(R u122 Z2179 122),(R u122 Z2179 122)⟩,Z3489⟩,⟨⟨Z737,Z4650,Z737,Z737⟩,⟨(R Z1570 u126 126),Z6142,(R Z1570 u126 126),(R Z1570 u126 126)⟩,⟨(R u112 Z2376 112),(R Z7321 u75 75),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3762⟩⟩,⟨⟨⟨Z186,Z4082,Z186,Z186⟩,⟨Z1070,Z4914,Z1070,Z1070⟩,⟨Z1860,Z6468,Z1860,Z1860⟩,⟨Z2833,Z7636,Z2833,Z2833⟩⟩,⟨⟨Z374,Z4260,Z374,Z374⟩,⟨(R u32 Z1215 32),Z5193,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2030,Z6795,Z2030,Z2030⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z618,Z4482,Z618,Z618⟩,⟨(R u32 Z1426 32),Z5974,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2243 48),Z7082,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3530⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z4702 u126 126),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1606 96),(R Z6253 u75 75),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2428 112),(R Z7345 u75 75),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4134,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1127,Z4931,Z1127,Z1127⟩,⟨Z1919,Z6548,Z1919,Z1919⟩,⟨Z2891,Z7750,Z2891,Z2891⟩⟩,⟨⟨Z405,Z4302,Z405,Z405⟩,⟨(R (R Z1275 u9 9) u17 17),Z5248,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2070 112),Z6831,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3380⟩,⟨⟨Z654,Z4560,Z654,Z654⟩,⟨(R Z1488 u61 61),Z6029,(R Z1488 u61 61),(R Z1488 u61 61)⟩,⟨(R u112 Z2285 112),Z7138,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3620⟩,⟨⟨Z920,Z4742,Z920,Z920⟩,⟨(R u96 Z1649 96),Z6314,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2469 48),Z7414,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4012,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z999,Z4767,Z999,Z999⟩,⟨Z1760,Z6388,Z1760,Z1760⟩,⟨Z2645,Z7567,Z2645,Z2645⟩⟩,⟨⟨Z292,Z4188,Z292,Z292⟩,⟨Z1164,Z5067,Z1164,Z1164⟩,⟨(R u118 Z1967 118),Z6660,(R u118 Z1967 118),(R u118 Z1967 118)⟩,(R u123 (R u122 Z3081 122) 123)⟩,⟨⟨Z502,Z4384,Z502,Z502⟩,⟨Z1347,Z5374,Z1347,Z1347⟩,⟨(R Z2162 u58 58),Z6948,(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3443⟩,⟨⟨Z706,(R Z4614 u126 126),Z706,Z706⟩,⟨(R u32 Z1523 32),Z6118,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2348,Z7274,Z2348,Z2348⟩,Z3708⟩⟩,⟨⟨⟨Z141,Z4052,Z141,Z141⟩,⟨Z1034,(R Z4847 u126 126),Z1034,Z1034⟩,⟨Z1822,Z6449,Z1822,Z1822⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),Z7597,(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩⟩,⟨⟨Z334,Z4222,Z334,Z334⟩,⟨Z1193,(R Z5113 u126 126),Z1193,Z1193⟩,⟨Z2016,(R Z6766 u75 75),Z2016,Z2016⟩,(R Z3236 u59 59)⟩,⟨⟨Z569,Z4430,Z569,Z569⟩,⟨(R u123 Z1390 123),(R Z5703 u126 126),(R u123 Z1390 123),(R u123 Z1390 123)⟩,⟨Z2189,Z7016,Z2189,Z2189⟩,Z3496⟩,⟨⟨Z749,Z4660,Z749,Z749⟩,⟨(R u32 Z1577 32),Z6154,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2389 112),(R Z7325 u75 75),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3823⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4098,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R Z1090 u117 117),Z4918,(R Z1090 u117 117),(R Z1090 u117 117)⟩,⟨Z1866,Z6493,Z1866,Z1866⟩,⟨(R Z2838 u115 115),Z7653,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z380,Z4274,Z380,Z380⟩,⟨(R u96 Z1229 96),Z5212,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2039 48),Z6802,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3328⟩,⟨⟨Z634,Z4492,Z634,Z634⟩,⟨(R u96 Z1440 96),Z5986,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2253 48),Z7097,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3543⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4718,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1632 32),(R Z6261 u75 75),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2432 112),(R Z7355 u75 75),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3868⟩⟩,⟨⟨⟨Z263,Z4142,Z263,Z263⟩,⟨(R u118 Z1131 118),(R Z4935 u126 126),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1924,Z6572,Z1924,Z1924⟩,(R (R u122 (R (R Z2994 u114 114) u121 121) 122) u126 126)⟩,⟨⟨(R u65 Z449 65),Z4314,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1304 u121 121),Z5259,(R Z1304 u121 121),(R Z1304 u121 121)⟩,⟨(R u112 Z2076 112),Z6842,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3395⟩,⟨⟨Z660,Z4568,Z660,Z660⟩,⟨(R u125 Z1499 125),Z6041,(R u125 Z1499 125),(R u125 Z1499 125)⟩,⟨Z2313,(R Z7176 u75 75),Z2313,Z2313⟩,Z3641⟩,⟨⟨(R Z933 u114 114),Z4747,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨(R u96 Z1653 96),Z6350,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2474 112),Z7455,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3986,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u3 Z944 3),Z4753,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6357,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2479 112),Z7493,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z4160,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u118 Z1139 118),Z4960,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R Z1948 u54 54),Z6580,(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R u123 Z3032 123)⟩,⟨⟨Z472,Z4334,Z472,Z472⟩,⟨Z1315,Z5286,Z1315,Z1315⟩,⟨Z2110,(R Z6901 u75 75),Z2110,Z2110⟩,Z3415⟩,⟨⟨Z669,Z4578,Z669,Z669⟩,⟨(R u125 Z1505 125),Z6065,(R u125 Z1505 125),(R u125 Z1505 125)⟩,⟨Z2328,(R Z7184 u75 75),Z2328,Z2328⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4024,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1016,Z4773,Z1016,Z1016⟩,⟨Z1770,Z6410,Z1770,Z1770⟩,⟨Z2672,Z7572,Z2672,Z2672⟩⟩,⟨⟨Z297,Z4198,Z297,Z297⟩,⟨Z1177,Z5080,Z1177,Z1177⟩,⟨Z1989,Z6727,Z1989,Z1989⟩,(R u122 Z3093 122)⟩,⟨⟨Z509,Z4396,Z509,Z509⟩,⟨(R u122 Z1352 122),(R Z5530 u126 126),(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨Z2169,Z6962,Z2169,Z2169⟩,Z3456⟩,⟨⟨Z718,Z4630,Z718,Z718⟩,⟨(R u32 Z1535 32),Z6126,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2359 48),(R Z7308 u75 75),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3739⟩⟩,⟨⟨⟨Z178,Z4064,Z178,Z178⟩,⟨Z1040,Z4907,Z1040,Z1040⟩,⟨Z1845,Z6456,Z1845,Z1845⟩,⟨Z2796,Z7608,Z2796,Z2796⟩⟩,⟨⟨Z346,Z4234,Z346,Z346⟩,⟨Z1198,Z5138,Z1198,Z1198⟩,⟨Z2023,(R Z6771 u75 75),Z2023,Z2023⟩,(R u123 Z3254 123)⟩,⟨⟨Z606,Z4446,Z606,Z606⟩,⟨(R Z1407 u75 75),Z5832,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨(R u123 Z2223 123),(R Z7057 u75 75),(R u123 Z2223 123),(R u123 Z2223 123)⟩,Z3510⟩,⟨⟨(R Z771 u75 75),Z4682,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u96 Z1599 96),(R Z6234 u75 75),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2405 48),(R Z7334 u75 75),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4110,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1100,Z4923,Z1100,Z1100⟩,⟨Z1871,Z6518,Z1871,Z1871⟩,⟨Z2865,Z7698,Z2865,Z2865⟩⟩,⟨⟨Z389,Z4288,Z389,Z389⟩,⟨(R u96 Z1241 96),Z5217,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2048 48),Z6812,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3339⟩,⟨⟨Z646,Z4520,Z646,Z646⟩,⟨(R u96 Z1451 96),Z5998,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2269 112),Z7103,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3595⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4733,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u32 Z1642 32),Z6293,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2437 112),(R Z7364 u75 75),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3994,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z985 u67 67) u115 115),Z4759,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨Z1712,Z6369,Z1712,Z1712⟩,⟨(R u112 Z2483 112),Z7505,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z283,Z4170,Z283,Z283⟩,⟨Z1148,Z5058,Z1148,Z1148⟩,⟨(R u118 Z1956 118),Z6604,(R u118 Z1956 118),(R u118 Z1956 118)⟩,(R u123 (R (R Z3047 u115 115) u121 121) 123)⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4346,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1336,(R Z5312 u126 126),Z1336,Z1336⟩,⟨(R Z2134 u121 121),(R Z6920 u75 75),(R Z2134 u121 121),(R Z2134 u121 121)⟩,Z3424⟩,⟨⟨Z694,Z4590,Z694,Z694⟩,⟨(R u125 Z1510 125),Z6085,(R u125 Z1510 125),(R u125 Z1510 125)⟩,⟨(R u125 Z2335 125),Z7218,(R u125 Z2335 125),(R u125 Z2335 125)⟩,Z3670⟩⟩,⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z4034,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1021,Z4778,Z1021,Z1021⟩,⟨Z1796,Z6416,Z1796,Z1796⟩,⟨(R (R Z2676 u114 114) u115 115),Z7582,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨Z308,Z4206,Z308,Z308⟩,⟨Z1185,Z5096,Z1185,Z1185⟩,⟨Z2001,Z6736,Z2001,Z2001⟩,(R (R u125 (R Z3154 u121 121) 125) u126 126)⟩,⟨⟨Z519,Z4404,Z519,Z519⟩,⟨Z1362,Z5550,Z1362,Z1362⟩,⟨(R u122 Z2176 122),Z6983,(R u122 Z2176 122),(R u122 Z2176 122)⟩,Z3465⟩,⟨⟨Z723,(R Z4642 u126 126),Z723,Z723⟩,⟨(R u96 Z1556 96),Z6133,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2363 48),(R Z7314 u75 75),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3759⟩⟩,⟨⟨⟨Z182,Z4074,Z182,Z182⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4911,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1851,Z6461,Z1851,Z1851⟩,⟨Z2821,Z7633,Z2821,Z2821⟩⟩,⟨⟨(R Z351 u67 67),(R Z4246 u126 126),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1209 32),Z5158,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2027,Z6784,Z2027,Z2027⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R Z614 u75 75),(R Z4462 u126 126),(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u32 Z1419 32),Z5954,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u123 Z2232 123),(R Z7062 u75 75),(R u123 Z2232 123),(R u123 Z2232 123)⟩,Z3521⟩,⟨⟨(R Z775 u75 75),Z4694,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1603 96),(R Z6245 u75 75),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2409 48),(R Z7339 u75 75),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4124,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1121 u54 54),Z4928,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6540,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u118 Z2870 118),Z7714,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z401,Z4296,Z401,Z401⟩,⟨(R u96 Z1247 96),Z5226,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2064 112),Z6823,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3375⟩,⟨⟨Z651,Z4554,Z651,Z651⟩,⟨(R u96 Z1458 96),Z6006,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2279 112),Z7119,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3616⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4737,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1646 96),Z6306,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2464 48),(R Z7377 u75 75),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4002,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z991,Z4763,Z991,Z991⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6380,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2520 113),Z7532,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z289,Z4178,Z289,Z289⟩,⟨Z1160,Z5064,Z1160,Z1160⟩,⟨(R u118 Z1962 118),Z6616,(R u118 Z1962 118),(R u118 Z1962 118)⟩,(R Z3077 u59 59)⟩,⟨⟨Z497,(R Z4362 u126 126),Z497,Z497⟩,⟨Z1341,Z5337,Z1341,Z1341⟩,⟨Z2158,(R Z6924 u75 75),Z2158,Z2158⟩,Z3437⟩,⟨⟨Z703,Z4602,Z703,Z703⟩,⟨Z1519,Z6110,Z1519,Z1519⟩,⟨(R u125 Z2340 125),Z7250,(R u125 Z2340 125),(R u125 Z2340 125)⟩,Z3684⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),(R Z4044 u126 126),(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1027,Z4804,Z1027,Z1027⟩,⟨(R (R Z1817 u67 67) u115 115),Z6428,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u118 Z2776 118),Z7590,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z328,Z4216,Z328,Z328⟩,⟨Z1190,Z5108,Z1190,Z1190⟩,⟨Z2010,Z6751,Z2010,Z2010⟩,(R (R Z3182 u54 54) u61 61)⟩,⟨⟨(R Z535 u9 9),(R Z4416 u126 126),(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R Z1383 u59 59),(R Z5670 u126 126),(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨Z2180,Z6992,Z2180,Z2180⟩,Z3491⟩,⟨⟨Z746,Z4652,Z746,Z746⟩,⟨Z1572,Z6146,Z1572,Z1572⟩,⟨(R u112 Z2378 112),(R Z7322 u75 75),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3763⟩⟩,⟨⟨⟨Z187,Z4084,Z187,Z187⟩,⟨Z1071,Z4915,Z1071,Z1071⟩,⟨Z1863,Z6472,Z1863,Z1863⟩,⟨(R (R Z2834 u115 115) u117 117),Z7639,(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨Z377,Z4262,Z377,Z377⟩,⟨(R u32 Z1216 32),Z5196,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2032 48),Z6796,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z621,Z4484,Z621,Z621⟩,⟨(R u32 Z1430 32),Z5977,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2247 48),Z7089,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3531⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4710,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1607 96),(R Z6254 u75 75),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2429 112),(R Z7347 u75 75),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3863⟩⟩,⟨⟨⟨Z247,Z4136,Z247,Z247⟩,⟨(R u118 Z1128 118),Z4932,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R Z1920 u117 117),Z6556,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 (R u49 Z2913 49) 57),Z7769,(R u57 (R u49 Z2913 49) 57),(R u57 (R u49 Z2913 49) 57)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4306 u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1281,Z5250,Z1281,Z1281⟩,⟨(R u112 Z2071 112),Z6832,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3392⟩,⟨⟨Z656,Z4562,Z656,Z656⟩,⟨(R Z1489 u61 61),Z6030,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u112 Z2286 112),Z7141,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3632⟩,⟨⟨Z930,Z4743,Z930,Z930⟩,⟨(R u96 Z1650 96),Z6317,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2471 48),Z7423,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4014,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1005,Z4768,Z1005,Z1005⟩,⟨(R Z1761 u114 114),Z6401,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2646,Z7568,Z2646,Z2646⟩⟩,⟨⟨Z293,Z4190,Z293,Z293⟩,⟨Z1167,Z5069,Z1167,Z1167⟩,⟨(R u118 Z1969 118),Z6717,(R u118 Z1969 118),(R u118 Z1969 118)⟩,(R u123 (R u122 Z3082 122) 123)⟩,⟨⟨Z503,Z4386,Z503,Z503⟩,⟨(R u122 Z1348 122),Z5393,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨Z2164,Z6950,Z2164,Z2164⟩,Z3445⟩,⟨⟨Z707,(R Z4616 u126 126),Z707,Z707⟩,⟨(R u32 Z1531 32),Z6120,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2349 48),(R Z7294 u75 75),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3710⟩⟩,⟨⟨⟨Z158,Z4054,Z158,Z158⟩,⟨Z1036,Z4860,Z1036,Z1036⟩,⟨Z1828,Z6450,Z1828,Z1828⟩,⟨(R (R u118 (R (R Z2785 u114 114) u117 117) 118) u126 126),Z7598,(R (R u118 (R (R Z2785 u114 114) u117 117) 118) u126 126),(R (R u118 (R (R Z2785 u114 114) u117 117) 118) u126 126)⟩⟩,⟨⟨Z335,Z4226,Z335,Z335⟩,⟨Z1194,Z5114,Z1194,Z1194⟩,⟨Z2019,(R Z6767 u75 75),Z2019,Z2019⟩,(R u125 (R u123 Z3248 123) 125)⟩,⟨⟨Z588,Z4434,Z588,Z588⟩,⟨(R u123 Z1395 123),(R Z5707 u126 126),(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨Z2204,(R Z7053 u75 75),Z2204,Z2204⟩,Z3498⟩,⟨⟨Z764,(R Z4666 u126 126),Z764,Z764⟩,⟨(R u32 Z1578 32),Z6177,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2399 u126 126),(R Z7326 u75 75),(R Z2399 u126 126),(R Z2399 u126 126)⟩,Z3824⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4100,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R Z1091 u117 117),(R Z4919 u126 126),(R Z1091 u117 117),(R Z1091 u117 117)⟩,⟨Z1867,Z6498,Z1867,Z1867⟩,⟨(R (R Z2839 u115 115) u117 117),Z7660,(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨Z382,Z4278,Z382,Z382⟩,⟨(R u96 Z1232 96),Z5213,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2041 48),Z6806,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3331⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4494,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1444 96),Z5990,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2255 48),Z7098,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3559⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4720,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1634 32),(R Z6262 u75 75),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2433 112),(R Z7356 u75 75),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3873⟩⟩,⟨⟨⟨Z267,Z4150,Z267,Z267⟩,⟨Z1133,Z4936,Z1133,Z1133⟩,⟨Z1931,Z6573,Z1931,Z1931⟩,(R (R u122 (R Z2995 u121 121) 122) u126 126)⟩,⟨⟨(R u65 Z450 65),Z4318,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1305 u121 121),Z5261,(R Z1305 u121 121),(R Z1305 u121 121)⟩,⟨Z2083,Z6849,Z2083,Z2083⟩,Z3397⟩,⟨⟨Z663,Z4570,Z663,Z663⟩,⟨Z1500,Z6050,Z1500,Z1500⟩,⟨(R Z2316 u61 61),(R Z7177 u75 75),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3653⟩,⟨⟨(R Z934 u114 114),Z4748,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨(R u96 Z1654 96),Z6352,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2475 112),Z7489,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3978⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23514 ok23514)
