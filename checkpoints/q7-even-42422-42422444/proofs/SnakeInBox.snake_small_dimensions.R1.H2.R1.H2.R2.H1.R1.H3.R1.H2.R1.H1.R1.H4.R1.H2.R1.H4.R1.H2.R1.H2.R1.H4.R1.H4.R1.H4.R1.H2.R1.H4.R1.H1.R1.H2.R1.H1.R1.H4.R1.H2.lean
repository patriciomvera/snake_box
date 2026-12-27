import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s42408 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3359007) (lf 78073244581902) (lf 2113540)) (node (lf 810742502202318980) (lf 8855193843688383250456) (lf 1071965570885075014) (lf 810742502202318980)) (node (lf 12819325111) (lf 8043708252224643252268) (lf 12819325111) (lf 12819325111)) (node (lf 17114587351) (lf 141301337702422) (lf 17114587351) (lf 17114587351))) (node (node (lf 1155085) (lf 3227987) (lf 747682203089190932) (lf 1155085)) (node (lf 26941055131685) (lf 9298086838244058185752) (lf 26941055131685) (lf 26941055131685)) (node (lf 13490512009) (lf 8043744286519220420662) (lf 13490512009) (lf 13490512009)) (node (lf 16980517069) (lf 93469293854762) (lf 16980517069) (lf 16980517069))) (node (node (lf 7674566190327676371080) (lf 6641512492847125954576) (lf 1071947978161569814) (lf 7674566190327676371080)) (node (lf 7583703085) (lf 8043618171436002656284) (lf 7583703085) (lf 7583703085)) (node (lf 1522266157846528083) (lf 9298239994716249522262) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1135043461982617780) (lf 738665108095549448) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 8043618172539877081226) (lf 9298059812248247402512) (lf 8781397866791225835556) (lf 8043618172539877081226)) (node (lf 12416639145) (lf 9371765731446508404766) (lf 12416639145) (lf 12416639145)) (node (lf 14564384921) (lf 1157559254048997388) (lf 14564384921) (lf 14564384921)) (node (lf 2105473) (lf 891789696731086860) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11074084997) (lf 3260715) (lf 8781343811501069385742) (lf 11074084997)) (node (lf 100617059360903) (lf 7822203197156533583896) (lf 100617059360903) (lf 100617059360903)) (node (lf 1564857) (lf 8043618181331607306286) (lf 1564857) (lf 1564857)) (node (lf 2105567) (lf 1071945232335880218) (lf 2105567) (lf 2105567))) (node (node (lf 95118293049477) (lf 3211631) (lf 765703198936973332) (lf 95118293049477)) (node (lf 11611234445) (lf 6198817663272125448220) (lf 11611234445) (lf 11611234445)) (node (lf 1810637) (lf 8043744288718243676218) (lf 1810637) (lf 1810637)) (node (lf 1648379043718479918) (lf 1098993765584617505) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 10182981059645284720644) (lf 7600761199080276983824) (lf 1098993765584617494) (lf 10182981059645284720644)) (node (lf 12550840467) (lf 8043708243428550230044) (lf 12550840467) (lf 12550840467)) (node (lf 64327135158293) (lf 141303216980001) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153058410180837560) (lf 6272631650169745866760) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 121506572230797) (lf 9298140877041540218896) (lf 9224317882944665042980) (lf 121506572230797)) (node (lf 12685107371) (lf 9298086841542593069086) (lf 12685107371) (lf 12685107371)) (node (lf 121510733439131) (lf 891801246435426318) (lf 121510733439131) (lf 121510733439131)) (node (lf 3293443) (lf 6125012663782550487052) (lf 3293443) (lf 3293443)))) (node (node (node (lf 22541666164741) (lf 3375425) (lf 9224119712466432475150) (lf 22541666164741)) (node (lf 101716168335525) (lf 6863008534118911098904) (lf 101716168335525) (lf 101716168335525)) (node (lf 14295834757) (lf 8855401021365870575662) (lf 14295834757) (lf 14295834757)) (node (lf 958501) (lf 1071946879925600292) (lf 958501) (lf 958501))) (node (node (lf 9961593105864873607183) (lf 3309943) (lf 108859570569236) (lf 9961593105864873607183)) (node (lf 61026049810447) (lf 6862945485923151052828) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405532684431) (lf 9298113886230101524552) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577380161132323012656) (lf 5239505895649074839560) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 101165808427144) (lf 7379454313390888255504) (lf 9224110711864247484442) (lf 101165808427144)) (node (lf 11363464596172608667668) (lf 9372026939125384740892) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 65426915254343) (lf 1157518571849728008) (lf 65426915254343) (lf 65426915254343)) (node (lf 9372081034555501134042) (lf 9002776794681489833992) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 86441664369572614550798358) (lf 7895909108658213191704) (lf 891803993603883046) (lf 86441664369572614550798358)) (node (lf 9224227824150619963546) (lf 7822203205952626606120) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241820749) (lf 88521021014036) (lf 6241820749) (lf 6241820749)) (node (lf 3211535) (lf 9002758782482003574796) (lf 3211535) (lf 3211535)))) (node (node (node (lf 110510650499205) (lf 3457353) (lf 1071934784559497230) (lf 110510650499205)) (node (lf 1342104577880981547) (lf 9371783742546483036184) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 118210990497927) (lf 9371927873127721943092) (lf 118210990497927) (lf 118210990497927)) (node (lf 16711753897) (lf 141298385207334) (lf 16711753897) (lf 16711753897))) (node (node (lf 7600770206283894702214) (lf 3375485) (lf 945840589646282774) (lf 7600770206283894702214)) (node (lf 131403384971407) (lf 8855220867485170778140) (lf 131403384971407) (lf 131403384971407)) (node (lf 7583965257) (lf 9298122896727891165262) (lf 7583965257) (lf 7583965257)) (node (lf 8121131061) (lf 7305550239107557474312) (lf 8121131061) (lf 8121131061))) (node (node (lf 102815008792731) (lf 8855220860888101011472) (lf 9002902905366661087258) (lf 102815008792731)) (node (lf 11437260579666835849238) (lf 7600833264370896437278) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 122060287959238) (lf 725164211797442572) (lf 122060287959238) (lf 122060287959238)) (node (lf 16980598973) (lf 9224470989938833129480) (lf 16980598973) (lf 16980598973))) (node (node (lf 1319071) (lf 8043492068447412797464) (lf 9224263843047671382058) (lf 1319071)) (node (lf 12685058221) (lf 9298086847040151207976) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 141303619682324) (lf 1826911) (lf 1826911)) (node (lf 3408153) (lf 945832895481266188) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1138823) (lf 3522847) (lf 747675606019391502) (lf 1138823)) (node (lf 98967590576260) (lf 6420241640352802766872) (lf 1126008766682021958) (lf 98967590576260)) (node (lf 12819292335) (lf 8855419034664868462636) (lf 12819292335) (lf 12819292335)) (node (lf 17114587295) (lf 10805493782) (lf 17114587295) (lf 17114587295))) (node (node (lf 42333143932933) (lf 3391829) (lf 1071941381091704852) (lf 42333143932933)) (node (lf 33538124898317) (lf 9298113859841822457880) (lf 33538124898317) (lf 33538124898317)) (node (lf 14027399305) (lf 9371927874227233570870) (lf 14027399305) (lf 14027399305)) (node (lf 138554573144268) (lf 945864784204152902) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 1269907) (lf 7822104113566684741648) (lf 891806189405683734) (lf 1269907)) (node (lf 11879702701) (lf 9371783744745506291740) (lf 11879702701) (lf 11879702701)) (node (lf 120410953392339) (lf 9298239996915272777818) (lf 120410953392339) (lf 120410953392339)) (node (lf 69826975031351) (lf 1071931485487022088) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 51129237069845) (lf 7822347307946563190800) (lf 7305676355290286866468) (lf 51129237069845)) (node (lf 12416622745) (lf 8855274911780210950174) (lf 12416622745) (lf 12416622745)) (node (lf 16711885001) (lf 88520215658510) (lf 16711885001) (lf 16711885001)) (node (lf 1056881) (lf 76973732954124) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1351813) (lf 3440941) (lf 6272631653468280750094) (lf 1351813)) (node (lf 819750800968704134) (lf 9150368770466037219352) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1548473) (lf 9298059828740921819182) (lf 1548473) (lf 1548473)) (node (lf 2105565) (lf 88521021767706) (lf 2105565) (lf 2105565))) (node (node (lf 7526974222789667537028) (lf 3309935) (lf 1098969576328445972) (lf 7526974222789667537028)) (node (lf 103915460010125) (lf 6715326497336932417564) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 9150566947541339553850) (lf 1695823) (lf 1695823)) (node (lf 132507191861423) (lf 141301337997394) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 47832447000599) (lf 8855139796094808195088) (lf 130849803452438) (lf 47832447000599)) (node (lf 16308986039) (lf 8043735265026314502172) (lf 16308986039) (lf 16308986039)) (node (lf 12544308438262509879316) (lf 725157614459142152) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 68727731871803) (lf 738665113598590984) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 990895282853224602) (lf 9372062961325334003728) (lf 1098968476951674916) (lf 990895282853224602)) (node (lf 138001394393259) (lf 9371900839435329765406) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003407855771) (lf 945833995731091470) (lf 138003407855771) (lf 138003407855771)) (node (lf 3416479) (lf 9224065668171392303116) (lf 3416479) (lf 3416479)))) (node (node (node (lf 40133852274697) (lf 3506497) (lf 9002776797980024717326) (lf 40133852274697)) (node (lf 11879653543) (lf 7822239225953552613400) (lf 11879653543) (lf 11879653543)) (node (lf 13691846788) (lf 9371927869829187059758) (lf 13691846788) (lf 13691846788)) (node (lf 16040911047) (lf 141298250989604) (lf 16040911047) (lf 16040911047))) (node (node (lf 113809185431691) (lf 3424633) (lf 115456640434196) (lf 113809185431691)) (node (lf 91277957943850287122169870) (lf 7895963154052764991516) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071971074416623758) (lf 8043708269816829296716) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1974481) (lf 6051162634893771505672) (lf 1974481) (lf 1974481))) (node (node (lf 972878685320454280) (lf 9371702673355143708688) (lf 8781397861293667696666) (lf 972878685320454280)) (node (lf 16443187381) (lf 6420223629252828135454) (lf 16443187381) (lf 16443187381)) (node (lf 65426781003847) (lf 1157540562082611208) (lf 65426781003847) (lf 65426781003847)) (node (lf 9372076526007534436538) (lf 8781541966586139164680) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 122606218076303) (lf 9371648634557661675544) (lf 945847189132427302) (lf 122606218076303)) (node (lf 4094124061) (lf 7896026211044618059816) (lf 4094124061) (lf 4094124061)) (node (lf 6241755165) (lf 90168610816020) (lf 6241755165) (lf 6241755165)) (node (lf 3457297) (lf 7748398199865981878284) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7379382255801213173892) (lf 3195211) (lf 1125977980356444174) (lf 7379382255801213173892)) (node (lf 102816082665643) (lf 8043681219631762702360) (lf 102816082665643) (lf 102816082665643)) (node (lf 1035945575865450695) (lf 9298059833138968330294) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 136354878521512) (lf 891806195512819754) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 7600842271574514024582) (lf 3473789) (lf 1125984577425457174) (lf 7600842271574514024582)) (node (lf 7010555477762724118670) (lf 7822230220953321111580) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027448521) (lf 9298140911126400680014) (lf 14027448521) (lf 14027448521)) (node (lf 136905641320661) (lf 639585921796259848) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 102814874558603) (lf 9371756716550672252944) (lf 9002956948562189631514) (lf 102814874558603)) (node (lf 104465954168998) (lf 7527055295275178770462) (lf 104465954168998) (lf 104465954168998)) (node (lf 5973401673) (lf 747686058225090572) (lf 5973401673) (lf 5973401673)) (node (lf 69827243729007) (lf 6124958620587021942796) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1351717) (lf 9371657641756916432920) (lf 9224317886243199926314) (lf 1351717)) (node (lf 16980091053) (lf 9298122875837170237480) (lf 16980091053) (lf 16980091053)) (node (lf 6376087583) (lf 141304022384660) (lf 6376087583) (lf 6376087583)) (node (lf 3522841) (lf 9224443970540092112908) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1089541) (lf 3227943) (lf 1071934784021905422) (lf 1089541)) (node (lf 161631296618535) (lf 7822194189957278826520) (lf 1098993765719113810) (lf 161631296618535)) (node (lf 17114325167) (lf 9372080991117006307372) (lf 17114325167) (lf 17114325167)) (node (lf 1056861) (lf 747686059164614682) (lf 1056861) (lf 1056861))) (node (node (lf 9887797121270329483268) (lf 3318163) (lf 747687700647411732) (lf 9887797121270329483268)) (node (lf 97318390292645) (lf 9298122867041077215256) (lf 97318390292645) (lf 97318390292645)) (node (lf 181425459019852) (lf 8043681238323460374586) (lf 181425459019852) (lf 181425459019852)) (node (lf 138554572898476) (lf 1098987168514752545) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 29139004497941) (lf 9297843639466133225488) (lf 93466407550998) (lf 29139004497941)) (node (lf 11879686289) (lf 8855337961075482624028) (lf 11879686289) (lf 11879686289)) (node (lf 1089990970954121427) (lf 9372081016405773746266) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1684415537855774774) (lf 6272586614173472079880) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 33537050976269) (lf 9371873810140984098832) (lf 9224137738959569895460) (lf 33537050976269)) (node (lf 16711622809) (lf 7527172388865490616350) (lf 16711622809) (lf 16711622809)) (node (lf 6241869851) (lf 725164211931660302) (lf 6241869851) (lf 6241869851)) (node (lf 2105585) (lf 747674506507763724) (lf 2105585) (lf 2105585)))) (node (node (node (lf 11208351879) (lf 3522863) (lf 9002749776382260445198) (lf 11208351879)) (node (lf 1035927981531652230) (lf 7379508360984463310872) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1515697) (lf 8043708253324154880046) (lf 1515697) (lf 1515697)) (node (lf 1777825) (lf 765702099425329185) (lf 1777825) (lf 1777825))) (node (node (lf 7527046286980976582788) (lf 3441009) (lf 945849385739436052) (lf 7527046286980976582788)) (node (lf 6936768500368374268044) (lf 7822131141761518780444) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449731143) (lf 9372026955618059157562) (lf 7449731143) (lf 7449731143)) (node (lf 9372026984762366017742) (lf 1157559260625666158) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1252047979033067543) (lf 6862900443329807499280) (lf 137447141720086) (lf 1252047979033067543)) (node (lf 133053390700724) (lf 9371900838335818137628) (lf 133053390700724) (lf 133053390700724)) (node (lf 14832804051) (lf 141296371138568) (lf 14832804051) (lf 14832804051)) (node (lf 1702429936633724986) (lf 7748380183268449107976) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 17044242358287) (lf 6346382606463792283672) (lf 7748398214159633039398) (lf 17044242358287)) (node (lf 16845889723) (lf 9150566932148176764958) (lf 16845889723) (lf 16845889723)) (node (lf 1126021967399051418) (lf 1098966829294845966) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3547567) (lf 7748371178268217606156) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205143287027277828) (lf 3211591) (lf 9002902898769591320590) (lf 9740205143287027277828)) (node (lf 101716168319113) (lf 9150404799263056248856) (lf 101716168319113) (lf 101716168319113)) (node (lf 47834058006599) (lf 9372080992216517935150) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175128777) (lf 891803996489564198) (lf 16175128777) (lf 16175128777))) (node (node (lf 113810124972175) (lf 3539321) (lf 1126030756914511892) (lf 113810124972175)) (node (lf 131403519221931) (lf 7600833263271384809500) (lf 131403519221931) (lf 131403519221931)) (node (lf 1712209) (lf 9372026965513663807564) (lf 1712209) (lf 1712209)) (node (lf 2007283) (lf 7748263089678137262088) (lf 2007283) (lf 2007283))) (node (node (lf 50031738724379) (lf 7895981161854204739600) (lf 7305676349792728727578) (lf 50031738724379)) (node (lf 134702859460773) (lf 7379454321087469649950) (lf 134702859460773) (lf 134702859460773)) (node (lf 65427317907479) (lf 88519813808136) (lf 65427317907479) (lf 65427317907479)) (node (lf 14020102025499227619420) (lf 8781596009781667708936) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 999903581619609754) (lf 6641539518842936737816) (lf 9224443984833743274022) (lf 999903581619609754)) (node (lf 8389107765) (lf 7600959370658021179432) (lf 8389107765) (lf 8389107765)) (node (lf 16980353243) (lf 93461307203604) (lf 16980353243) (lf 16980353243)) (node (lf 3277077) (lf 9224137725765430362124) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7379454317793767399556) (lf 3342667) (lf 93461307113492) (lf 7379454317793767399556)) (node (lf 102816082649227) (lf 9371846792941266337816) (lf 102816082649227) (lf 102816082649227)) (node (lf 1035945575865442438) (lf 8855364996966898057270) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1925291) (lf 945849391041364010) (lf 1925291) (lf 1925291))) (node (node (lf 44531361898505) (lf 3383707) (lf 945846087204503574) (lf 44531361898505)) (node (lf 8781505959783715618958) (lf 7600878299267658596380) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16174948557) (lf 9372062995410194464846) (lf 16174948557) (lf 16174948557)) (node (lf 139104933028053) (lf 765686706262409224) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 102815008776331) (lf 9297978747454954586128) (lf 1071941381629263898) (lf 102815008776331)) (node (lf 3825655833) (lf 9297942726354516951070) (lf 3825655833) (lf 3825655833)) (node (lf 8120901717) (lf 1157518572118163468) (lf 8120901717) (lf 8120901717)) (node (lf 115457138711704186097745982) (lf 8781289767206029213708) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 3557105701) (lf 6715371531134182948888) (lf 1098971775486558250) (lf 3557105701)) (node (lf 4228341791) (lf 9372080988917983051816) (lf 4228341791) (lf 4228341791)) (node (lf 8523604047) (lf 91270269943830) (lf 8523604047) (lf 8523604047)) (node (lf 3277083) (lf 693632409685622798) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1409392645) (lf 3424553) (lf 6051225688587089690638) (lf 1409392645)) (node (lf 96218610196615) (lf 6715398552731947221016) (lf 9224471046013926146158) (lf 96218610196615)) (node (lf 499769) (lf 8855256906177794457646) (lf 499769) (lf 499769)) (node (lf 106390194915959185433296928) (lf 891801247240732698) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 112710479093899) (lf 3473761) (lf 1071946878649925652) (lf 112710479093899)) (node (lf 95119232770189) (lf 9298239960631389061144) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 8043708259921224646714) (lf 1679437) (lf 1679437)) (node (lf 62129856700463) (lf 108862456643654) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 46731190509573) (lf 6420169578360718196752) (lf 1098987168514752534) (lf 46731190509573)) (node (lf 16174686353) (lf 8043699236229295472668) (lf 16174686353) (lf 16174686353)) (node (lf 1089990970954113170) (lf 88519813898248) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 13872528070710125068344) (lf 9002704737087451774984) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 85837127663781805736280084) (lf 9298113855443775946768) (lf 891802894092255268) (lf 85837127663781805736280084)) (node (lf 67624193450027) (lf 7896134291938117009438) (lf 67624193450027) (lf 67624193450027)) (node (lf 67626072694811) (lf 1157516373229092878) (lf 67626072694811) (lf 67626072694811)) (node (lf 3227907) (lf 1098955282677153804) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1122313) (lf 3522871) (lf 7748380186566983991310) (lf 1122313)) (node (lf 26940786663433) (lf 8043591147639215128600) (lf 26940786663433) (lf 26940786663433)) (node (lf 2105521) (lf 9371873826633658515502) (lf 2105521) (lf 2105521)) (node (lf 1925351) (lf 891802896977936420) (lf 1925351) (lf 1925351))) (node (node (lf 43433863553039) (lf 3539313) (lf 1125993373518610452) (lf 43433863553039)) (node (lf 34637770743847) (lf 9150296715071022415900) (lf 34637770743847) (lf 34637770743847)) (node (lf 100949364644900102929432590) (lf 7896134315027861192776) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9372026984762097385646) (lf 141303619698804) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 48929945346069) (lf 7895918111459421437968) (lf 7748371185964799000602) (lf 48929945346069)) (node (lf 1482805) (lf 9150566931048665137180) (lf 1482805) (lf 1482805)) (node (lf 1098999269854716114) (lf 747686057956655112) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204578857147) (lf 9224119709167897591816) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 52228882915343) (lf 7379400274593406222360) (lf 9224137740059081523238) (lf 52228882915343)) (node (lf 12550758555) (lf 9372026940224896368670) (lf 12550758555) (lf 12550758555)) (node (lf 6241869909) (lf 1125988427059118094) (lf 6241869909) (lf 6241869909)) (node (lf 3293449) (lf 6272640659568023879692) (lf 3293449) (lf 3293449)))) (node (node (node (lf 110510650499207) (lf 3342663) (lf 9002956941965119864846) (lf 110510650499207)) (node (lf 12416524425) (lf 7600896311467144855576) (lf 12416524425) (lf 12416524425)) (node (lf 179226167279687) (lf 9371864822732938641460) (lf 179226167279687) (lf 179226167279687)) (node (lf 15503794345) (lf 1071947981584711718) (lf 15503794345) (lf 15503794345))) (node (node (lf 113810124955783) (lf 3244411) (lf 738675003700232214) (lf 113810124955783)) (node (lf 96218744414351) (lf 9371720694350722990108) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436465169) (lf 8855392031758801862734) (lf 5436465169) (lf 5436465169)) (node (lf 2007157) (lf 9224002615577585745928) (lf 2007157) (lf 2007157))) (node (node (lf 1270064576834273307) (lf 7600842263873569800208) (lf 765696606967513114) (lf 1270064576834273307)) (node (lf 65424767508503) (lf 9371702681051725103134) (lf 65424767508503) (lf 65424767508503)) (node (lf 999917878962176198) (lf 88520081440780) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 14020102025498824769596) (lf 9003083039456151584776) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 270367) (lf 7526983234382605828120) (lf 7748524317148222898218) (lf 270367)) (node (lf 12685107381) (lf 9150485872852442087464) (lf 12685107381) (lf 12685107381)) (node (lf 14832803997) (lf 115459526115348) (lf 14832803997) (lf 14832803997)) (node (lf 3227927) (lf 891789699952721932) (lf 3227927) (lf 3227927)))) (node (node (node (lf 10403045515) (lf 3359055) (lf 134148203397140) (lf 10403045515)) (node (lf 1053937981860438154) (lf 7896134288639582126104) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1477229061658451976) (lf 7896161326730020814902) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 16175161549) (lf 1157555957527330858) (lf 16175161549) (lf 16175161549))) (node (node (lf 82209907429036952849072140) (lf 5756068777307456864272) (lf 1125990074983677974) (lf 82209907429036952849072140)) (node (lf 3288719401) (lf 9297978754052024352796) (lf 3288719401) (lf 3288719401)) (node (lf 16174948497) (lf 9372081013107238862932) (lf 16174948497) (lf 16174948497)) (node (lf 1135043461982863572) (lf 1098953083653881864) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 8043492070650799079562) (lf 9297996761853464100880) (lf 1125984577426210842) (lf 8043492070650799079562)) (node (lf 3825541145) (lf 9371756724247253647390) (lf 3825541145) (lf 3825541145)) (node (lf 8120901657) (lf 1157540562351046668) (lf 8120901657) (lf 8120901657)) (node (lf 1153061709118554302) (lf 693631310173995020) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 10773132750418941878276) (lf 7600815246673852039192) (lf 9002956972751445442630) (lf 10773132750418941878276)) (node (lf 8523341879) (lf 9371729710346070769708) (lf 8523341879) (lf 8523341879)) (node (lf 14967070927) (lf 141298653020182) (lf 14967070927) (lf 14967070927)) (node (lf 3391773) (lf 891790796242714638) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 1106053) (lf 3408159) (lf 1125977980355641358) (lf 1106053)) (node (lf 98967590600869) (lf 9150341748868272947224) (lf 9224444002425929318470) (lf 98967590600869)) (node (lf 12819325103) (lf 8855364991469339918380) (lf 12819325103) (lf 12819325103)) (node (lf 14967038111) (lf 130852689133590) (lf 14967038111) (lf 14967038111))) (node (node (lf 24740957921293) (lf 3277139) (lf 765696601867108372) (lf 24740957921293)) (node (lf 26941055131661) (lf 9371873814539030609944) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564270279) (lf 8855401025763917086774) (lf 14564270279) (lf 14564270279)) (node (lf 16980517037) (lf 141298653642794) (lf 16980517037) (lf 16980517037))) (node (node (lf 7674638256168252850316) (lf 7379382255796850196496) (lf 1098969576328445974) (lf 7674638256168252850316)) (node (lf 3288670225) (lf 8855274910680699322396) (lf 3288670225) (lf 3288670225)) (node (lf 185823237144659) (lf 9372026971011221946454) (lf 185823237144659) (lf 185823237144659)) (node (lf 69827109511255) (lf 747672307484508168) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1286173) (lf 7600977371862391160848) (lf 9002758795676143108132) (lf 1286173)) (node (lf 12416639129) (lf 7527109338470707314718) (lf 12416639129) (lf 12416639129)) (node (lf 14564368585) (lf 88520082243596) (lf 14564368585) (lf 14564368585)) (node (lf 1056895) (lf 945832893064839180) (lf 1056895) (lf 1056895)))) (node (node (node (lf 1122437) (lf 3309867) (lf 9002704740385986658318) (lf 1122437)) (node (lf 127005875364007) (lf 7895990173451506008088) (lf 127005875364007) (lf 127005875364007)) (node (lf 1564849) (lf 8855274920576303972398) (lf 1564849) (lf 1564849)) (node (lf 1826977) (lf 1157555956453589018) (lf 1826977) (lf 1826977))) (node (node (lf 112710479093893) (lf 3244399) (lf 891803990382395412) (lf 112710479093893)) (node (lf 97318390243469) (lf 6346391615862070296604) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832738445) (lf 9298122885732774887482) (lf 14832738445) (lf 14832738445)) (node (lf 1648386740299874350) (lf 1098993768604794962) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 10182981059645553156100) (lf 7822122127965194256400) (lf 115456640434198) (lf 10182981059645553156100)) (node (lf 16308986037) (lf 8855364982673246896156) (lf 16308986037) (lf 16308986037)) (node (lf 12544308438262711230546) (lf 134151224172660) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2056315) (lf 7305649318299359805448) (lf 2056315) (lf 2056315))) (node (node (lf 121508719730843) (lf 9371927853336512643088) (lf 9003083054849314373668) (lf 121508719730843)) (node (lf 12685107355) (lf 9371873817837565493278) (lf 12685107355) (lf 12685107355)) (node (lf 138003676356819) (lf 1157533965415399438) (lf 138003676356819) (lf 138003676356819)) (node (lf 3318163) (lf 7305604284502109274124) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40133852209157) (lf 3408193) (lf 7305676343195658960910) (lf 40133852209157)) (node (lf 92919941079177) (lf 7379517368183718068248) (lf 92919941079177) (lf 92919941079177)) (node (lf 14295867525) (lf 9150548926545760272430) (lf 14295867525) (lf 14295867525)) (node (lf 1958119) (lf 1157555957124677668) (lf 1958119) (lf 1958119))) (node (node (lf 1216014783430770703) (lf 3342711) (lf 1126008766681628692) (lf 1216014783430770703)) (node (lf 34637770711055) (lf 7379454319987958022172) (lf 34637770711055) (lf 34637770711055)) (node (lf 131406606491791) (lf 9298239987019668127816) (lf 131406606491791) (lf 131406606491791)) (node (lf 13577380161132323012656) (lf 630578715964833800) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 118757994471560) (lf 7600815242275805528080) (lf 6272640667264605274138) (lf 118757994471560)) (node (lf 11363716799950966136852) (lf 9298275991627431346204) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 48934106488855) (lf 891801246032773128) (lf 48934106488855) (lf 48934106488855)) (node (lf 9372081034555501134010) (lf 765686711362863112) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 86441664369572614550798350) (lf 8043483061248158040088) (lf 9224263840848648126502) (lf 86441664369572614550798350)) (node (lf 1548349) (lf 9371729708147047514152) (lf 1548349) (lf 1548349)) (node (lf 8389369941) (lf 84671052595220) (lf 8389369941) (lf 8389369941)) (node (lf 3244303) (lf 747674511876603916) (lf 3244303) (lf 3244303)))) (node (node (node (lf 110512261177481) (lf 3490121) (lf 9224443971639603740686) (lf 110512261177481)) (node (lf 163830319906859) (lf 7600959361861928157208) (lf 163830319906859) (lf 163830319906859)) (node (lf 127007083520135) (lf 9372026952319524274228) (lf 127007083520135) (lf 127007083520135)) (node (lf 136355549855944) (lf 1125991177113255974) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 7600842263877932630150) (lf 3391869) (lf 1071941381091704854) (lf 7600842263877932630150)) (node (lf 105015105872015) (lf 9297942725255005323292) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436416017) (lf 9371909873022863589454) (lf 5436416017) (lf 5436416017)) (node (lf 66528305913909) (lf 7748272096877392019464) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 120407194837147) (lf 9297942718657935556624) (lf 891797396534116378) (lf 120407194837147)) (node (lf 93696104730989123407757334) (lf 8043555122140730982430) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122060220809414) (lf 1157509776025010188) (lf 122060220809414) (lf 122060220809414)) (node (lf 16980549821) (lf 1125974681821560840) (lf 16980549821) (lf 16980549821))) (node (node (lf 1319069) (lf 8855148807692109463576) (lf 8781596028473365381162) (lf 1319069)) (node (lf 12685058205) (lf 9371873823335123632168) (lf 12685058205) (lf 12685058205)) (node (lf 6376087639) (lf 10805493780) (lf 6376087639) (lf 6376087639)) (node (lf 3424537) (lf 9224317869750525509644) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204359) (lf 3326245) (lf 765690004797308942) (lf 1204359)) (node (lf 1368103) (lf 7379472332187444281368) (lf 9003083080138081812562) (lf 1368103)) (node (lf 12819292319) (lf 9298140892434703007788) (lf 12819292319) (lf 12819292319)) (node (lf 778333) (lf 17247944726) (lf 778333) (lf 778333))) (node (node (lf 42334217805837) (lf 3424597) (lf 1098962979258581012) (lf 42334217805837)) (node (lf 90671650296583557193433100) (lf 8043744270026546003992) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1777865) (lf 9372026953419035902006) (lf 1777865) (lf 1777865)) (node (lf 138554573144236) (lf 1157540566243360838) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 14161240211) (lf 7895891089861657165840) (lf 945849385739436054) (lf 14161240211)) (node (lf 11879702697) (lf 7600959364060951412764) (lf 11879702697) (lf 11879702697)) (node (lf 118211795902611) (lf 9372026973210245202010) (lf 118211795902611) (lf 118211795902611)) (node (lf 1684415537923154006) (lf 74774709714952) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 33537051025421) (lf 7896134284241535614992) (lf 7748398213060121411620) (lf 33537051025421)) (node (lf 16711622837) (lf 9150422816960100646942) (lf 16711622837) (lf 16711622837)) (node (lf 14564270233) (lf 141296773791758) (lf 14564270233) (lf 14564270233)) (node (lf 2105599) (lf 1125976880844013580) (lf 2105599) (lf 2105599)))) (node (node (node (lf 9597689991) (lf 3457325) (lf 7305649321597894688782) (lf 9597689991)) (node (lf 1035927981531660455) (lf 9297942723055982067736) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1548465) (lf 9371864819434403758126) (lf 1548465) (lf 1548465)) (node (lf 1810593) (lf 141297579900954) (lf 1810593) (lf 1810593))) (node (node (lf 7527046280383705464964) (lf 3342703) (lf 91267384262676) (lf 7527046280383705464964)) (node (lf 12684992677) (lf 6862900449926877265948) (lf 12684992677) (lf 12684992677)) (node (lf 5436465223) (lf 9298140900131284402234) (lf 5436465223) (lf 5436465223)) (node (lf 131407411798191) (lf 1126015366369067090) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 47832447049751) (lf 9297861653864642740240) (lf 1126030756914511894) (lf 47832447049751)) (node (lf 16308953235) (lf 8855392004271011168284) (lf 16308953235) (lf 16308953235)) (node (lf 12544308438262711230484) (lf 639585922534457352) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 69827243499579) (lf 9224110701968642834440) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 8117414157133615939724) (lf 9372080975723843518480) (lf 9224471005331995918372) (lf 8117414157133615939724)) (node (lf 138001394393243) (lf 8043744273325080887326) (lf 138001394393243) (lf 138001394393243)) (node (lf 1126021967399051474) (lf 1157540562485264398) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3449251) (lf 6125057699778824273932) (lf 3449251) (lf 3449251)))) (node (node (node (lf 40134926016521) (lf 3522881) (lf 765690009897746446) (lf 40134926016521)) (node (lf 12416524455) (lf 7896026202248525037592) (lf 12416524455) (lf 12416524455)) (node (lf 14228717700) (lf 9298239972726016966702) (lf 14228717700) (lf 14228717700)) (node (lf 16040911015) (lf 765703198936973345) (lf 16040911015) (lf 16040911015))) (node (node (lf 96216999387271) (lf 3449251) (lf 1126015363751493652) (lf 96216999387271)) (node (lf 91277957943850287122137102) (lf 8043537106642709839900) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1071978771065200782) (lf 9371873843126332932172) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 1974449) (lf 6124949611188743929864) (lf 1974449) (lf 1974449))) (node (node (lf 1269787) (lf 6420241635954756255760) (lf 9002758790178584969242) (lf 1269787)) (node (lf 12685058213) (lf 6641584558137745408030) (lf 12685058213) (lf 12685058213)) (node (lf 47834326425623) (lf 1071945231127920648) (lf 47834326425623) (lf 47834326425623)) (node (lf 2072701) (lf 9002902895471056437256) (lf 2072701) (lf 2072701))) (node (node (lf 122608365592731) (lf 6198817661073102192664) (lf 9224317884044176670758) (lf 122608365592731)) (node (lf 8389107771) (lf 9371765736944066543656) (lf 8389107771) (lf 8389107771)) (node (lf 8389369885) (lf 141298250317844) (lf 8389369885) (lf 8389369885)) (node (lf 3490065) (lf 8781415867995595816972) (lf 3490065) (lf 3490065)))) (node (node (node (lf 7379454313395251101828) (lf 3244363) (lf 84664140349460) (lf 7379454313395251101828)) (node (lf 96218878664843) (lf 8855337958876459368472) (lf 96218878664843) (lf 96218878664843)) (node (lf 963883583378350214) (lf 9371846809433940754486) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 136355549610152) (lf 891806193365336106) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 1187857) (lf 3506557) (lf 747687700647411734) (lf 1187857)) (node (lf 8781505959783715651750) (lf 8043591149838238384156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16174948559) (lf 9371927887421373104206) (lf 16174948559) (lf 16174948559)) (node (lf 136905641320629) (lf 74768267247624) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 120407060603019) (lf 7822239221555506102288) (lf 945840592062660634) (lf 120407060603019)) (node (lf 1515577) (lf 7600842271570151194654) (lf 1515577) (lf 1515577)) (node (lf 8120901719) (lf 1157516373094875148) (lf 8120901719) (lf 8120901719)) (node (lf 69827243728991) (lf 6272532573176966791180) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 29140078370853) (lf 6346436649659320827928) (lf 9003083058147849257002) (lf 29140078370853)) (node (lf 16980091037) (lf 9371927866530652176424) (lf 16980091037) (lf 16980091037)) (node (lf 6376054863) (lf 88521021014038) (lf 6376054863) (lf 6376054863)) (node (lf 3162395) (lf 1098955282812141580) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 872488965) (lf 3260711) (lf 1098956382188781582) (lf 872488965)) (node (lf 161631833489447) (lf 7895981166252251250712) (lf 9224471030620763357266) (lf 161631833489447)) (node (lf 17114325151) (lf 9371756733043346669614) (lf 17114325151) (lf 17114325151)) (node (lf 729169) (lf 1157516374034399258) (lf 729169) (lf 729169))) (node (node (lf 9887797121271134789636) (lf 3375457) (lf 765702099425329172) (lf 9887797121271134789636)) (node (lf 97318390292621) (lf 9371909843336049639448) (lf 97318390292621) (lf 97318390292621)) (node (lf 22146564172) (lf 8043699252721969889338) (lf 22146564172) (lf 22146564172)) (node (lf 1957999) (lf 1098987171535028294) (lf 1957999) (lf 1957999))) (node (node (lf 46731190542357) (lf 9371630615761105649680) (lf 1125993373518610454) (lf 46731190542357)) (node (lf 16174686381) (lf 9298059818845317169180) (lf 16174686381) (lf 16174686381)) (node (lf 981902380739747986) (lf 9372063014101892137072) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2039929) (lf 7305604282303086018568) (lf 2039929) (lf 2039929))) (node (node (lf 51129237020685) (lf 7896161305839299887120) (lf 7748524313849688014884) (lf 51129237020685)) (node (lf 1531963) (lf 7600977379558972555294) (lf 1531963) (lf 1531963)) (node (lf 67626206978075) (lf 1157509776159227918) (lf 67626206978075) (lf 67626206978075)) (node (lf 3162371) (lf 765688905285681164) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13355835527) (lf 3391797) (lf 738668412133474318) (lf 13355835527)) (node (lf 1384489) (lf 7600869289869380583448) (lf 1384489) (lf 1384489)) (node (lf 1515681) (lf 8855364992568851546158) (lf 1515681) (lf 1515681)) (node (lf 2105553) (lf 765702107411333156) (lf 2105553) (lf 2105553))) (node (node (lf 1171471) (lf 3457393) (lf 1071950177184858132) (lf 1171471)) (node (lf 1433647) (lf 7895918118056491204636) (lf 1433647) (lf 1433647)) (node (lf 5302181903) (lf 9298276008120105762874) (lf 5302181903) (lf 5302181903)) (node (lf 9372026984762366017710) (lf 141303217045614) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1252047979033116695) (lf 7526983229984559317008) (lf 6125057707475405668378) (lf 1252047979033116695)) (node (lf 133053122248850) (lf 8043744272225569259548) (lf 133053122248850) (lf 133053122248850)) (node (lf 16443416787) (lf 88519813021704) (lf 16443416787) (lf 16443416787)) (node (lf 140204713140467) (lf 8781397851398063046664) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 34636696870935) (lf 6420169582758764707864) (lf 8781415882289246978086) (lf 34636696870935)) (node (lf 105015911211163) (lf 9298140884738121613342) (lf 105015911211163) (lf 105015911211163)) (node (lf 1126020867820241050) (lf 1157559254183215118) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3383707) (lf 8781388846397831544844) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740205152083120300036) (lf 3227975) (lf 891790799464349710) (lf 9740205152083120300036)) (node (lf 12416524453) (lf 9297978751853001097240) (lf 12416524453) (lf 12416524453)) (node (lf 1468220762757857351) (lf 7896026217641687826484) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16175128745) (lf 1157533967026012198) (lf 16175128745) (lf 16175128745))) (node (node (lf 113811198713999) (lf 3187075) (lf 134148338384916) (lf 113811198713999)) (node (lf 97318524477583) (lf 7895981168451274506268) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436465229) (lf 9372062994310682837068) (lf 5436465229) (lf 5436465229)) (node (lf 16846315731) (lf 8781280757807751200776) (lf 16846315731) (lf 16846315731))) (node (node (lf 50031738740763) (lf 8043555114444149587984) (lf 7748398207562563272730) (lf 50031738740763)) (node (lf 1098981675520925860) (lf 7527028273677414498334) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 65426780905495) (lf 141296371941384) (lf 65426780905495) (lf 65426780905495)) (node (lf 14020102025499227619388) (lf 9002956938666584981512) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 8191210140627843104910) (lf 6715326495137909162008) (lf 1098969576463302694) (lf 8191210140627843104910)) (node (lf 4094009373) (lf 7822320299542938452008) (lf 4094009373) (lf 4094009373)) (node (lf 14832853149) (lf 93469293232148) (lf 14832853149) (lf 14832853149)) (node (lf 3326229) (lf 7748524300655548481548) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9597722763) (lf 3391821) (lf 108856348950548) (lf 9597722763)) (node (lf 129205167055019) (lf 7600977376260437671960) (lf 129205167055019) (lf 129205167055019)) (node (lf 1646665) (lf 9150512902146787754038) (lf 1646665) (lf 1646665)) (node (lf 16846282987) (lf 1157540564364312618) (lf 16846282987) (lf 16846282987))) (node (node (lf 44531361882121) (lf 3473791) (lf 1071946878649925654) (lf 44531361882121)) (node (lf 8781505959233624260750) (lf 7822239228152575868956) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027432081) (lf 9372081009808703979598) (lf 14027432081) (lf 14027432081)) (node (lf 139104933028021) (lf 891787497707831304) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 120409073901723) (lf 9371765723749927010320) (lf 9224443978236673507354) (lf 120409073901723)) (node (lf 8120639543) (lf 9371729702649489375262) (lf 8120639543) (lf 8120639543)) (node (lf 5973385241) (lf 891801246301208588) (lf 5973385241) (lf 5973385241)) (node (lf 115457138711701987074490430) (lf 9002650696090946486284) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 2751766533) (lf 6862945483724127797272) (lf 9224471008630530801706) (lf 2751766533)) (node (lf 8523341883) (lf 7527055302971760164908) (lf 8523341883) (lf 8523341883)) (node (lf 6375989279) (lf 141298384551958) (lf 6375989279) (lf 6375989279)) (node (lf 3293467) (lf 738668406630416398) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 2483134469) (lf 3522857) (lf 6125012664882062114830) (lf 2483134469)) (node (lf 100616656707719) (lf 6862972505321892069400) (lf 1126030756914577518) (lf 100616656707719)) (node (lf 466993) (lf 9150404811357684154414) (lf 466993) (lf 466993)) (node (lf 1827037) (lf 1157533966220705818) (lf 1827037) (lf 1827037))) (node (node (lf 112711552835723) (lf 3490145) (lf 1098968476816801812) (lf 112711552835723)) (node (lf 11611234469) (lf 9372026936926361485336) (lf 11611234469) (lf 11611234469)) (node (lf 1495245659191222284) (lf 9298086856935755857978) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 69826438094895) (lf 141300532691014) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 46732801187861) (lf 6641530507245635469328) (lf 108859570569238) (lf 46732801187861)) (node (lf 12550856885) (lf 9371864809538799108124) (lf 12550856885) (lf 12550856885)) (node (lf 1744981) (lf 88520082333708) (lf 1744981) (lf 1744981)) (node (lf 16712114393) (lf 693629117324804104) (lf 16712114393) (lf 16712114393))) (node (node (lf 85837127663781805736280076) (lf 9371900831738748370960) (lf 9224263839749136498724) (lf 85837127663781805736280076)) (node (lf 67623924883483) (lf 8043708244528061857822) (lf 67623924883483) (lf 67623924883483)) (node (lf 8255135771) (lf 765690004797399054) (lf 8255135771) (lf 8255135771)) (node (lf 3252619) (lf 76973732970508) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13745036271621) (lf 3359035) (lf 8781397854696597929998) (lf 13745036271621)) (node (lf 31338833174537) (lf 9150395792063801491480) (lf 31338833174537) (lf 31338833174537)) (node (lf 2105505) (lf 8855392014166615818286) (lf 2105505) (lf 2105505)) (node (lf 1990887) (lf 891802894830452772) (lf 1990887) (lf 1990887))) (node (node (lf 43433863667727) (lf 3211639) (lf 945864778902454292) (lf 43433863667727)) (node (lf 25841409253391) (lf 9297870667660967264284) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405666967751) (lf 8855365006862502707272) (lf 131405666967751) (lf 131405666967751)) (node (lf 9372022478413690945710) (lf 1126034058066739316) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 84628054252200188107210772) (lf 8043492064049366286352) (lf 8781388854094412939290) (lf 84628054252200188107210772)) (node (lf 64325255864341) (lf 9298140883638609985564) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 1157516372826439688) (lf 1761367) (lf 1761367)) (node (lf 140204578660539) (lf 7305676339897124077576) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 52231030431771) (lf 7526974227183351070744) (lf 7748524314949199642662) (lf 52231030431771)) (node (lf 16845856939) (lf 9372062969021915398174) (lf 16845856939) (lf 16845856939)) (node (lf 6241869901) (lf 1157562552718147598) (lf 6241869901) (lf 6241869901)) (node (lf 3178765) (lf 7305658327697637818380) (lf 3178765) (lf 3178765)))) (node (node (node (lf 92919001325703) (lf 3375433) (lf 945833994992893966) (lf 92919001325703)) (node (lf 6789194545579406164104) (lf 7896044216647034552344) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 179226167328839) (lf 9371873829932193398836) (lf 179226167328839) (lf 179226167328839)) (node (lf 16712081609) (lf 1157555957258895398) (lf 16712081609) (lf 16712081609))) (node (node (lf 113811198697607) (lf 3277179) (lf 747682203089190934) (lf 113811198697607)) (node (lf 131403384971431) (lf 7527055294175667142684) (lf 131403384971431) (lf 131403384971431)) (node (lf 5436448841) (lf 8043744299713359953998) (lf 5436448841) (lf 5436448841)) (node (lf 8389599349) (lf 639585915219591176) (lf 8389599349) (lf 8389599349))) (node (node (lf 1270064576834289691) (lf 7822203192758487072784) (lf 9224137733462011756570) (lf 1270064576834289691)) (node (lf 34638307581975) (lf 6420241643651337650206) (lf 34638307581975) (lf 34638307581975)) (node (lf 999917878962176198) (lf 76974471151628) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 16980599029) (lf 1071931486024613896) (lf 16980599029) (lf 16980599029))) (node (node (lf 270365) (lf 7600770210677578252312) (lf 8781541985277836836906) (lf 270365)) (node (lf 12685107373) (lf 9298059825442386935848) (lf 12685107373) (lf 12685107373)) (node (lf 16980353229) (lf 141301337702420) (lf 16980353229) (lf 16980353229)) (node (lf 3277079) (lf 9224263826554996965388) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11476787339) (lf 3457359) (lf 7919026196) (lf 11476787339)) (node (lf 1053944578930204810) (lf 8043708241229526974488) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 14027399367) (lf 8855392018564662329398) (lf 14027399367) (lf 14027399367)) (node (lf 16175161517) (lf 1098971778372239402) (lf 16175161517) (lf 16175161517))) (node (node (lf 82209907429036952849072136) (lf 5829855753602429288464) (lf 765703198936973334) (lf 82209907429036952849072136)) (node (lf 3288719377) (lf 9371765730346996776988) (lf 3288719377) (lf 3288719377)) (node (lf 1728595) (lf 8855419057754612645974) (lf 1728595) (lf 1728595)) (node (lf 1135043461982863540) (lf 74774709698568) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 8043618172539944263826) (lf 9371783738148436525072) (lf 6272640672762163413028) (lf 8043618172539944263826)) (node (lf 8120639529) (lf 7822239229252087496734) (lf 8120639529) (lf 8120639529)) (node (lf 14564384981) (lf 1071945231396356108) (lf 14564384981) (lf 14564384981)) (node (lf 1153061709118423230) (lf 738667307118788620) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 99517413531813) (lf 7822176175558769311768) (lf 945864781318471750) (lf 99517413531813)) (node (lf 4228243487) (lf 9371765739143089799212) (lf 4228243487) (lf 4228243487)) (node (lf 17114587355) (lf 108862456250390) (lf 17114587355) (lf 17114587355)) (node (lf 3440925) (lf 945833992576466958) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 1138821) (lf 3473695) (lf 693632409685639182) (lf 1138821)) (node (lf 94569275629700) (lf 9297915701458217795608) (lf 1098987168649347142) (lf 94569275629700)) (node (lf 12819325087) (lf 9371873825534146887724) (lf 12819325087) (lf 12819325087)) (node (lf 17114587343) (lf 141303216979990) (lf 17114587343) (lf 17114587343))) (node (node (lf 42333143965709) (lf 3293523) (lf 891797393312530452) (lf 42333143965709)) (node (lf 33538124898341) (lf 7896161310237346398232) (lf 33538124898341) (lf 33538124898341)) (node (lf 13490512009) (lf 9150548930943806783542) (lf 13490512009) (lf 13490512009)) (node (lf 16174915757) (lf 1125993376136511530) (lf 16174915757) (lf 16174915757))) (node (node (lf 7674638256168252850312) (lf 7526956208386795044880) (lf 91267384262678) (lf 7674638256168252850312)) (node (lf 7583703081) (lf 9150422815860589019164) (lf 7583703081) (lf 7583703081)) (node (lf 185823505580115) (lf 9372062999808240975958) (lf 185823505580115) (lf 185823505580115)) (node (lf 69827109511223) (lf 891787497707847688) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 15944730714125) (lf 7896125277042280857616) (lf 747687706016137252) (lf 15944730714125)) (node (lf 16711622839) (lf 7822257243650597011486) (lf 16711622839) (lf 16711622839)) (node (lf 16711885013) (lf 1125988426924900364) (lf 16711885013) (lf 16711885013)) (node (lf 1056893) (lf 1071933684510261260) (lf 1056893) (lf 1056893)))) (node (node (node (lf 11074117765) (lf 3326251) (lf 9224065669270903930894) (lf 11074117765)) (node (lf 127005338427527) (lf 8043564126041450856472) (lf 127005338427527) (lf 127005338427527)) (node (lf 1564833) (lf 9297996778346138517550) (lf 1564833) (lf 1564833)) (node (lf 1810649) (lf 1098966830100152346) (lf 1810649) (lf 1810649))) (node (node (lf 112711552966797) (lf 3260783) (lf 945847186716147732) (lf 112711552966797)) (node (lf 11879686309) (lf 6420178592157042720796) (lf 11879686309) (lf 11879686309)) (node (lf 1679501) (lf 9371909862027747311674) (lf 1679501) (lf 1679501)) (node (lf 132507192058063) (lf 1098993766457311314) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 30238650343447) (lf 7895909104260166680592) (lf 1126015363751493654) (lf 30238650343447)) (node (lf 16308936851) (lf 9371873816738053865500) (lf 16308936851) (lf 16308936851)) (node (lf 12544200349672429731860) (lf 725156514947497992) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 69827377979483) (lf 7748371176069194350600) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 846764701413228684) (lf 9298239956233342550032) (lf 1071946879187402788) (lf 846764701413228684)) (node (lf 16845873339) (lf 7896161313535881281566) (lf 16845873339) (lf 16845873339)) (node (lf 122610245066907) (lf 945833992576573454) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326211) (lf 7748326142271943819276) (lf 3326211) (lf 3326211)))) (node (node (node (lf 40134925950981) (lf 3440961) (lf 7748398200965493506062) (lf 40134925950981)) (node (lf 11342766245) (lf 7527091320773662916632) (lf 11342766245) (lf 11342766245)) (node (lf 14228750536) (lf 9298122879135705120814) (lf 14228750536) (lf 14228750536)) (node (lf 1892551) (lf 1157559255659610148) (lf 1892551) (lf 1892551))) (node (node (lf 87420906365067) (lf 3375481) (lf 1071972167417741332) (lf 87420906365067)) (node (lf 61027123585063) (lf 7600815248872875294748) (lf 61027123585063) (lf 61027123585063)) (node (lf 1071978771065200838) (lf 9372026963314640552008) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 1657395039200477232) (lf 630578716099051528) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 118759605141657) (lf 7895963147455695224848) (lf 7305658335394219212826) (lf 118759605141657)) (node (lf 93091568025198314593222676) (lf 9372080982320913285148) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65427317907539) (lf 1157533965012746248) (lf 65427317907539) (lf 65427317907539)) (node (lf 9372081034554964132026) (lf 9224137723566407106568) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 86441664369572614550765582) (lf 8855139800492854706200) (lf 8781596026274342125606) (lf 86441664369572614550765582)) (node (lf 4094124085) (lf 7379508369780556333096) (lf 4094124085) (lf 4094124085)) (node (lf 6241820701) (lf 141297579147284) (lf 6241820701) (lf 6241820701)) (node (lf 3293455) (lf 9224119711366920847372) (lf 3293455) (lf 3293455)))) (node (node (node (lf 110512261243017) (lf 3539273) (lf 1098956382323769358) (lf 110512261243017)) (node (lf 163831125213227) (lf 7822320290746845429784) (lf 163831125213227) (lf 163831125213227)) (node (lf 127008023109831) (lf 9372080995515052818484) (lf 127008023109831) (lf 127008023109831)) (node (lf 136355549855912) (lf 1157562554328760358) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 7600842271574581174410) (lf 3416479) (lf 1098962979258581014) (lf 7600842271574581174410)) (node (lf 131404458746023) (lf 9371729701549977747484) (lf 131404458746023) (lf 131404458746023)) (node (lf 7583965201) (lf 8855419053356566134862) (lf 7583965201) (lf 7583965201)) (node (lf 68727329169461) (lf 8781289765007005958152) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 102814874558611) (lf 7822230214356251344912) (lf 9224263834251578359834) (lf 102814874558611)) (node (lf 12416639143) (lf 9371720695450234617886) (lf 12416639143) (lf 12416639143)) (node (lf 1777753) (lf 738678858970333196) (lf 1777753) (lf 1777753)) (node (lf 9445872513900345000124) (lf 639588114242846732) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1319065) (lf 9150296712871999160344) (lf 9002956957358282653738) (lf 1319065)) (node (lf 16980091061) (lf 9298113868637915480104) (lf 16980091061) (lf 16980091061)) (node (lf 6376087631) (lf 17247944724) (lf 6376087631) (lf 6376087631)) (node (lf 3473689) (lf 9003083041655174840332) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1204363) (lf 3162407) (lf 891790796242731022) (lf 1204363)) (node (lf 30239724216359) (lf 7527046284777389129752) (lf 1071972167954841682) (lf 30239724216359)) (node (lf 17114325175) (lf 9371927868729675431980) (lf 17114325175) (lf 17114325175)) (node (lf 778321) (lf 137449758998550) (lf 778321) (lf 778321))) (node (node (lf 9887652997286160605188) (lf 3359067) (lf 84670314397716) (lf 9887652997286160605188)) (node (lf 11068316686594672508940) (lf 8855401009271242670104) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1646729) (lf 9372062982216054931510) (lf 1646729) (lf 1646729)) (node (lf 131957100478636) (lf 1071965573770756166) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 1728659) (lf 8043465042451602014224) (lf 1071950177184858134) (lf 1728659)) (node (lf 11879702673) (lf 7822320292945868685340) (lf 11879702673) (lf 11879702673)) (node (lf 133605361361107) (lf 9298276025712291807322) (lf 133605361361107) (lf 133605361361107)) (node (lf 1684415537923153974) (lf 6051225685288554807304) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 51129237069837) (lf 8043708236831480463376) (lf 8781415881189735350308) (lf 51129237069837)) (node (lf 12416524441) (lf 9297996769550045495326) (lf 12416524441) (lf 12416524441)) (node (lf 16711884953) (lf 88520215674894) (lf 16711884953) (lf 16711884953)) (node (lf 2105597) (lf 693631310174011404) (lf 2105597) (lf 2105597)))) (node (node (node (lf 11208302727) (lf 3506477) (lf 7748371179367729233934) (lf 11208302727)) (node (lf 1035923583082487942) (lf 9371729699350954491928) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1548449) (lf 7822347324439237607470) (lf 1548449) (lf 1548449)) (node (lf 1777873) (lf 1125988427864424474) (lf 1777873) (lf 1777873))) (node (node (lf 7527046286980976582794) (lf 3375473) (lf 1125991174495322132) (lf 7527046286980976582794)) (node (lf 11611185293) (lf 7526983236581629083676) (lf 11611185293) (lf 11611185293)) (node (lf 5436465167) (lf 9371927876426256826426) (lf 5436465167) (lf 5436465167)) (node (lf 131407143362735) (lf 1157562557281550418) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 1252030385236410391) (lf 9371648630159615164432) (lf 134148338384918) (lf 1252030385236410391)) (node (lf 16308986003) (lf 9150539909450900865052) (lf 16308986003) (lf 16308986003)) (node (lf 14564368595) (lf 1157503178686709768) (lf 14564368595) (lf 14564368595)) (node (lf 1702429936701104218) (lf 6272640657369000624136) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 990895282853224588) (lf 5829873772398985314328) (lf 1125990074984349732) (lf 990895282853224588)) (node (lf 12819325099) (lf 9371909846634584522782) (lf 12819325099) (lf 12819325099)) (node (lf 999920078253867162) (lf 1071945231530573838) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3482023) (lf 6272631652368769122316) (lf 3482023) (lf 3482023)))) (node (node (node (lf 40134926082057) (lf 3547567) (lf 7748524301755060109326) (lf 40134926082057)) (node (lf 11342766217) (lf 8043600154838469885976) (lf 11342766217) (lf 11342766217)) (node (lf 14228750468) (lf 9372026949020989390894) (lf 14228750468) (lf 14228750468)) (node (lf 15503777959) (lf 765703206922960934) (lf 15503777959) (lf 15503777959))) (node (node (lf 113809185431687) (lf 3473785) (lf 1099009158747635732) (lf 113809185431687)) (node (lf 97318524510375) (lf 9297915703657241051164) (lf 97318524510375) (lf 97318524510375)) (node (lf 8781650092566125265038) (lf 8855419052257054507084) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846332147) (lf 6272523563778688778248) (lf 16846332147) (lf 16846332147))) (node (node (lf 32437673631771) (lf 7600833256674315042832) (lf 747682208457998362) (lf 32437673631771)) (node (lf 16443220149) (lf 6715371534432717832222) (lf 16443220149) (lf 16443220149)) (node (lf 65426781003799) (lf 1157555955245629448) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727732084797) (lf 891787500929466376) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 855771900802187406) (lf 6346391613663047041048) (lf 9003083055948826001446) (lf 855771900802187406)) (node (lf 4094074925) (lf 7527109343968265453608) (lf 4094074925) (lf 4094074925)) (node (lf 14832853205) (lf 91270269943828) (lf 14832853205) (lf 14832853205)) (node (lf 3522833) (lf 9002776796880513089548) (lf 3522833) (lf 3522833)))) (node (node (node (lf 7379454317793297612932) (lf 3260747) (lf 90162369576980) (lf 7379454317793297612932)) (node (lf 102815948431499) (lf 9150485864056349065240) (lf 102815948431499) (lf 102815948431499)) (node (lf 1035941177416278150) (lf 9371864823832450269238) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1958123) (lf 1157533967294447658) (lf 1958123) (lf 1958123))) (node (node (lf 9346855575561) (lf 3539325) (lf 765702099425329174) (lf 9346855575561)) (node (lf 8781442908838841073806) (lf 9150395794262824747036) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027448465) (lf 9298239990318203011150) (lf 14027448465) (lf 14027448465)) (node (lf 139104664576213) (lf 738665108095533064) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 120409073885339) (lf 7896026197850478526480) (lf 9224317877447106904090) (lf 120409073885339)) (node (lf 3825655861) (lf 7822203200455068467230) (lf 3825655861) (lf 3825655861)) (node (lf 5973401625) (lf 765688905285771276) (lf 5973401625) (lf 5973401625)) (node (lf 69827243728959) (lf 7305550241306580729868) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 24741763391493) (lf 6420223625954293252120) (lf 1071950177722286122) (lf 24741763391493)) (node (lf 1564735) (lf 9298239969427482083368) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 90170758299670) (lf 8523604055) (lf 8523604055)) (node (lf 3195163) (lf 9224470992137856385036) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1409359877) (lf 3309863) (lf 78073244598286) (lf 1409359877)) (node (lf 161631833538599) (lf 9371720692151699734552) (lf 1126015363751788626) (lf 161631833538599)) (node (lf 9371806279240076607646) (lf 7600878309163263246382) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1056849) (lf 765700457674129434) (lf 1056849) (lf 1056849))) (node (node (lf 81000834017453136398098436) (lf 3408225) (lf 891802890870751252) (lf 81000834017453136398098436)) (node (lf 11879686315) (lf 9298140881439586730008) (lf 11879686315) (lf 11879686315)) (node (lf 22146662476) (lf 9371864826031473524794) (lf 22146662476) (lf 22146662476)) (node (lf 69826572574799) (lf 1098987169387544646) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 46732801155093) (lf 5829873768000938803216) (lf 945864778902454294) (lf 46732801155093)) (node (lf 11879653521) (lf 7600977378459460927516) (lf 11879653521) (lf 11879653521)) (node (lf 1089988771796639890) (lf 9372081028500401651824) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 113643749955258445950812216) (lf 7748326140072920563720) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 85835946946058649289785356) (lf 8043735258429244735504) (lf 8781541981979301953572) (lf 85835946946058649289785356)) (node (lf 67624059232299) (lf 8043699237328807100446) (lf 67624059232299) (lf 67624059232299)) (node (lf 8255135827) (lf 738678859104550926) (lf 8255135827) (lf 8255135827)) (node (lf 3195139) (lf 891789696731103244) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13356032135) (lf 3424565) (lf 9224110705267177717774) (lf 13356032135)) (node (lf 31338833174565) (lf 7822230218754297856024) (lf 31338833174565) (lf 31338833174565)) (node (lf 2105529) (lf 9150512897748741242926) (lf 2105529) (lf 2105529)) (node (lf 1712289) (lf 1157518573728776228) (lf 1712289) (lf 1712289))) (node (node (lf 25840603766799) (lf 3482023) (lf 1098971775351734292) (lf 25840603766799)) (node (lf 26941189349415) (lf 8043492070646436053020) (lf 26941189349415) (lf 26941189349415)) (node (lf 7449731087) (lf 9372062984415078187066) (lf 7449731087) (lf 7449731087)) (node (lf 8855513644349823500462) (lf 1157562559160598638) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13745439023113) (lf 7600770206279531741200) (lf 6272631660065350516762) (lf 13745439023113)) (node (lf 133053390684306) (lf 8855401011470265925660) (lf 133053390684306) (lf 133053390684306)) (node (lf 16443449557) (lf 141296371154952) (lf 16443449557) (lf 16443449557)) (node (lf 139105067229371) (lf 9002758780282980319240) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 52228882915351) (lf 6715317487938654404632) (lf 9002776811174164250662) (lf 52228882915351)) (node (lf 138001528610987) (lf 9371927861033094037534) (lf 138001528610987) (lf 138001528610987)) (node (lf 1126021967331868826) (lf 88520216461326) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3178761) (lf 738667312621846540) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9740205152083657170948) (lf 3260743) (lf 9224263827654508593166) (lf 9740205152083657170948)) (node (lf 11342749833) (lf 9371765728147973521432) (lf 11342749833) (lf 11342749833)) (node (lf 1468220762757857351) (lf 9371765743541136310324) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16711999689) (lf 945847192018108454) (lf 16711999689) (lf 16711999689))) (node (node (lf 113810124955787) (lf 3195259) (lf 1126034055449444372) (lf 113810124955787)) (node (lf 131403519221927) (lf 8043555121041219354652) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436465225) (lf 9372081008709192351820) (lf 5436465225) (lf 5436465225)) (node (lf 2056435) (lf 9002641686692668473352) (lf 2056435) (lf 2056435))) (node (node (lf 1270046982769180699) (lf 9371720687753653223440) (lf 8781415875692177211418) (lf 1270046982769180699)) (node (lf 1499191) (lf 7895963155152276619294) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 1125988426656464904) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792889672658288700) (lf 945830696458010632) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 999903581619609742) (lf 6862900447727854010392) (lf 9224471006431507546150) (lf 999903581619609742)) (node (lf 8389107757) (lf 7896107275837910876200) (lf 8389107757) (lf 8389107757)) (node (lf 14832804045) (lf 141298653020180) (lf 14832804045) (lf 14832804045)) (node (lf 3162391) (lf 8781541968785162420236) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10403029131) (lf 3457357) (lf 115454224023572) (lf 10403029131)) (node (lf 837765199746654346) (lf 9371864807339775852568) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1477229061658452038) (lf 9298086854736732602422) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 16040943787) (lf 1071950177184858145) (lf 16040943787) (lf 16040943787))) (node (node (lf 82208726765350394861289480) (lf 3506559) (lf 1098968476816801814) (lf 82208726765350394861289480)) (node (lf 1450033) (lf 7896026204447548293148) (lf 1450033) (lf 1450033)) (node (lf 16174948553) (lf 9298239993616737894484) (lf 16174948553) (lf 16174948553)) (node (lf 136905641074869) (lf 945830694041583624) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 120409073868939) (lf 7600896307069098344464) (lf 1098962979393536026) (lf 120409073868939)) (node (lf 3825639449) (lf 6862999530218191224862) (lf 3825639449) (lf 3825639449)) (node (lf 8120901705) (lf 1157533965281181708) (lf 8120901705) (lf 8120901705)) (node (lf 140204578693311) (lf 639588120819515404) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 3020201989) (lf 7379454317788934766616) (lf 1125993373519233066) (lf 3020201989)) (node (lf 4228309039) (lf 7600842279266732589100) (lf 4228309039) (lf 4228309039)) (node (lf 8523603999) (lf 93461307203606) (lf 8523603999) (lf 8523603999)) (node (lf 3326235) (lf 747675606019375118) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 2483200005) (lf 3195179) (lf 7305604285601620901902) (lf 2483200005)) (node (lf 127005875314855) (lf 7379481339386699038744) (lf 1126034055449460852) (lf 127005875314855)) (node (lf 96718788214909369626001440) (lf 9371765740242601426990) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827033) (lf 945844442769276954) (lf 1827033) (lf 1827033))) (node (node (lf 95118293082253) (lf 3514795) (lf 90167872618516) (lf 95118293082253)) (node (lf 103915460059277) (lf 9372062965723380514840) (lf 103915460059277) (lf 103915460059277)) (node (lf 1712333) (lf 9371873833230728282170) (lf 1712333) (lf 1712333)) (node (lf 1648386740367253582) (lf 1157562556476244038) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 10182836931263069331460) (lf 6862891436130552741904) (lf 1126008766681628694) (lf 10182836931263069331460)) (node (lf 12282405011) (lf 7822347314543632957468) (lf 12282405011) (lf 12282405011)) (node (lf 48933972369429) (lf 88521021857818) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712114361) (lf 9224065665972369047560) (lf 16712114361) (lf 16712114361))) (node (node (lf 85837127663781805736230924) (lf 8043744265628499492880) (lf 8781596025174830497828) (lf 85837127663781805736230924)) (node (lf 11585104751533025091626) (lf 8855364983772758523934) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 104576584825608357357961242) (lf 765700456868823054) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260675) (lf 1125976880844029964) (lf 3260675) (lf 3260675)))) (node (node (node (lf 22541129293829) (lf 3473723) (lf 9002758783581515202574) (lf 22541129293829)) (node (lf 10920724719606218145800) (lf 9297969744653746339864) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 9445588753034933305504) (lf 9298113871936450363438) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1990891) (lf 1157533966891794468) (lf 1990891) (lf 1990891))) (node (node (lf 1216014782356914191) (lf 3252619) (lf 1071965570347876372) (lf 1216014782356914191)) (node (lf 61026049810471) (lf 9371657643955939688476) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912858267791) (lf 9298086864632337252424) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974385) (lf 1157562559563251828) (lf 1974385) (lf 1974385))) (node (node (lf 84628054252200188107210760) (lf 9371657637358869921808) (lf 9002749782979330211866) (lf 84628054252200188107210760)) (node (lf 64325524299797) (lf 9371927859933582409756) (lf 64325524299797) (lf 64325524299797)) (node (lf 48934106587207) (lf 765686706262515720) (lf 48934106587207) (lf 48934106587207)) (node (lf 138005018534075) (lf 7748398197666958622728) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 34636696838159) (lf 7600761203478323494936) (lf 8781541983078813581350) (lf 34636696838159)) (node (lf 16845856923) (lf 9372080983420424912926) (lf 16845856923) (lf 16845856923)) (node (lf 8389369947) (lf 10804707348) (lf 8389369947) (lf 8389369947)) (node (lf 3244301) (lf 7748380185467472363532) (lf 3244301) (lf 3244301)))) (node (node (node (lf 110512261111943) (lf 3408201) (lf 9224317870850037137422) (lf 110512261111943)) (node (lf 1400875) (lf 8043618169236979400728) (lf 1400875) (lf 1400875)) (node (lf 118211393167559) (lf 9298113875234985246772) (lf 118211393167559) (lf 118211393167559)) (node (lf 16712081577) (lf 1098969579348983846) (lf 16712081577) (lf 16712081577))) (node (node (lf 113811198828687) (lf 3309947) (lf 765696601867108374) (lf 113811198828687)) (node (lf 105015105904783) (lf 7600842270470639566876) (lf 105015105904783) (lf 105015105904783)) (node (lf 7583965261) (lf 8855401038958056620110) (lf 7583965261) (lf 7583965261)) (node (lf 68727597867093) (lf 6051171642093026263048) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 87421711769747) (lf 7895990169053459496976) (lf 7748524308352129875994) (lf 87421711769747)) (node (lf 65425170161687) (lf 6862963501421172195358) (lf 65425170161687) (lf 65425170161687)) (node (lf 122060287959250) (lf 141296639574028) (lf 122060287959250) (lf 122060287959250)) (node (lf 139105067245789) (lf 9224443968341068857352) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 270361) (lf 7822131139562495524888) (lf 9002902914162754109482) (lf 270361)) (node (lf 12685107357) (lf 7896134297435675148328) (lf 12685107357) (lf 12685107357)) (node (lf 14832738461) (lf 130852689133588) (lf 14832738461) (lf 14832738461)) (node (lf 3293463) (lf 8781596011980690964492) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11476885643) (lf 3162451) (lf 137447140933652) (lf 11476885643)) (node (lf 1053944579064422538) (lf 8855364980474223640600) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 14564270279) (lf 9298113876334496874550) (lf 14564270279) (lf 14564270279)) (node (lf 16980467917) (lf 1157559256062263338) (lf 16980467917) (lf 16980467917))) (node (node (lf 82209907429036952849055752) (lf 6346364587667236257808) (lf 891803990382395414) (lf 82209907429036952849055752)) (node (lf 7583703087) (lf 7527109337371195686940) (lf 7583703087) (lf 7583703087)) (node (lf 50033618231379) (lf 9298140915524447191126) (lf 50033618231379) (lf 50033618231379)) (node (lf 1117027414004367540) (lf 1125974681820758024) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 8043618172539944263818) (lf 7822320286348798918672) (lf 7305658340891777351716) (lf 8043618172539944263818)) (node (lf 8120639513) (lf 7896026205547059920926) (lf 8120639513) (lf 8120639513)) (node (lf 14564384969) (lf 1157555955514064908) (lf 14564384969) (lf 14564384969)) (node (lf 9445881521099197104318) (lf 747674506507747340) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 99517145063557) (lf 7895963151853741735960) (lf 9224317901636362715206) (lf 99517145063557)) (node (lf 8523341871) (lf 8043618180232095678508) (lf 8523341871) (lf 8523341871)) (node (lf 14967070879) (lf 141300532297750) (lf 14967070879) (lf 14967070879)) (node (lf 3473693) (lf 1071934784021889038) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 1204357) (lf 3490079) (lf 738668406630432782) (lf 1204357)) (node (lf 98967322140804) (lf 9371702677753190219800) (lf 9224471024023693590598) (lf 98967322140804)) (node (lf 17114325179) (lf 8043744281021662281772) (lf 17114325179) (lf 17114325179)) (node (lf 14966972575) (lf 134151224066070) (lf 14966972575) (lf 14966972575))) (node (node (lf 42334217707533) (lf 3342675) (lf 945840589646282772) (lf 42334217707533)) (node (lf 24741897609229) (lf 9150539907251877609496) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712329) (lf 9298122883533751631926) (lf 1712329) (lf 1712329)) (node (lf 16980222125) (lf 1157562554597195818) (lf 16980222125) (lf 16980222125))) (node (node (lf 7674638256168252833928) (lf 7600743184681767469072) (lf 1125991174495322134) (lf 7674638256168252833928)) (node (lf 7583703057) (lf 9297996768450533867548) (lf 7583703057) (lf 7583703057)) (node (lf 185823505596499) (lf 9372081014206750490710) (lf 185823505596499) (lf 185823505596499)) (node (lf 66528440148023) (lf 945830694041600008) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 33537051025429) (lf 9371864802941729341456) (lf 9224119724561060380708) (lf 33537051025429)) (node (lf 12416622761) (lf 8043618172535514284062) (lf 12416622761) (lf 12416622761)) (node (lf 14564368537) (lf 1157562552583929868) (lf 14564368537) (lf 14564368537)) (node (lf 1056889) (lf 1098955282677137420) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1155205) (lf 3391789) (lf 6125057700878335901710) (lf 1155205)) (node (lf 127005875298439) (lf 8855220865286147522584) (lf 127005875298439) (lf 127005875298439)) (node (lf 2105535) (lf 9371783754641110941742) (lf 2105535) (lf 2105535)) (node (lf 1810641) (lf 1157559254988521498) (lf 1810641) (lf 1810641))) (node (node (lf 6346382602072256233604) (lf 3285391) (lf 1071947978161569812) (lf 6346382602072256233604)) (node (lf 11879686285) (lf 6641539521041959993372) (lf 11879686285) (lf 11879686285)) (node (lf 14832738445) (lf 8855419042361449857082) (lf 14832738445) (lf 14832738445)) (node (lf 132507192058031) (lf 115459526410322) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 47830836387863) (lf 8043483056850111528976) (lf 1099009158747635734) (lf 47830836387863)) (node (lf 12550856851) (lf 7896161312436369653788) (lf 12550856851) (lf 12550856851)) (node (lf 102762974726248130400632852) (lf 1157502079175065608) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69827377979451) (lf 8781388844198808289288) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 990879889489084556) (lf 9372026932528314974224) (lf 9224443983734231646244) (lf 990879889489084556)) (node (lf 103916399583387) (lf 8855392005370522796062) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003676356763) (lf 945844441963970574) (lf 138003676356763) (lf 138003676356763)) (node (lf 3350935) (lf 693631316348059660) (lf 3350935) (lf 3350935)))) (node (node (node (lf 22541666230281) (lf 3473729) (lf 8781415869095107444750) (lf 22541666230281)) (node (lf 97318121824393) (lf 7600878297068635340824) (lf 97318121824393) (lf 97318121824393)) (node (lf 116561924391044) (lf 9371909855430677545006) (lf 116561924391044) (lf 116561924391044)) (node (lf 1892519) (lf 90170758971428) (lf 1892519) (lf 1892519))) (node (node (lf 96216999387275) (lf 3408249) (lf 1098993765584617492) (lf 96216999387275)) (node (lf 61026049777679) (lf 7822176177757792567324) (lf 61026049777679) (lf 61026049777679)) (node (lf 999913480378695822) (lf 9372081006510169096264) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 1974511) (lf 5682227753418909384712) (lf 1974511) (lf 1974511))) (node (node (lf 972878685320454280) (lf 9297915697060171284496) (lf 7748380193164053757978) (lf 972878685320454280)) (node (lf 12416622757) (lf 6346436652957855711262) (lf 12416622757) (lf 12416622757)) (node (lf 52232641470487) (lf 945844441561317384) (lf 52232641470487) (lf 52232641470487)) (node (lf 9298289549712696230074) (lf 7748524298456525225992) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 105014032031887) (lf 9297861658262689251352) (lf 9002956955159259398182) (lf 105014032031887)) (node (lf 4094124077) (lf 7379517376979811090472) (lf 4094124077) (lf 4094124077)) (node (lf 8389369933) (lf 90170758299668) (lf 8389369933) (lf 8389369933)) (node (lf 3440913) (lf 7305676342096147333132) (lf 3440913) (lf 3440913)))) (node (node (node (lf 6198790635083801870468) (lf 3162443) (lf 9224470993237368012814) (lf 6198790635083801870468)) (node (lf 163831125229611) (lf 7896107267041817853976) (lf 163831125229611) (lf 163831125229611)) (node (lf 118211393151111) (lf 8043618185729653817398) (lf 118211393151111) (lf 118211393151111)) (node (lf 131956832010408) (lf 891806189405683745) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 7600842271574581174406) (lf 3441021) (lf 84670314397718) (lf 7600842271574581174406)) (node (lf 131403384938639) (lf 6862999529118679597084) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448525) (lf 9150566958536455831630) (lf 14027448525) (lf 14027448525)) (node (lf 7852433461) (lf 9002650693891923230728) (lf 7852433461) (lf 7852433461))) (node (node (lf 120407060603027) (lf 8043591143241168617488) (lf 8781596019677272358938) (lf 120407060603027)) (node (lf 12819292327) (lf 7379481342685233922078) (lf 12819292327) (lf 12819292327)) (node (lf 5973401685) (lf 1157515273583230988) (lf 5973401685) (lf 5973401685)) (node (lf 2089087) (lf 6051171644292049518604) (lf 2089087) (lf 2089087))) (node (node (lf 1319057) (lf 9297870665461944008728) (lf 945849388155682858) (lf 1319057)) (node (lf 12684992669) (lf 8855401018067335692328) (lf 12684992669) (lf 12684992669)) (node (lf 8523604059) (lf 137449758998548) (lf 8523604059) (lf 8523604059)) (node (lf 3490073) (lf 1071933685047869452) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 80273610948740) (lf 3211559) (lf 945833992576483342) (lf 80273610948740)) (node (lf 1324087980348211239) (lf 7600833261072361553944) (lf 9224444009022999085138) (lf 1324087980348211239)) (node (lf 12819226783) (lf 9372026947921477763116) (lf 12819226783) (lf 12819226783)) (node (lf 761937) (lf 738678859909857306) (lf 761937) (lf 761937))) (node (node (lf 9887797112474236461060) (lf 3473755) (lf 1125984577425457172) (lf 9887797112474236461060)) (node (lf 11068316686594672459788) (lf 9150548914451132366872) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 6107553869) (lf 9372080996614564446262) (lf 6107553869) (lf 6107553869)) (node (lf 138554170245292) (lf 1157555959406379078) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 15944596496389) (lf 8855121781696298680336) (lf 1098971775351734294) (lf 15944596496389)) (node (lf 11879686313) (lf 7896107269240841109532) (lf 11879686313) (lf 11879686313)) (node (lf 133605361377491) (lf 9372063002007264231514) (lf 133605361377491) (lf 133605361377491)) (node (lf 1684412239320891446) (lf 6125012661583527231496) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 51131384569883) (lf 9298086833846011674640) (lf 765702104525652004) (lf 51131384569883)) (node (lf 16711622825) (lf 9371783745845017919518) (lf 16711622825) (lf 16711622825)) (node (lf 1794139) (lf 141296773808142) (lf 1794139) (lf 1794139)) (node (lf 2105593) (lf 738667307118805004) (lf 2105593) (lf 2105593)))) (node (node (node (lf 13355786375) (lf 3457327) (lf 8781388847497343172622) (lf 13355786375)) (node (lf 1035927981128999046) (lf 6715425574329711493144) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 2105533) (lf 7896134300734210031662) (lf 2105533) (lf 2105533)) (node (lf 2105561) (lf 1157562553523453978) (lf 2105561) (lf 2105561))) (node (node (lf 7527046286980775231620) (lf 3408241) (lf 891806189405683732) (lf 7527046286980775231620)) (node (lf 12684992653) (lf 7600770212876601507868) (lf 12684992653) (lf 12684992653)) (node (lf 6375989319) (lf 9298239979323086733370) (lf 6375989319) (lf 6375989319)) (node (lf 140203773255855) (lf 1099009161767583854) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1252047977422454807) (lf 6346391609265000529936) (lf 1126034055449444374) (lf 1252047977422454807)) (node (lf 102266796671122) (lf 9298113862040845713436) (lf 102266796671122) (lf 102266796671122)) (node (lf 134704738771155) (lf 88519813005320) (lf 134704738771155) (lf 134704738771155)) (node (lf 1702428837122097210) (lf 7305658325498614562824) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1302559) (lf 6198808653873847435288) (lf 7305676356389798494246) (lf 1302559)) (node (lf 12819325083) (lf 8855419026968287068190) (lf 12819325083) (lf 12819325083)) (node (lf 9224371956933029675162) (lf 1157555955648282638) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3514795) (lf 7305649320498383061004) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740061028098951421956) (lf 3162439) (lf 8781541969884674048014) (lf 9740061028098951421956)) (node (lf 11879653541) (lf 8855256894083166552088) (lf 11879653541) (lf 11879653541)) (node (lf 1630279) (lf 9372062977818008420398) (lf 1630279) (lf 1630279)) (node (lf 16712081639) (lf 1157518573862993958) (lf 16712081639) (lf 16712081639))) (node (node (lf 96217938927759) (lf 3506553) (lf 130849803452436) (lf 96217938927759)) (node (lf 97318524510351) (lf 6862963500321660567580) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071978770998018190) (lf 9371927886321861476428) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16443662547) (lf 7305541231908302716936) (lf 16443662547) (lf 16443662547))) (node (node (lf 50029859676187) (lf 7822194185559232315408) (lf 9224119719063502241818) (lf 50029859676187)) (node (lf 16443154597) (lf 6862945487022662680606) (lf 16443154597) (lf 16443154597)) (node (lf 65427317907527) (lf 1157559253780561928) (lf 65427317907527) (lf 65427317907527)) (node (lf 68727329235005) (lf 9224263824355973709832) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 999887088878043278) (lf 6420178589958019465240) (lf 1071947978699030566) (lf 999887088878043278)) (node (lf 4094074909) (lf 8043618178033072422952) (lf 4094074909) (lf 4094074909)) (node (lf 14832853197) (lf 141298384551956) (lf 14832853197) (lf 14832853197)) (node (lf 3178773) (lf 765688910386118668) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7379454317793767399558) (lf 3293515) (lf 91262015422484) (lf 7379454317793767399558)) (node (lf 129205167038635) (lf 9298059816646293913624) (lf 129205167038635) (lf 129205167038635)) (node (lf 1035945575462789254) (lf 7896134305132256542774) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 2056427) (lf 945849385739436065) (lf 2056427) (lf 2056427))) (node (node (lf 26939175854089) (lf 3359103) (lf 891802890870751254) (lf 26939175854089)) (node (lf 8781505959783715651726) (lf 9297969746852769595420) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027432137) (lf 9372026966613175435342) (lf 14027432137) (lf 14027432137)) (node (lf 134706483601589) (lf 747672307484491784) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 102815008776339) (lf 8043600150440423374864) (lf 9003083049351756234778) (lf 102815008776339)) (node (lf 3825655849) (lf 8043564129339985739806) (lf 3825655849) (lf 3825655849)) (node (lf 5973385289) (lf 765700456734605324) (lf 5973385289) (lf 5973385289)) (node (lf 115457138711704186634616894) (lf 7748272099076415275020) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 3020234789) (lf 6641584554839210524696) (lf 9224443987032766529578) (lf 3020234789)) (node (lf 4228341815) (lf 9372026945722454507560) (lf 4228341815) (lf 4228341815)) (node (lf 6376054815) (lf 141298250317846) (lf 6376054815) (lf 6376054815)) (node (lf 3244315) (lf 78066802130958) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 2483101701) (lf 3326247) (lf 1125977980355657742) (lf 2483101701)) (node (lf 100617059377319) (lf 6641611576436974796824) (lf 1099009158881902702) (lf 100617059377319)) (node (lf 516145) (lf 7896026214343152943150) (lf 516145) (lf 516145)) (node (lf 663585) (lf 1157518573057687578) (lf 663585) (lf 663585))) (node (node (lf 95117487743115) (lf 3440993) (lf 945846087204503572) (lf 95117487743115)) (node (lf 103915460059301) (lf 9371927857734559154200) (lf 103915460059301) (lf 103915460059301)) (node (lf 22146662478) (lf 7896134307331279798330) (lf 22146662478) (lf 22146662478)) (node (lf 69826572574767) (lf 1157559257941311558) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 29139004465157) (lf 6198808649475800924176) (lf 1071965570347876374) (lf 29139004465157)) (node (lf 16174686377) (lf 7896125283639350624284) (lf 16174686377) (lf 16174686377)) (node (lf 1089990970819895442) (lf 9372081032898448162936) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 13872528070710259286072) (lf 8781343808202534502408) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 85837127537679366701088780) (lf 8855391997673941401616) (lf 9002902910864219226148) (lf 85837127537679366701088780)) (node (lf 67624059232283) (lf 7822347315643144585246) (lf 67624059232283) (lf 67624059232283)) (node (lf 6107586587) (lf 747686058359308302) (lf 6107586587) (lf 6107586587)) (node (lf 3219847) (lf 945832893064855564) (lf 3219847) (lf 3219847)))) (node (node (node (lf 891803995215036551) (lf 3359031) (lf 7305658328797149446158) (lf 891803995215036551)) (node (lf 22542605918217) (lf 7896017195049270280216) (lf 22542605918217) (lf 22542605918217)) (node (lf 1450145) (lf 9298086850338686091310) (lf 1450145) (lf 1450145)) (node (lf 9445732885817342951584) (lf 891802890870751265) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 43432789811215) (lf 3506545) (lf 93466407550996) (lf 43432789811215)) (node (lf 61026184060967) (lf 8855148809891132719132) (lf 61026184060967) (lf 61026184060967)) (node (lf 61028197523471) (lf 9372080998813587701818) (lf 61028197523471) (lf 61028197523471)) (node (lf 9372026984762365821102) (lf 134151224082548) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 31337759301653) (lf 7822131135164449013776) (lf 7305649328194964455450) (lf 31337759301653)) (node (lf 133053390700690) (lf 8855419025868775440412) (lf 133053390700690) (lf 133053390700690)) (node (lf 16443482325) (lf 725164211529007112) (lf 16443482325) (lf 16443482325)) (node (lf 139105067032763) (lf 747672312853348360) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 34636696870927) (lf 6862891440528599253016) (lf 765703204037279782) (lf 34636696870927)) (node (lf 138001528610971) (lf 9298239963929923944478) (lf 138001528610971) (lf 138001528610971)) (node (lf 1810525) (lf 141296774594574) (lf 1810525) (lf 1810525)) (node (lf 3211529) (lf 9224110704167666089996) (lf 3211529) (lf 3211529)))) (node (node (node (lf 92918464454791) (lf 3293511) (lf 8781596013080202592270) (lf 92918464454791)) (node (lf 11879653513) (lf 7379535382582227583000) (lf 11879653513) (lf 11879653513)) (node (lf 179225630408775) (lf 8043618184630142189620) (lf 179225630408775) (lf 179225630408775)) (node (lf 16711999657) (lf 1157540564095877158) (lf 16711999657) (lf 16711999657))) (node (node (lf 96217938911367) (lf 3219847) (lf 137447141720084) (lf 96217938911367)) (node (lf 105015105904807) (lf 9297933718055750565916) (lf 105015105904807) (lf 105015105904807)) (node (lf 7583965263) (lf 7896161339924160348238) (lf 7583965263) (lf 7583965263)) (node (lf 1990867) (lf 630578722541502472) (lf 1990867) (lf 1990867))) (node (node (lf 1270064574955225115) (lf 7527055287578597376016) (lf 9002776804577094483994) (lf 1270064574955225115)) (node (lf 31339772698647) (lf 8043537107742221467678) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609976631495) (lf 725157614727577612) (lf 122609976631495) (lf 122609976631495)) (node (lf 14020102025499227422780) (lf 9224317867551502254088) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1318945) (lf 7379409281792660979736) (lf 1125991174495977510) (lf 1318945)) (node (lf 8389107741) (lf 8855337967672552390696) (lf 8389107741) (lf 8389107741)) (node (lf 16980353237) (lf 108862456250388) (lf 16980353237) (lf 16980353237)) (node (lf 3211543) (lf 9002902897670079692812) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11476770955) (lf 3490125) (lf 130849265860628) (lf 11476770955)) (node (lf 1053944579064430763) (lf 7822347312344609701912) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 12101460473106039095304) (lf 9371873831031705026614) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16846250155) (lf 1071950180607967274) (lf 16846250155) (lf 16846250155))) (node (node (lf 82209907356971112272592904) (lf 3539327) (lf 90167872618518) (lf 82209907356971112272592904)) (node (lf 3288719405) (lf 8855256896282189807644) (lf 3288719405) (lf 3288719405)) (node (lf 14027399313) (lf 9372026969911710318676) (lf 14027399313) (lf 14027399313)) (node (lf 139104664330421) (lf 1071931485487005704) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 6862900449933387776138) (lf 8043618164838932889616) (lf 9224470999834437779482) (lf 6862900449933387776138)) (node (lf 8120639541) (lf 8043591150937750011934) (lf 8120639541) (lf 8120639541)) (node (lf 5973286937) (lf 945844441829752844) (lf 5973286937) (lf 5973286937)) (node (lf 1153061709118554334) (lf 76967290503180) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 3557072901) (lf 7527028270378879615000) (lf 8781596043866528170054) (lf 3557072901)) (node (lf 4228309023) (lf 8855220876281263800364) (lf 4228309023) (lf 4228309023)) (node (lf 14967070935) (lf 93469293232150) (lf 14967070935) (lf 14967070935)) (node (lf 3375389) (lf 765690004797292558) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 9463472261) (lf 3244331) (lf 7748326143371455447054) (lf 9463472261)) (node (lf 127004935774343) (lf 7600842268271616311320) (lf 127004935774343) (lf 127004935774343)) (node (lf 1564861) (lf 7600896323561772761134) (lf 1564861) (lf 1564861)) (node (lf 1827025) (lf 1157540563290570778) (lf 1827025) (lf 1827025))) (node (node (lf 112711552868493) (lf 3539297) (lf 1125990074983677972) (lf 112711552868493)) (node (lf 12684992683) (lf 9372080980121890029592) (lf 12684992683) (lf 12684992683)) (node (lf 14027432077) (lf 8043735281518988918842) (lf 14027432077) (lf 14027432077)) (node (lf 1648386740367253550) (lf 1157555960211685458) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 10182981046451145187332) (lf 7379400270195359711248) (lf 1071972167417741334) (lf 10182981046451145187332)) (node (lf 16308953269) (lf 7896134290838605381660) (lf 16308953269) (lf 16308953269)) (node (lf 51132995624981) (lf 108862456733766) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905641107641) (lf 6125057697579801018376) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 103914386186381) (lf 9298122862643030704144) (lf 945846089620799524) (lf 103914386186381)) (node (lf 11585104751533025091610) (lf 9150512888952648220702) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 138003542139091) (lf 1157518572252381198) (lf 138003542139091) (lf 138003542139091)) (node (lf 3285391) (lf 6051225687487578062860) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40133315338245) (lf 3350935) (lf 747675611388231694) (lf 40133315338245)) (node (lf 97318121824421) (lf 9371756720948718764056) (lf 97318121824421) (lf 97318121824421)) (node (lf 14295867593) (lf 8043744282121173909550) (lf 14295867593) (lf 14295867593)) (node (lf 16242262246) (lf 1071946878649925665) (lf 16242262246) (lf 16242262246))) (node (node (lf 1216014783430656015) (lf 3277175) (lf 1098987168514752532) (lf 1216014783430656015)) (node (lf 34637770743823) (lf 6346436651858344083484) (lf 34637770743823) (lf 34637770743823)) (node (lf 122609439662223) (lf 8855392028460266979400) (lf 122609439662223) (lf 122609439662223)) (node (lf 1657395039200723024) (lf 141304022384758) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 84628054252200188107194376) (lf 6346436645261274316816) (lf 738675009203240986) (lf 84628054252200188107194376)) (node (lf 64324987297813) (lf 9298239962830412316700) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106587159) (lf 765700456466169864) (lf 48934106587159) (lf 48934106587159)) (node (lf 138004481663163) (lf 8781415865796572561416) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 52228882882575) (lf 7822122132363240767512) (lf 9002902911963730853926) (lf 52228882882575)) (node (lf 138001260044443) (lf 7600842277067709333544) (lf 138001260044443) (lf 138001260044443)) (node (lf 6241869853) (lf 17247158292) (lf 6241869853) (lf 6241869853)) (node (lf 3162383) (lf 8781397853597086302220) (lf 3162383) (lf 3162383)))) (node (node (node (lf 92918464454789) (lf 3424585) (lf 9003083042754686468110) (lf 92918464454789)) (node (lf 32438747504683) (lf 9297996766251510611992) (lf 32438747504683) (lf 32438747504683)) (node (lf 113812943986823) (lf 8043744285419708792884) (lf 113812943986823) (lf 113812943986823)) (node (lf 16174882985) (lf 1157559255793827878) (lf 16174882985) (lf 16174882985))) (node (node (lf 6420178585566483398790) (lf 3342715) (lf 891797393312530454) (lf 6420178585566483398790)) (node (lf 131404458746027) (lf 7822203199355556839452) (lf 131404458746027) (lf 131404458746027)) (node (lf 5436448785) (lf 9150548944137946316878) (lf 5436448785) (lf 5436448785)) (node (lf 68727597867061) (lf 6124958618387998687240) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 87421711769739) (lf 8043564121643404345360) (lf 8781541976481743814682) (lf 87421711769739)) (node (lf 65424633159703) (lf 7527046288075924013086) (lf 65424633159703) (lf 65424633159703)) (node (lf 118761685926086) (lf 88520081457164) (lf 118761685926086) (lf 118761685926086)) (node (lf 16980599005) (lf 1098953083788886024) (lf 16980599005) (lf 16980599005))) (node (node (lf 270353) (lf 7895918115857467949080) (lf 891806192627138602) (lf 270353)) (node (lf 16980091067) (lf 8855364989270316662824) (lf 16980091067) (lf 16980091067)) (node (lf 16980353181) (lf 141303216979988) (lf 16980353181) (lf 16980353181)) (node (lf 3326231) (lf 9002956940865608237068) (lf 3326231) (lf 3326231)))) (node (node (node (lf 765696608578928779) (lf 3195219) (lf 738675003700232212) (lf 765696608578928779)) (node (lf 1417261) (lf 9150512885654113337368) (lf 1417261) (lf 1417261)) (node (lf 1646791) (lf 9371900852629469298742) (lf 1646791) (lf 1646791)) (node (lf 16980467885) (lf 93466407551009) (lf 16980467885) (lf 16980467885))) (node (node (lf 79724190736521) (lf 6420151563962208682000) (lf 945847186716147734) (lf 79724190736521)) (node (lf 3288702993) (lf 7822257242551085383708) (lf 3288702993) (lf 3288702993)) (node (lf 1522266157846528083) (lf 9371927891819419615318) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1135041812513849524) (lf 693629111150755848) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 8043618171440365453450) (lf 8043681215233716191248) (lf 7748380198661611896868) (lf 8043618171440365453450)) (node (lf 12416639157) (lf 8855256897381701435422) (lf 12416639157) (lf 12416639157)) (node (lf 16711885015) (lf 1098966829160628236) (lf 16711885015) (lf 16711885015)) (node (lf 1153061708313116862) (lf 765688905285664780) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 99517413499013) (lf 8043537104443686584344) (lf 9003083073541012045894) (lf 99517413499013)) (node (lf 8523341855) (lf 7600977387255553949740) (lf 8523341855) (lf 8523341855)) (node (lf 14967038159) (lf 115459526115350) (lf 14967038159) (lf 14967038159)) (node (lf 3490077) (lf 1098956382188765198) (lf 3490077) (lf 3490077)))))))
set_option maxRecDepth 524288 in
private def p42408 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a424c8597214a432c98384b5218a1f06339864b2501087e00a8597043e089636a86d72195087e10f8151058606c40a5803b007a02cc00a8017002208941aa812d0fae1f643cb879b103a1f0c061848f096a099c85090930f82081410e92ef21711f0604d87c1063607ec5e647c1866a081c985821716d108962cb821f001205442c782c3030606c40a5803b01d602cc00a801700220cdc199930b0f8202c424c82252126099c983881d095212d425987970fae04bc29d851922fe46748c9864b08e1089600a8333068e0cdc1ec8011040a2d4c133881d0f2e1f5c097853b0a32432c8528dd91bb608925a9c333068e0cdc1ec90a11ba6375485c8225847e08923e0c58f007e00ec01e8015002e00e413f809b044e2d4c24780c30f821e5c40e8b9184c2424a5a9cb5313b22e441c3930d83ca162c0a34227868e089c0fd85170a32272c2bd930983ca051a10fc1510586060c0d8803b007a03ac00a80170022029c054827f043e098440e87970f821f5c061812f025a0d5429d858f001e165c25993090daa1b5c8e5803523f94c2628c83370666089c8bf80352325089e1ed82a3068e432c6ec8ddb044b0ec421e421f8932052c05980150022003c984863b2142089c112821f066e2d24985c1e1080a0732984c015214200d498384b509664bbc8f0530781864c1624993038f82235c4345301806e003a97fd289101d4bf624a92fba50e2202979c7f325e3224446e52df81860e7442952d1802a004c7c4528da44a21a23edc54b251a1162161c03d007606c416187daa58b192431f52c3892e4b6c43483930f2e0cdc3eb835502591f6e009801525a23e223b9c3d725bd1cb6061861190220e7645e87c286af0dfc1b442c3807a00ec0d892d10c22060c07781df25860acc16382c301721f6c1ce801500264b6c24b83c910d221b43cb879f0fae236c097812d06ae4b1496f87b30e5a23bc2f6c7830bda1dca1cec03b03be0e7424b52e98a8e14fc30c439d802a004c434886d0f2e1e7c3eb87f107391f6e2c785970b364bc40068077007a00ec968803f002a42e436a92e908ae21543cf87db025e14ec28c90b0a5e300f401d92d1007e03ac00b8011014e02a424c92f325e24be622b92f790a24bd63cb886909254bce14c91ad25cf19dc97352f1802a42e4974d2e925df1b5431f867321650e760ad812d07920e7496288f110754b461af92d0a5d7043484b52e7877609f2972c6730c7d4b0e01e81b125ca00f401d81b125860d7c308818301d6005c00884a9096a12cc10888130f3e1f6c097853b25da002403b84a501624bac9738470a5db129405452eb855a4622974d0af25cf19248f652e581861f0c3cd881104214b8e3c185f10ee54b863c18772a58b1fdc42092c4a5bf1e142e5841d033a210c96ec8e50ff14b3e20e88b3116a211a962d2c5259d4b6e0ad87f10f3e21b424b52d99102236645e88d8a5af129405852d588fe11a2969c0770532029a968c12d0fb61e7c4098212a59f0d5c1ad841c90f322b44788878a59b0cdc36a90d68c23184401e9239857648e4131461181de077c00a8013002e0f4c308819d25971ff43d6882b051d4b2691c92b28c2306c401d803d05764b0c1ab835b07a6005c00981df01de184420e88430f52209c14752c7906620d43d487ab10861fec20e92c58c220672961c20f025a4b0640992bf914e1f6a95ec7910f1a1e2c679869719d94aee15e82c71b3d4ae63148621021a04242d752b58b324a42928d2510ce61b5495a863ea56f224442b52b58c864942959c2bb04cd4ac600c92afa4fa0004956d25d0fdd4aae03992688f4f1e9c41252a990461e8600087a30f414a9e24b924904cd4a963d38816a547205c22d92a18f4e216294fc8d70f814a763c8878f0cc61994239823308ae084442b889110294a6e3218662a533146c226522da45a115a94bc8510f2e21a424b5295a516116a949c6430c7d4a462a4928f88b64a36283928b90a24a2646b887ea50f22f443552518f1a1e2c33792510daa1d02942c53918fd4a0e23f846e90171e9c40552518c52188492885aca5031b5431f527f85621a2a939c7910f1a49ca3f5c1850032056409187eb0f9f234c3e7527d830a056293dc69b0d2e31c2442c891110949e6134868aa4ef229c44152758f221e3c3c6878b1a261b7c68a527385361a2a938c47f0cc549be15e8262a4db0b1c10a526b9d6612c474d5269804e003a928c66f0f1a1e2c369874307764942933c1850032048a932c6450989498e46987baa4c3125492fc00110d6497645e8798a4b7016408252518726163c3c8878d24a239e434487910f1a126424a886f0f46208c132925984fe1a2a928c63f0f221e3434484990b1e0e4c928858f0932487c92bc8230f4621bc24a52558e12313a928d2510f36214c40886330c4219142628e6d0962116c22b84730f221e3c3c58e830cd608cc109870924a71c1c678525190d61252927c073248949363c7878d069e1bea925d247092d49264119247912221ba922c033001d490e2589241892e48fe22d923510d148f61198210a4771e443c78662a47320743cb880f042148de039802b001d48d646b8850a46722f440f52319c46165c74f522f99d61a5c672522d88e6198a915d21f24530854913c81d244b235c40752238962116a910ce05057a37e290fc2bd04cd) (q (ReplayFast.packedGroup 6 0x4d1c84d534983c606a421e85dd0bbe0c3c4ec89e7139a0f4441653478cc21c0243bc5650afa16242c189df13ca27741bb86e30b860b0a416c5c7051e126c416889d10ed4d1620e92e1108321049a1c8f111dd4d0600a80170f021e2c3c6878f13d2279c4f283d10dbe0ddc1a288330f52210c20e83f307f2055409687ed267f235c3eb533d8f021e2c3c6878f13d2279c4f283fd26770f441bb8b478dbe2d1a0e6c0390076052c10f9317016607840e681cf081e107c30d860703522d2299cca1d0172298a99bc7050e122a3a990c597234102665a78099089910661e2836d083a10641a0530f91ca20ca980ca2d01722a0a963ca190172291a5a7c24508fe4c025a5ca17017228ca5a4c9b3017226f25a3c345083a106641988e510850b0e3c3852b11121ea444a88c70c32154438a421f8362052c01d803d01de077c05980150026005c10f872305860dac2108429262610644e58387070227444e983cf263e4b0c1e0825d068220d496387ab07ea20a44e7828b04d2273220cc42908420dac1c4838d07064c845a78b4d16960f041e7825d068220d496387ab07ea20a45a4828b04d22d1a161c2c3036200ec01e80150026005c01c930f262e272c20c93369b93056c3f7c8810ee722f43f74419807200ec98781b1007e004400b8013002a077c078803d043e4c5c4eb89cb058603bc99c83ed083e108c99d933d04b637241a986610db20d9c4f289d306e610643b989dd0dee279a99ec0eb03be06c498793171396275c0c181fb0162273421f83d313ba17140ce87f90ffa1ea43d688af10560a2c1cd89d5080e100c4f482250f060b0432f86c313c54cee00b8013002a077c077803b007a272c01f89d7084e107c1f6872313a20f3c33089e506ee1dcc963834513ce1b6437187650bae277220cc5710b8a14ac444888b0f521eac46387fb0e3210640ce5339807200ec987803d1396060c0758015002e004499c933b267e0f841ec80a713aa01dc1cd9092a677272c0c192d306964cf299cc03b007e275c01e89cb01d6005400b801126764cfc23f90952672029c03b90930b3612cc1cd92daa6730a741ed933921254cfe6e38dcb087a0c3c96b533ba5a6082418782a926754cf6391814b07824cec4ea823f0736428299dc72302962d4c1e093398736275210fc2c30362052c01f803b007a02cc00a8013002e00e410f933908424c4c99d89cb1ef609047be533b88664c9299cc21f058606c401d803d002a004c00b8039261e4c5c4e593379ef609147be53358cde1a3a999c3b106ce4cc636a8336a65f19844f2532d8cde1a32995c2091ef5359e18783e103f6359c6b2843ca6530c3c1f081fb05614c7e1e7931ea64f0794984862f08794c961c692eea6471b3498ac6770c7d4c3e0a580b303c207340a5930f02a24c52990c3c906d60e241c6838316962d3498fc3ef263b4b1c1a0531b8c9a18fa98cc3e1061e10f298bc1e502814c5621280b3039e103c30e85fd0c0e4c2451280b914f54c4e0f081cca62319bc31f530f884a02cc0e78405081e1874303930925eb296405c8a1aa5df2d44962c58b02854b0e5a7838d13a94a2625984569c6b1ffc20e87af1091373e6e68dcf087938ce502930d17b537567268e4f08792f36323863e96cf19cc962422596ce4c344e7421f8586060c0d880eb002a005c008821f00ee029c05482990932427c84892e705660b6c84c84b5260d087e1618183036200ec0758011043e089400680a7015209fc15684990016005400b92eb2126424424a886910de1e5c3d187d7104604bc09682630a960d5415990950c9a08c2112c21f036200ec00a82250daa1b5c86b90cb0a9a04bc5c8c507044f4a243eb4225843e0b0c0c181b1007602cc1138dd5029600ec01e80eb002e00445c88355025a1f5c3cb87ed103a21a40ad8393066a2f341bf827f07c2098c8bd8e331c6a0d9c0e6822508792e460758011066e0e4c0ad87f10f3e20844368bcd0726005400b827f1721089e10f82c3030606c401d80b3044e375605c92c2844f00ec07580150022089c1aa812d0fae1e5c3f6881d10d2056c1c9833506fe0d2c5e6827f0546098c6ea90a0844f052c01e80eb002a004419b833307264c2c1a3815b0fe21e7c410886d044e2f36058826189321252113c3d9072609fc15181fb04c22d242018b52844b0c241878b48843f060c07580150022054410f80b9044a003408680a7015209fc24c85971bb642c2112c0150b2e08942cb821f017205442c782c3030606c40a580b3179a002411380b9056600ec0758015002e004484982c125de0d5409687d70f2e2074434930ea5df42649779090844f06c40c182c302a2087c05c803b01d6089c1aa812d0fae1e5c40e886925e94c3e132849304fe126405852f580224bd4058849909254bd600a827f05520a8c13290a106ca37561b38b539ba6375421e42278166052c0d881830586163c0a8821f0172165c5e68009056600ec01e80eb002a00e400882270162126497a90a116a608a297ac2b30582124c43487970fae04bc29d8519214a4314977c64b04612f360758015002e004405380a904fe12645e690931bb7124c9248264979b03ac00880a90932029c01d803d002a00e41138355025a4bd43eb4227866e0ccc985822696d3192c115421f8586060c0d880eb002a004410f800d021a) (ReplayFast.packedGroup 6 0x4ba42b5859d14061c8c3929369140905be05981e10842075430486070c0617f4989836b03be03ac1c3838102e20e041c78a9d070e10c421081cb02de4dbc22384eb266e292c3818a5089d742747c4829926d5111e51f8a6107de29520e5c4310842072c03a807d26d63dea0e5c387086210840bf935f04d2092c174417183be4c045a48b4b258e0f3c1fc931c82c71fb40f0803f007600f40598039002205c4205840f1076058c4fa89ed017227e430384e9039e05740af9377001e13345b4803682c720ec0b88413081e102c2028427083e0fb43f681e1007e00ec07780f103be02cc00a80110396181c0e7815d02be058c9658a7114ae28745218a690f061cac22384eb0c6e4ce4536870525994ce62c2857f14ca149453344eb8bce1e0c2758a6b0d2e1dc4983c8ef0f6622b436144478bb2177422352cb89d24ddc26341cb907605c420f81e12596186c0e581a88133026489f52cb80761fb40b8840f002e00540ef80ef080a4bd420592c708264c043c183ef169600fc99c80391076109c0f081af01d602cc0098011039e05740af8163259615f42c49337263e12649ba80a526ce09d423e90b72182097c2599306a6eb160c2be92f51f6a11f40fd85131fb24d9c13a8fe11f9e152c12f8a22a5974c0496380eb01661984965937b09de1c1498fd09d1f1207ec05552cb8c6e0684965483b82e2104c207840b080a109c1f687ed03c2073401f803b007a03bc0ef801500264c7c4fa89af140e27cc4f889ed0f060f2405c819513f21fdc3fc860709d21ecc3d4883b108610741b98a03073e162439587270c6e27fc2e88a04a63f05c4209840b080a109c20f83ed0fda073401f803b01de077c059801500264c7c9c093750826103c205840507da4dfa9c0c9b914e2295c5218783079206543fb87f90f661ea441d8843083a0dcc536839f0e461cac3938a6914de1bcc2e88764a6ff077c963933926024bd45a48783079206543fc87a9108610741b9937d8cc24dee53f80b914514c7e0b88413081e102c20287ed007e00ec07781df016600540098017263e4d949bac60726e94d969b28a70a6f311f4263537788be003a9bac4e926e711fc263531f83be4b1c97a8b491696067e1b6931e82e31fb40f0803f007600f407780f103be03ac05980150026005c01c80112626075430d86210bfa180c303860902e205740af8161033e0f8c21e937313ea281c4ff89fd13f21e0c29280b913f627b4184841903594dce1f1843d06164ce49b9824906d14dce18592f526020f8c9638661266e4b3619b92cd0da21b5439587270eca2a520cfc1df033e27bc50389f913e6003c3c180b907de27b44f8822106d1067e9b981df033e4dd49b1419f83be02cc0cf830b16964bd41f792c726eb003c10d8368833f10f40cf92cb969e3dea0b8c0b303c2075430486030bfa188430d85e10fda073401d803d01e2077c00a801302e24b2c4d78a0713fe27f43c185bf0a4a065c4fd87f70ff21ecc3d4888d112a1864974856b0b3a280c391872b0e4a1bd44f98a0507b21d929b9c783153a198453852cb8022005c009801501de00ec0e687ed02e203ac059931303c20754310931926da181c0ef937306162d249b383d3259606529b9c43d002a004c00b937186963dea9b6c075014d4d9e50480b9141d05c605981e103aa182430185fd0bc21fb40e6803b007a03c40ef80150026005c0089367153a05c44f789af140627fc4fe83cf26d905c60599313021205c254ec7830f0e2a729b7c00d26bd4db62df81950ad638d29b0c7b1113d05c600880170026005407580b3262607840ea862102e217f49b0536b848a0ba29b3c0b303c2075430486030bfa188430d85e103be4d9c4f789af140e27fc4fe83cf032a1e0c2df87f70ff214943d987a913f6223444a92e90b3a1c8c395872513e628141ef93698de21d929b3c0b303c207542fe8621262603ac0b8810926c14d963c19363948628c41f78a56a6c305fc03a932b1ef60c3c155843c82e307840b8935f061e0f6c21e535f814e4caa3f6c1e1016600e43f6842103aa18740a1535d8e2e4d6e3d588c8a137065c71ac6190ff2239444a47ed83c20502292c5b90a491f5e71a8194843f1074145884311ca209a0e6c03f007600f407780f103be02cc00a8017029606c410f81cd084210a42199313213626b44e5838707020e3c4e889d313ca1e1c1f781550fda1e5c3eb812f0352178e2db85d30bb227844ee85258bc6149220cc43f01550fbe1f78418a64b09a410c82e8a13710cc01c932486bb1e1c1a288330f52210c463841d06ba1c520e6c21f0362052c01d803900224c5c0e689ad03c6426c20f81a926b317649abc5dd08994d560f185dd014a06aa292c56709fa18642929353912a2226472888891371ebc44d8618a69f100c9a789d4a6a3181420a534f87da102420889d313d24d363c18418a69746642a5919ea13706c401d8039002e004c07880ef007a052c10f9317039a26b40f189cb0022426c1f181a90bb217742ef934713b2279c4e683d510594d2622f803690531e343c789e713ca170c1ea86dd0ae214ac147888b119620a29a3cd6726830294226509b8072005c009801503be03c4077803d007600fc0a581b1043e4c5c0e689d7139626b400889d126824d241e183e707d627344f3882d13b210fc4ee86e50412))) (q (ReplayFast.packedGroup 6 0x426a1acc09b02ba073401d803d01d602cc00a8013002e00e4008930d139602d405b89ed13f21fdc1ac8d5d1ef635641038205082a0f84184817b1697100c21e43598022005c00a8039261a272c4fc87f709d201d40548359084a109c201840902f627c42fc85cf025618dc2be89fc96931b3431f435980224db4184807501520d645a447f79b8241fc6e28207040a0c241f0843d08120a2e4f8812b13fa05c62be815f8bfe11742b0409b82ba073401f803b01de077c07580b3002a004c00b81710136057c4eb89b9016a06f40df80b7143a298c5a58d5d1ab63dec6ac828b083e1fda145c30b0516359c21e8a0b052e0f6c174821726c52d2e00881091695359e1458d6714152d2e185807526da003c0bb87ed88064c920afc09b02ba02cc008815f084a109c3f68415075e05ea3f6c013002a00440ae809b02be2d2c0b8803f007600e40b1840302f606543f6857d08fa3e047c484b30aa629e23f6c03b002a004c2138425090e11fc31b8f810bee169425987ed1f054b1e4288458969701d41d78b49821205da0bec5f90c6d057e0af809b02e2057401f803b01d600540098017007200440be89bd26da35746ac816316920c2c21e4b4982be005c0098015002203ac04d89bd26da4dc2530c5830a71058e0b18462937b0c3c4de417d82be026c0ae803d01d602cc00a8013002e00440be843708720c3c9b68f7b047e10547be817b07260ee47bf82bb259105f64de936d1aba356421e83d9082a05ee0be800d02f526f60fd83e1068120ee2fb8636906b0c2c5a7800f0432096a3fdc5f909d2109c21285cf1075057e04d810902bd067e3fd8195016e13ac4de8a3314b2067c52347fb935a274c4ea819f13a113ae2fc884086b3126413f8015002e00441c983db06824b4c6ed8b5282c702e405b822482bf00440b8809b02ba073401d80ef03be0054009801702be058c159840302f605dc2c7807500fa4cac7bf827f04c6208c3d1886f14c2125a0b1c427084a02cc0b180751ab613ac1d7841502f5058e059817902ee101c1ac84e902c50d6627587832601057e0088171013605740e6803b01de077c07580b3002a004c00b803902be0acc185835900ea01f46ae8d5b265635647bf82e904fe10f410b83db04c605ec411858f0f4621bc24b80b713a627541f789d086b30c2c0bb935f07b62d3c1a0415f81660d6403a8d5d26563564187843d07b605ec0af84158bf221040cac5cd0b9e11320afcd5d1ab210f41e181df16922d2c0ca87fb0f5620d40af435981d605dc9af83db061e0d041568d5d1ab210f21a0cdcb1b8e10f20cbc4ef02c74ddc2fc84c682bf0d641a0409b82e205740e6803f007603bc0ef80eb002a004c00b80110136003420a89d7016a28740b1830b001a057c0cb8dc38822100c2049364882b026c00681cd01d600540098017002210540b1d07f02c63de25b4c6750d65118e4ed80b5143d10562318427084a026c006817102ba073401f803b007a03bc07580b3002a004c00b801102be09fc83f8f791b864b4c05490830932128c5b484eb09522104249860510d21054122879706aa420440782bb041d2da601d80ef03be005400b82b304c6208c3d1886f0926298605b934f13a123be421841c832f370483f8dc5032e3de204dc17102ba073401f803b01de077c00a8013002e118c1f6841f084e026c4eb80b5143a1fde208840308124e049b2409b839a00540098f79002203ac04d801720fe07ec96b409b8072118c0e680eb016600540098017002241fc7bc92d30412420c13f87f70136073400a803f11de0acc131881d0f2e214423f84a908ae4212477c0b3039a13a4477815d007e1054530861b26e529862008583066a1b5c3688538882b12a400a8415072611fc1329085147f2094950845691df13a430293728137113404d8b4e8fef004c00a80ef007605c423181cd1b8613ac2018409065d1abe0958a4689d70fb40ef8b4916960f3c0ca87f90f52210c20e835986ee4df2145c30b07a606543fb87f90ffa1ecc3d487ad11de210c415828b04ba0ba417782170d261abc5218a710f064b841ac841c88c705c40ae81cd007e00ec01e80eb002a004c00b80390022118c27584a91b8241fc6e28f7926324b4c05890830932124c4348797101e0d2c21e823f2102286615d8210908313a441dd3790c6d144e4e980b5143113ae07584630166370483f8dc51ef24c6496990830a260c2c11f9081057613aa289c43d26d60f6428947ed8a9629e2289d36725ea097c275c225016e287a231cdc120fe37147bc8209061e065e154843c82e300e498b416f8a26145436985b082c707ec053415f814e08247cf415d839a00fc01d803d01de03c40ef80b3002a004c00b8039002207843f6816306d6108498981d50bc217f430186070c1205bc0b0815d02be05c44fa8a0713fe27f44f9878307e61cac0cb838506fe280c4f78703078a111e3b781cb908210720cbca070f0627f429289fb0e560fcc4f8870907de1dbc4f788ef07161ecc50188930ad610fc30c85bb13ed05c6218842103be02cc1c38381071e4d9454e8171001e086401b82f105d2118c33a865f0d6105c60ef8b4b258e0fbc97a416f8166078421081d50c12180c2fe861b0bc210d421481df02de26bc50389ff13fa1e0c2df8525032e27ec3fb87f90f661ea444688950c32) (q (ReplayFast.packedGroup 6 0x15ac21e84110806102427a836d14962a4c52d93370ede2a2c2f187fb04490db62088409153a04ac3eb8a5514a2178c3fd8703044b05bc0b5931e82c702d40ef80b302c6288c5148a2102561e1c2898525144a178c20a4197816e06fc0de81df01d6065c11287810f1a1e3c1b6882902be29fc5408a770ae20fb2414c28b0f1e1e2c4148a4b15264cdc6f248298f1e1e2c0958a551086294227aca4902562a121b6c4271aba0db46e2422586160f8c0f1843d0822100c2048661153a13d40af8a8314b2291c53f870506e6089453b85710ede29ec2e985f70c6e13bc53985c10c324d7444b44f587c6078c185843d0822100c2048661153a15ac274817d09ea1f5c5258a8f1526296c5428a8b0ae24cdc3b747d7825629242928a4c89eb0f8c0f185d9035206b403a8447821206020cbc1bf016a077c059816302be288c0958513088e28842b381970f021e343c78a2b14520fb636e85c30c324d4c295419789d205f451285250f0e1984514409983be03ac059819701321874312857d0b12160c4ef89e513ba1e1c29289e10bc620a40b740998516274c04c89db02be277c33089e50e0e37944e989df13ca1c1c3c384e902fa2784292822513b9026614589d301321e043c5878f0f2227a44f289e30be20fe43828695260e4b8204cc28b13a60c2c1f181e3087a0fb4208840313d227542f880990cc22794382822513ba15c427a876f13c2174c41d476f8f0616e439586190fae1dba04cc3e303c60c2c21e841113d21e0c14589d313be1c2411289dd0a4a27842e985e3013220a60b5883481330f8c0f18099035513d62f8878309de13d44ec89e30b821a5430c92e10faf4d0c449422587c6078c2ec81a9035a01d421f931e832f077c07580b302c6089430e86250afa16242c189df13ca27743c3852513c2178c0cb8415882a05ac0b741978bc627944ef89d30e0e065a2f1c3e303c6059c0d4419782de05ac0cb931e844b13a40af89df044a19844f28787088e277429289e102fa109c41493471399111e1f181e30bb206a40d68075063a10569bb800f043600da112c15f13be274c33089e50e0e37944e9815f13be19844f287070f0e13a41f181e302fa278429289dd0bb208940d481ad06db26f403a841882fb078c0be422589d2078c2ec8637135e4d420cfc039002e005407880ef007600fc0ae809b0282077c059819f037a06fc05b8225088e1594317857d0b12160c20a856b05160c2c0f185e314962a3c542836d0f0e1b8c1f7835d14b60f0c5a545e38616078c0958a5114921e1c1bb85e30dc6149421e82c3149a17043fd8a448ad729e414586ae888f0c2c2b5844709d219840af828b03c61f5c5258a8f0f0e0fbc52d83dd080610f43c58a930e0a37923ebc12b14a2178c3eb878b14aa210e3818de48faf078c21e8411080629545208703039629340bec5d302f9178e1bb878707860fac20e8a5310861b7c3d488330689111e18581e30516291c1b685e30cc229fc3c383ef14b20f7421e878d088e2a022f1c41108062a0c9a68a588ad728cc0af8415946e04ac1458a2e844b02d40f180b302c6285c112861d0c4a18bc420422589d202d40df81bd03be1984514878706ee057c511812b0a261054112878d1456111e1e88b46844b078c1128636882b174c2ec8a250a4a2882112c56b06ee1e1c2fc8605144a28b438181cb14361f5c1878a09079a10749ae884483970ddc3c38446833f004401c8017002a03c4077803b007e057404d814103be274411282b306164d3c0cf89d3265e026c0f1815d007603bc0ef8015002e1e1c1bb83ef0396275406183dd0f8610f43cd878d0fb2279c09783d10dbe15ac1ae41cb86ee1e1c0f183ef13aa0f7421e878b0f1a1e444f489e713c60fe438283d10d2a072c971422593a2078c0ef80b302c6089420a85650c4a15f42c4858310ee277c4f289dd13ce1e1c1bb86e30a4a0fac16189e1035217040b3816b032e276220ac9d1267a13a40f1835913be178c33089e50f0e10522f1c35913be27444e9866113ca1e1c38383ef13aa178c4d7c3dd03c606a40b28169169e42723fbd35513b1105620a85e30c6d10561bb87870bc217e430289e113d21c0c1fe84150fae2754223c3c50e56111a3ebc1e307ba100421e441587fa0ddc3c3830f062e27344f183cd0d2e4d121acc4e903c617fc9ac86368283078c0a0428b8812067e10b836882df05bc2d6409b82ba073401f803b007a03bc0ef80150026026c1b5819f051627d45a88ac307120e440de8bc5082a2f62145c36b070e0e341c78a3113ae26e43fb8a6c833f026c1b5815d039a00ec01e80ef03be00540098039033e0d644e589af037a02dc4fc89b30fae0f3c4f7837f051526ce3c387891406196c500435988664b120cfc09b086a10cc218842106d605740e6803b01de077c05980150026005c008838707020e341c783591366273c7bd82410412067c17449cf81d601d4976419f84d2067c0bd49b383be144c4d980b507ea26b44e8841513c926ce4e789b3142e28a43fbc1bd082b0f3c3c387d686b702e405b89ce86b30e341c08387086210841b581df01d602cc83f8f7904824b4c840908305d20aec28989b3142e0d6c1e7931c813705740e6803f007600f407881df002a004c01c809b06b227d45a88ac3261206fc2b285870b1a2f4c5ec85c50f0e) (ReplayFast.packedGroup 6 0x19c431e87910f1a1064275c2ad094a1a4220cc435085e109c1a98333066204241e043ef8f161e4464584dd0f1a323c2e380810f1e32343c08629087610bc20c8afb013a06a44b9810903be0c1c19b816d02c20fb46448b8114aa17a42bc861911321eb43e488b301f21b0405983ee8833171c3c083d70eb223a43d6887509350db63c5878f191a1e346478791087210bc158868b0d2218e431e8663087e1be463f86dd06d9105635c86390d6d0fbe3c58791191618cc3108439084e1a4c17784cb183a1a6463b436b8f1610bc314843b035a2bec31986211b0237840c28e2707de0db4014841506d6003c74b80791b66131c2598c76882b37843c5842f0c5210ec0d68afb07de0db40148d811cfa0064319862f08720fb452a811318fe000429c87990dae1e6c19b881f0726099413f8083040a25cc02b810687df1e2c2178629087606b457d8d811bc20614713862f07da29540898c7f0a720ee436b833687db18bc21d843502890f360d68afa86d71e2c314843b086a10bc0d68afb06d6003c014835306da0ee4197436d9cfa36043c58439085e0f34722436b9b021e2c319843b087210bc1b6807d00f21934081836b045e25cc121808305622fea1e6c2b1050e2fea1b6ce5f0f1610e4213807d00f239f46d982e9057630721b5cdb30f1618cc21d84391a9e0414076897282d71b4c0b5435d8daa0ef4084833686b33a742588eb485871b44926428b80f206020e6c7910f1a19b434441cb8a0e06fe0008883114e1e720cfc3bd02ed05f6029880d02e3234c3da416b8f1a1e2c3a085a924a105a640b92a108b1058e085815f80f2003a0aec5950a0905063c8878d0ce21a22078c78b0c0a18da077c30f03f6096a04dc09b07960f1c56b409b959e0f545834099884e18840e9403b807e00ec01e80ef01e2077c0598015002e00e4008815d0136078c04c84350282057c4e589f5016a06f40df80b713da27e44d98163033e1874312884082c713a421a81e30bb2160c31b817d0c0a17fc4ff8a0713fa04ac4f8838506fe280c4f78703039627cc145816502d1057e0a0836b03be03ac059838707020e3c0b181cd037a06fc05b815f1486298c5188a6d02561e1c533936306da05940b48a650ae21b8c1ae83d114de177c0b541698bb205aa0b2c16902ca003a0b5c4290449057e1c78381070e10d41b5815f02d60b0c0b884f5149628dc54785710dc60d741e68a1306b20f141348a5a86b310c4214842106b10b0e1c78381070e10c4214842106d628cc5238a7f14ee1e1c2b886e307de0d7452c83cd07da283a0b5c1e30a7604ac27a8a47145e29442b886e305861e1c2db84eb0fad057e1c78381070e10c42148583082a10640af8a4b146e2a3c3c383ef02d6296a20cc38f07020e1c21884291466291c53f878707de05ac52c44158b0617641c78381070e10d4218842903c604ac5238a2f14a213a40be8637149a181452a8703039605ac52041cd81660e3c1c08387086210a4210836b03be275c4e889d313ca1e1c1f792c3039a27742b886e306ba0f344e683ed84d20d66174824126820ac20e6c0b3086210a4075816b8bb2078c0d481ad02d2059400787ed0831058e1c0814106b6144c2318163016a04ac50e81711445058e0a0835b08c60e04289838f070e10d4214836b03be275c4e889e50f0e0fbc961816313ba15c4371835d079a27340b5857d13be149416189e10b8205b43fb416b89d20d640be89df0a4a27820b1c35b08c613a41c08513086a078c05985d90b0618dc1ac860513be27a438489ae8283078c1c6838302c605045e3812b17aa16040a14163871a078c977414183c64b1204cc09b02ba073401f803b007a03bc07881df01d602cc00a8013002e00e400880990282272c4fa80b5037a02dc4f689f902c605ac6ae8dcb04030ab4102416b936608044fd819f0c3a18942be89fd025614944f889ff0bc605bc0b5800f051708849a4420187c613a40f185d90b0618dc0d481ad0bfe01d44fe812b13e2102421e83090831058e4f781630f021e343c78e332676280a0b1c9ef13ea13a40f189b302c627ec0cf85650c3a15f42c489fd140604ac1bb86e313e20b0c20485c3140a0fac21e84cb05aa0da20cfc9fb09d205f40cf89ff0a4a27f20b1c9f50b06058a0cfc4e903c617fc9ab863682c727d427481e30bb218dc2ff89fd025627c42048163087a0c2410085d903c641fc21f81ad032f01d4055416393ea0f0c1f383eb13d638cc416843f13ed026604d81e302ba073401f803b01de03c40ef80eb016600540098017007200440a0809913ae02d40de81bf016e2874531830b02c60f8c0cf843d032e104420184090aca18945388a57148604ac533857b0afe299453687050ede29a42f1828b02d6003c1b6c467043200da145c62507c608960f181a8833f109c6ae8dc5137a01d425280aa832f0f8c18581e3087a1044201840914e2295c521812b14ce17fc0cb8a6d0e0a089453285710ede29a40cf817c844b078c2ec863709ce11220cbc1970895067e273844c832f1bd439041638616078c5188dc302c610f43c0878d0f1e29bc99d8a6c82c70f741f58a6f0f0a0a2c9b14099802200e400b8013002a03c4077803b007e057404d814103c607340ef80eb0166067c1f18099037a06fc05b81970aca1874312862f0afa16242c181630616)))) (q (q (ReplayFast.packedGroup 6 0x1ed63c8878f0f69218641a889290bf1f8c465889690b71eb43e448438f66210640081c2907722b441ac8f1100120ce32186b286db0db4445482991ae22ea413c0750131025e04b800e903f18f437c481b8e0e340a406c78f0f1a1e2c68b87071a0d1fee30c871926b6225a3fbc439086a10bc213802d264d1fb63c8878f0cd51fa638c883311ca231a3ebc48d089101863c8878f0c8e0934332405f80be018433547978f621f32180c41d108a1eac464871880c718cc21d843900c6041a0ffc7910f1e191c1228664828307fc180878d0f221a443c7814103f61a2431c866483ff0c040ff878d0f221a443c5878f19a6335462c86ef0dbe050414d81cd040e09147588e7d0f1610e421382eb1cbe0af461541418f1a1e440a086908ddf1e443c7878d0df618f434446c18ff223943f043018f1e1e2c669878d19aa1b0436f830118b11b063c687910d220a84040878b19a21e0431986210872109c34481cd0cde1b0458d809d130e077c18384e50d8a22dc3d787cb01f202cc17784cb185602e466546c18f161e3466a87810c521884217842703b6172c1eb875911d61ebc3ff819b02960f042d88c9502a2333a35bc7ad11650c063c687910d220ab421a842f05871b641a941ff8f1a1e44348878f0f16334c66a87810c5e10ec21a842f03fe028458d801f02920b0c53a8c590af20df42f186d9004a0d4a161c78f0f16334c1bb878d19aa1b7c3c0862f087610d40ff80a1163605242f1857914e907fe3c7878b19a61e3466a87810c5e18a421d8435085e050401081ff18b205240d686df06ee29d458d85790bc5050621c842f02820ac2067c28f024a03441b887910f1e1e343c587810c5210ec21780cf0db20b0c5de8bb91776178c38c8abd119206b43d588b10d8a0c041838b65013a24f2161c0cf0db20a3c09280d108e604a41b887910f1e18bc310843b084e07540e880790d821adc37782c302120cdc1dc81730f2e14642b08033001e1f5c6a9835f1a76193433147d78f221e3c21c842f003e0ac43dac6630f3f1e443c686390d151e5e3c7878b0f0218bc310855d1a0a1d3e38c8479119a1d3645a88608d6f11cc3c8878f0f1a1adc37d46c188e61b02067c28f024a034409486210876109c067874f0e9a07523a7c4730f221e3c3c6878b086a10bc5de8bbb17521b7408a8d4f16f219ac12a83528e9b188421d842703a2042421386210876074403c828f086a10bc3a683530052003c01580311a760d7c6a9474d88e61e443c786630a1718ec19940d18f221e2c310843b084e138427184d51772269c67780d103a9033e31786290a720dc43c8878b0c66188421d8439084e1d3406781d5175a2ee42858301060a0c1c5b28b59127a04140818097003e015c00740cf8c5e18a429c87910f1618cc21d8439019e2eb45dc850b05fa0c1c5b9893d0196031c00792ab0046041a067c7910f1e1e2c23c88610f5a23343a78d1305fa0c1c62780cf13511d3e31786290a72109c310843b03a2042c03c87910f161e0421a842f0e321d3c68192750ac2318c01983530052003a3a7c78d0f160bf41808305060e1d3c36f89ab019e31423a7c78b086a10bc3a780cf12d225541e689488e9f1e2c21a842f18262fe41e68bc28e9b188421d84270e9e1d340ea474f8f221e2c3c08bb908f21b1442f88cb11611d3605984fb06e207743c8878f0f1a1e2c3c086210876109c0e8814b08f2216c42f88610f661eac3d6888d0f8e22c446680fb0d8a269c68a8d131a061e5c06887190a121d343a78cef1a1617942ce479781660dc40ee87910f161e043e3884501f610744d383f5019e31323b7c7b110351b063c8878f0f1a1be435bc63b0cc50f360fd8352851f0a3c3c5878f191a1e443c686890d6e0f3235cc30709ca1b1220dc3d10eb10f361e687910f1a0a3c344868b0f1618a421d842f0d72106c57d80a50359106e3c5878f191a1e44645878d191e1e04317843b086a172c1eb87590bc6238c20d837b06fa1ea45e58a55115e0524362806509c231aa35cc78b0f1e32343c68c8f0c5e18a436c86dd2509178e1eb85cb0e321d64463856b91ca238a1e6c7910f1a0a3c344868b0f161e3c6468c8b191e1e04314843b085e15ac5e5837b060a178c35c8719118e23243d487ab11c622c4362860f09ca1d644b983d7013e0f3235cc7910f1a0a3c344878b0f1e323435bc5710aea31fc21f8c6a8bc71e343c5878f191a1b6c647456b8f1a1e3c2b585b78d9e14cc37c456b8f161e3c64682330f1a0a3c64786d7021a18fc19b83930db6191c72f8eb902d63af4109880f10261e5c3cf88d5117e1cc438885658b1e14ec28c44198dae18fa1f7c6590c7d0db646588e686d71ec43f4428f86d60a3c31e878d0ce219bc20c86d90f161e44252869107de31b21b5c67106da0a3e3c5878f191a1e3464786db051e0dac27ac2c31bc10a3e0f4878b0f22322c3c68c8f0f0202041568bfb06020f54147882710561ea43d688af11d21d6430786c486d713d431e86390f161e3c3c88c8b0f1a323c3c08629087610bc0d68afb0b960f5c3ac88e30f5222bc1b586f9247610fc3488c6d03f613745e58525860a1b121b5c78b085e18a421d836a89eb18f43c5878f191a1e346478629087610bc62a86fb0dbe13d46f0836b9b0206b41b58afb02120614713451382a21ca471744f58cde) (q (ReplayFast.packedGroup 6 0x109c36783690aba261a0b0c7910f16188421d8427063a042414781d1024a2ee207bc78d0f161e4468a86290c4210bc213807700e601d46cc9251078216c46dd8cb10e52342a07ac0cd00ba1e2c3c883ed1536188421d8427016607545dc812503620a3c07a926900ee01d470b81611c2503d63c8878b0c5210ec217831d0212318c0d48dc502222d02066c05d0872109c07b841700ee03d415b82f10c9219d416280cd004a0a6410f800e858b03d421c8427056e0bc407b87910c921e3c2428662856f017407b83ed056e007c07f848500d10ade07b8417019a19c4939421f8c7e0c9410440f581ee105c12e8df30f161e3c3c88d1307da2a6c1be81dd01021e3468a8781189a1e6c70282c7058a0adc6c780f5019a07a414c8c0f07aa087a3cdc7910f1619245b444179be61e443c58df902c2363c20b8c4d2442130420a44179be637e40b08d8f0f161e4421c842705d61304324860c82c31e443c58439084e02cc15d82e9189903de6f987910f1610e421380f71b1e105c17481611bf1105e02e878b0f1e1e4468983ed15360df42bc81dd0f1a34543c0862f0c5201dc20b8039003e04f400787e70f5e233c38c86d90dba33dc230c10d0a71105e03b878b0f221884213843b01ee07545dc8d8f1bfa37cc3198439020a105c4d382b305e202dc321929c81ef37cc6fe8461056603dc06687e9004a0a6417082051c0a08cc10888110f36228c34f40f7816601743c5878f0f22344c1f68a9b06fa15e40ee80810072007c07f813d134e019c03487e3046611cc3d582110f8e205407b87a309b2215c22b47e9884e10e417582b31be637f43c8878b0c864a74254860d8cda1ac2230c0731be61e2c3c88c4d01ea105c910864305f719b435940f581661e2c3c787911a260fb454d837d0af20774040803901fe04f44d387e305f61eac3e380f4882f017406680250532003c104832104e9033669a8df30f221e2c21c843504b637bc11b8bee80bb1e2c3c8805d068a00cc06580cd19de105420b8dfd0962381220bc78b0f2201741f68a9b068a00cc01889a8868b1e3c3c88633087610e4082805900ae19aa0b0c2bb189901763c587910f1e10e421389a7068a0584015802f005a017420b8c4d25360bc220bc78b0f221884213843b03aa2ee41f68a9b016a26a46c741618f161e444d383ed153611840b08cc50092105c30687c98f221e3c94d460d9a5a35143c8878b0c6618842668d4d096e33ba20bc031135234d20b0c34502c21e2c3c889a70f1e344c1f68a9b06fa15e40ee878d1a2a1e04314843b086a10bc3f480b30062183467784d9135e313406b8bb90be61f2420b82ff181e03bc63186df02221c645a088c503521ecc0a588408f931e2c3c883ed153607740408435084e03e43e483f7103d26be3c5879107da2a6c0ee8081086a109c17d80f90f920fd440fc369051d18363f4803101660d143c5879107da2a6c4d381610f1e344c1be857903ba02043c68d150f02036406d8bb9189a0fec17d87c901f203d430684df026a05040e2843f100233dc3d986dd118a1c623e4c78b0f1e1e44689837d0af207743c68d150f0210d43e387c90f561eb446488470e32107436f83d518c603bc60747e98f161e441f68a9b134e0d1423086330cb2188426383450f161e444d38cef09ea313420a80b91b5e12c46d144f58f221e2c21c842704320ba417886750d611186005800900061e443c5878f0c4210ec213803303aa2ee432284610cc6340c9bb812719de02dc6c743458f161e444d3800b0012000c1f68a9b03ba02045f7804706060d143f684f50f561f1c07e80f509b202cc677937712e513d618180470f161e3c3c88d1306fa15e40ee87e3103204f427a823d041626a227ac00b0012000c3c8878b0c4210ec2139377006633bc69681d5016e2ee21a2c78b0f22269c5f7830307da2a6c023878f1a260df42bc81dd010200ac017802d068a03f43e387ab0fc626a409e43458f161e443c786330c42136467784cd0c8619920b0c78b0f22269c005800900060fb454d8161068a137c26c84e3028233bc66293770fd22fbc0238d31005a13d23f4c0030f221e2c004800b26ee1e3468a878f1a2618cc310805d12e610fc32c80db19ee131436e86b3103e37820b0c78b0f220fb454d82fb06060bfc6268bef181e08640b08d31005e13d64d48dbe868b1e2c3c889a70012000c3c78d1307da2a6c1be857901021e3468a8439086a26bc01c8049008e33145f789b304b6058405584f50dba10fc67b4161807210d421c878b0f22011c5f789b304b607a43c78d1306fa15e43c68d150f0205840778c630dbe1fa41a249b38f221e2c310843b084e00c410c8d8b03aa313405a8bb882c31e343c587911a2a18a421d8435085e0f5c1e883cb1682318c65881a901de058401882191772362c05a8c4c935f077409f80fd0fc6232c3e349a98f221e2c3178621086a109c2b08369130f340c094828e88cf166c68544618f221e2c319843b0872119c017846119de041466289a7009202dc69649738f161e443198439087604144d3862109b2131c67748398f6220e2478c2c11cb520de478883692d3076c0a785e9129338d40cd493d913a1f9a472c2fd0d8922367298e6d057a3a3a0cec3d70339220e3c8878b09ba134c677441b8dbe106a43bc7910f1e1e3437c863d0d15) (ReplayFast.packedGroup 6 0x33e0a88e2e819b0334496808b12a90336042808715b1031623f844a80bb1e443c58629087610bc02e80c5035a2d02063c66f0e89031602e878b0f2218cc21d8439086a10bc21380cd018a041c99389a71536031c0a080851a4e04d46ae40c78f161e3c3c88d130872109c2178435018a4c9c54d86330876017408389a70f1a345406380cf0dba1b7c67b8c63087e33143f680491a4e020c1e68c0e819f1e2c3c787911a2610e4213842f086a03149938a9b06fa15e43c68d150f02178a063c63300ba1e2c3c787911a2610e4213842f086a0334062932715360df42bc843b020e269c3c68d1507ae172c0ed87810c5e188436c83250eb2238c3d48895118e1c542ae8d030a9a15446bc8d4901e61862062c78d0f161e4468a878f1a261e041f68a9b0af20df406286d90bc503160ed878d0f161e4468a85cb07ae00e420b8cf7058603140cd805d0c6618bc3148621087610e429c8023021a031c0a08449010a12044d381cd02060164262800f19de01e470d84b11c45031e3c6878b0f2234542e583d70072105c67b82c307da2a6c3c78d130af20df420d862f0c5214e40888c63086a10bc086802306a6076c062819b019a0174319843b087210fc6628161019e269c18d8103196200ac007806d00f201ec06381fb1c2e313412f8c0e818b1e2c3c88039082e33dc1f68a9b0f1a34542e583d705861e3c689857906fa106c0888c63019a1e0431786290ff21ffc3d487af10ba23ac07a86d90a7203140a0843f198a033c3ab831b19621ca468585091a06049c0688478818b1e343c587911a2a172c01c841719ee0fb454d878f1a2615e4317862901ea1b6429c810d00461ff43d688750ff21ea444a81db00ba1e043198621087610e424c84490902119c04289a7039a040c02c84c5001e33bc44180c50c3217cc5dc4467893218cc310849b1106073426240f58ff21ea4463878b0f220fb454d878f1a2615e41be80f48837076c20d42c38f221e2c3178621087610d4213814b03a22ee40a782c31a15105e3c6878b0f2234541eb85cb0f1e344c3c0862f0c52188421d8435084e1b742b88467029607445dc814f1a1616c42d6872309f61d5447387ab1116149c089841688cf1e2c3c787911a261e3468a83d70b9618bc21d8435082e15c40ed837d0226106e09f86c103310b0e1618417828a2a6a161c78b0f22109c31080cd087607445dc862f05850f463d5888b0a550b0e0938d0301ef14242ae40cd8f1a1e2c3c88d1507ae172c3c78d130f0210d421780cd0f52238c07b841b0eb20b0c63142b780560dda07bc0cd0f52238c439878d0f161e4468a83d70b9601743c78d130f0218cc31786290c4210ec21c80f700420adc3ac87570db21b743918cf707a205040e685390902131467788830936123c0428d0b134e16c4081805902c50f56086800e87a31e443c5878d1a2a1e3c68983d7019a1ea447185cb0f021d6436e8cf7087e0ada1bbc07b001d0ade07b82550fd905863c8878b01d6020c607802103f60fb403840f7819a1ea43fc878d0f161e4468a85cb03b601743c78d130c6610ec21c8107134e0ddc36f8c6302c206740418c0f03f61fb43c58791019a1ea415b80f719ed05863c8878b056e33dc31984390876017408389a710e61e3468a85cb02c210fc0a0808509be126a1bbc7910f1603343d488e30f1a34541eb85cb0f021d620b0c78b0f2210ec21a862f02922a6c0888c630c6610e402e8107134e33143f6816103f6020c60742b78f161e44471878d1a2a0f5c2e5878f1a261e0436e875882c31e2c3c88633087210ec02e8107134e18bc21a8d270092052454d40f783fe1e2c3c88633087210ec02e8107134e03343d487f90f1a34541eb85cb03b618a4310843f028202140cd8d6b029649446c385b108cd03363c6878b0f2234541eb81db00ba1e3c6898633087610e43f088c7019a318c1f68a9b0af20df409e813b0072044c0838cf7134e011c0248bef198a03dc0f481fb181e020c17f843f0282137c41640f78f0210d421783530db21c62066c7e10f161e443c78d13019a0fb454d40f58f021c62066c37703b615e4088813a80bb1e343c587911a2a1e3c689808107da2a6c0ee857906fa0334631816101ee0584013878b0f2203d45dc805d07da2a6c0ee8629087610bc0d4814b00ea059415b800f196223840b383f10f66342c40085e903810ade3c6878b0f2234543c78d13019a318c36f83d1004e01743c0807502ca003c65881671a1616f4394875482c31e443c583ed153603d45dc81271a060334631802700ba18bc3148621087610bc2ae810d001e01cc03a82b7022237140d88d8a819b033421a842f03fe0d4c06686470f161e3c3c88d1307da2a6c1be85790f1a1e0436c86d10e321be40308663118e1ea4439847f064a10fc20b831d02c20f5414744178f1a1e2c3c88d150282171c02e8081255625cc24d43d58f161e3c3c88d130c5e1884705855d10350c963c7878d0b6d0b1603a800e81eb03d402e9269043f188421d84270212074207bcb410b9604440ce86c1027503d621d8073104d03363c5879107da2a6c06680f501ee0174013800f0f1a34543c78d130c5210ec217816118c61b7c10f8de10222042415bc1a91681087e1f680cd0f161e4454d80f501ee0174013800f02c21e3c3c686fb0f221e2c3178621086a))) (q (ReplayFast.packedGroup 6 0x18e4319862100e2192426347cd9baa1f3474147d78c9a0baa3e6ce790f1618cc310807300ea132c6cf92bb24a212d461c87691d0d1f2e0d887c981861f0e000925d0f8501c63c8878b0872109c20a86b10c960ba2037c071000601ba3e3c1db02260de409f46ed8dda18fa3dac3e702c914963c485248f670c4408147b189261eae92388a88f4717ec3bf479b98364954621475789f20c6408244ef89de173c31b474f8f121b0a0d6c6f70bae1d920b2c1e30359032e06581648e2f10f41a382b08aeb0f5c3ab45138c12104c3bf44f580461f5a0a3c383028d13762be85ff09d218da230c66d0d750d1630c8861038906a600092ad02a905261be85790c32217c09d41478b02051202dc05b01661e343c5805d0f221e3c3c0843b0c6618bc3148439086a10bc0d4814700e601e403d81ab168a076c230810713560c1c27286b9116e22743e580fb01f2021466a834502922a7c0248113198e10fc67c4461891a19ac33182550c7249fa1a2c05b0352051c0398d5d09ba37843c6878b0c5201e4217843b03562d1403d878f1a2e18cc3178439086a041c0a48d3113562a7c0238049010a020c5f88cc719aa304421f9329068906a626e878d0f161e3c68b843b0c6618bc3148439086a10bc0118027005206b4083835302922d144d58c65153e04446f08d310dc6012467c8441198d051e0d4800f086a016c018842706d2051a0b4c1690425051e3c5878d087610d402d862f0056051c54f813d191e144c20dc62f0c4215820d4c1a909ba1e343c5878f1a2e10ec3178435083637842468149153e118467c86e318ca0c7410f8c8f1b7e04945de41a980161e343c5843b0c5e18a421a842f083612340a48a9f08c233e40898b45035206b2230c4dd0c5e18a4230441b89ba18bc31484610895105e16c827c87db105c20d405b80b611fc1f6445f80ee003a09ec47f02790fb602d813d8f221e3c322866280b71e343c5843b0c6618bc3148439086a10bc09e81051356016c0a481ad153e2d1427a81130aea33e422f843f03fe07341f6445f8f161e343198439087604f408289ab0f221e3c0ff845e89eb357469880ed1b15016e3c6878b08761884213805b03aa2ef202dc78d0f16016c0408633087210ec09e810513561e3c68b805d0c5e188421a8149153e009c3a78cc709ea011c5f887171b1602dc2638cf289eb04f43c5878d0c6610e421d81051356016c317805d0f1e345c040843502922a7c3a78cc7004e1e446968d451a6202d405b84f50e2e31446798d4d0d5a19923a7c57909ca0c1c0ef804901fa11e438ac7cd109a219202dc05b004e06a621d8629085e06a403a87148e8b042c162471789ba1e343c58435085e2d14089811119f2319421f835303f602c22bac4dd0f1a1e2c21d8629086a10bc0d68353168a0444632413d891a04f227ac78d0f1618cc3108693096e1334679445fa5360fb631986210872109c27a434598ca1b8c67c413d8f161e341f68a9f198e00e43c8878f0cd6095409e878d0f161e3c68b837d09ba01743c08435085e0d4c63283450e8904f63c5878d07da2a7c3108427087607545de813d1bdd0d163c6878b0c42109c21d81d5177a0cfc6df813d8f1a1e2c31786210f45016e3c6878b0c42109c21d874f03aa2ef40ec802d005e00e402e878f08be331c27087910f0218cc21c83450cd626ac02d8307153e04f4361869309eb133417884f4827b1e343c5878f1a2e0df42ba805d09c21e043178621116622dc45a889d119a1f944318717027a11dc2a9879a8e9f1e343c5845f198e10ec319862f0c4210e421a8427020a26ac3a78035028e075454f8bbd009234b405a87c905e231423a7c78b0f1a18cc21c843b020a26ac22f87910f1e1884213866b0f92133427a821905e113d63c6878b19e6017462886990e9d117e319862109ea117c263474f8f1a1e2c679879118a2105405c8dae89eb1e343c58cf30f621d3c3d589ab0f2210ec3178621086a109c0a381d5153e2ef405b8d2d1b5e011c20a8bf10cb213d23d8c74f00ba135c3c5878d0f5626ac18381df0f0210ec3108427007207545de80b70d8603ec3d7c8b70f5b22743e547ab887618cc21c925a8e9f1e343c5805d0c5e188421c84270d261a6462882f10fee088401a8a9f0e9e323a07cc30709ca03e23d4c43f0e011d5621d86330872041c015810289bb137424687548f47049c3cdc5611a0d1d563c6878b0eaa0fb454f475589ba1e3c3c6878b198e00e436c8d1700ba1e041be874489bb1d5423f87550f1a1e2c3c78d170db210ec21a862f02922a7c1be87810af21c6446488cb116201743c88621084e0c942ad86d10df210fc66a84dd0a26323c1b486470cca085c4728c508eab1e343c784350f2219ac331863b0c8e1bec07787b48e9f1584289474589c215d43a747158212003a360c5cb033a15c43ac45b78046120422445138f1a1e2c40685131a0d06662e583d70eb206642b8c8eb0aa322743ff4527890201b2289c1291c1505860b08b3d1612054c55e416182c22e3c0a78cac8937191431f446782a638ba20dc78d0f16031a20bc78d0f1618a431085b10b5a19bc3698742879b1ec4404437b86f60b0e96786c484bf132c0a0416182a205345da41418c8a11fc23640d18f16034457240f59cca384c72780f387360992068c78d0f1631446248513184d) (q (ReplayFast.packedGroup 6 0x1e443c586c3185d035606a884291c70a1c13240d58c8e0352469cc6f0e0a337a464ce8b0a9a37f2459c5490aa63802458c00104ce48cc3cc47ff8a96217a06ac0d50c8a18e43c5863b0f1a1d0c32188b107260ef49288e5309621ffa458ce5b11430ef492848839d52152c70548758e624b6428348738aa6217a412c8250e6220fc46f486b842a219e1aa833690cb158428c405f80be041a430c01110bf116c428c00110a2235c3ca485d91ae4b1a06ac0d51087190c32386451d0610e42138435085e375473c86330c5e188473684c5096237e42b0836906be154c637482d8f1a1e2c61c8c370e4e1c9495340d58c8e0352413c7690d451e6e3c7878b0f351b0e671869719b9035606a86430f1e1e2c319862f0c4210e421a842705d6209c32284c50ac20da4361882d0f371e6c42187050e06305a421c78b0f1e1e6c1478707188d20b621a842706d2188431785610f1a1e2c9358e0b182a30e461b8c2f0e4a04ac084880d186205cc5b546c3886a109c1b486210c5e15843c5882d111a042440686c3057a01743b48df30aa6338a361c14b0f221e343c08d211cb6381415a82b906be154c1478c83190e31bc3b58725095632043618173115a210c5be485790d21a8c420c8d7114120b675982bd1cc1209e3c7878b0c66188475a8e651d7e0af432284c51d3a0d6461a8c390e0a1c0c40fd2a30429206e67e872719fd203631d8809886a109c400c369066d1ffe31c87910f1a1a24345849904fe376a07ac72b0e52016a06ac6290c4210e42178427078216c407a80cf1d0e385c2cd86431cf21ffc32682eb01aa3a0a3ffce790f1a1e2c31986211cda131425887e784d633ac3938ce8819f191406786430c5218842d8842f084e0f043c58633087213143f3826b0c8e0bac9358c21184e1da43f647e7885e109c1e084390fd20e6c32382eb1c5603563b480d4819f190c2178427078218e43c8878d08721a24345849926aa09fc1318823112221bc24980cf0fae0d6207ac6290c4216c42178427078203d47438e170b36190c73c805d0fce119c64c47e78c661884932446780ba1e2c95e872719d503d6159842f084e0f0431c87910f1a190c344868b09324d5413f80cf10de224441182650fd20af432380f487db009c224426b8f1a1e2c64c8c9d0e4a326a06ac78b00b631243948c2681a32fdc34a8bf480e318e43c8878d0d1609ac06880b300e2035431c87910f1a09fc344849908ce0fb4249446784d603440598071096a12cc3228e8e87db21bc448882304c60b0415d86471cb5026621c80b3084e0bbc3148621085e0f042d883ed0132307c64c82c10fd9026631486210b6210ec0598099096a1fb45c380bb18410fb631486210b6210ec05980990f1a1e2c3f482c1096a0fb461c8c3718621c9c23340d18fce03423fcc64d09891f9e31986210c8649923cfc8d7066e203c1aa821481a318e43c8878d01a21a2a138cbfd0e4e302a068c0d100e601d413892510f3d09c6068807300ea364c321826b01aa18a4310842f084e0f042d88dbb04e20e6c2cd8c9881a3190c13f826b01aa18ec31c87910f1a1e2c34484990fce03443a187410726163c3fbd25704c9034621c826b0c86109c06887bb8c8e0baa068c62900f21884217826b084e0f0421d81ab0f221e3431c86890932190c13f80d50012033c43788671122234c41187bb04ca074407380eb01a21fdc6b1839b1b0d1fde00c809081a337141cd8de8819f18a431085b1092a124c3f680cf00bb1a6c34c805c819f1e44068869518462b8439580ce8fdb388c2cd8eb48fd3388c1cd8eb48fcf36bc3f38493096219146d147e784d6035443788911046098c95d879f8c8e3662135c78b0c7618e43c6826b0e8609b43cf47e392ae260c05d893284d7190c314807d0c4216c421d807b013201dc21c86330206109c1358271096a12cc7118eb51d1e166c32682f10f9b1f3449d80bb12bd1f3605b80b916dd09c63c58439084e36bc6c98dbb0962166c6d1864d05e236dc3b4805d0d323122135c62100f618cc265862900fa16c421d8099085e01dc0d5843902061e343c5826b1c4635f46d78eb50b3633a45908ceb131a2e6c3938083016a32646008269186109ae314807d0c4216c421d807b013210bc03b81ab087218cc08182711b7638bc3cf826b04da0fb43e68975029a24823e6c3ed016a2b740a78c3087db1e443c58ba3173a1a5c5b5427180fa18e43c7878b086a10bc1f6859b0b2a387c1928e2704e2016c67886df18b649cc1a942718f1a1cac39292bd193609c461b43ed8f221e343c58ce519d233ac34b8727186209c464c40d58c7618e43c8878f0f1a18cc31087cd0d1212643218e7901aa367c03f84cb096a124c43588bd11020fb474387e31cfa0c9437c8e730a3605723f1c7e30f1e1e2c02d86db19e10fb631d86390f1a1e2c3a181750e8103563c8878d0c721a243218e790f9a10e421784991ae218ec3c586330c4210d421380791c2e0354727864d1cda131474184b1092621b445387f10fca0fb43a083930b1e49f45a947e59c2e1e2c31486211d0e16c42cd876919d50356314842f08761f3403c81ab1c2e190c73c86210872109c105925105d63a1c1e085b10b3603543f1c7691d05035603c878b00ba03440b0869901aa33aa3e6c439086a10bc213807300e20bbc32387cc80e3) (ReplayFast.packedGroup 6 0x12c413583b90f3718cc4ab8621098a016c3cd929c80bf18a431085ab12ae3ad474f859500bd278e1dc81d093bb01ec16c803101d1105e03d841693b319dc40749558c66188426283590c4218a42d6862f0ab23ab43c089551c5d203e369863e80e301c43c7878b101d275e02d841890df1cc4978886e93a719c4150827a93a336dc2a98d8e9013143c31f453d8c52188439185ab0c5e156429e88088f3b1e7400049cf85b200c411849bd8c5e18842ac89570c66131444186290c421c8c2d58809896220224d7c2d9006218fc19482308fcf0044007426b84d603d43c6878b0fcd119e07a8466900310d421383b9021220024d4c1090c5210bc145817f01ae003c050816492db03b405f49578c661e2c02d87910cea1ac431086b305c2131a496c05b253923c62cc850491771cb410a47c591221f1240bc55308b51f963c6878b0daa206a381c5990a0d0a3e7418eb305821f920b5c817092e20fc43840cf96fa02dc4b6409d974602d44c840718f1e1e2c0389253051d01c6381870918e5016e323864500e2027431d86390f1a1e2c32180cf00b616a43a0405b8c4218cc02d80b3099a10e421382e911e20dcc0b587e59d7e20b4741416b8c4218cc02d80b3099a10d421383691175033e02d80710c8623c404e863b0c721e343c58373019e1d0c3a0816b0726163c9538e4e819f016c321837300e223c43108633016613340678e790fca3a0a038c64700e11e663cc800080e3016c0598439084e26bc03848db9c7a190474b48bb982a1e3c3c58c390e0a30d2038c0710c7209f41dc86450c4218bc2b0809d021a22ec310863b0c5216c428c48d388b61c3c42a88bf914e22fa450c8a711b5027632286470139203e4698ce28f37188431485af0c5e15643c8878f0f160acc1bd8781125a339c6728ceb0e061a5c759437b8d860dec75a47819d3a26a475f453d939e39821b9c4b513a1027602d80b30c7618e43c6878b0c6618bc3108439084e156404e8e9b1cc23aa43cd82e90c86133475984b70d8614f41b988a10e850dce3c6805b1d060aec61b878f186a1e2c61c8781085e109c75f87270e4a307c9598c31078205b440e8add11ae203c93686db06e6178a3cdc09d1d36016c05980710c7218cc31486210872109c45d8ebf0c861334178827d077216bc4ab437b8f1a1e2c314862119c6338440487270b5e0ee464b409d8c5e18842ac805b016618e43c8878d0872109c04e82e90c8623c43cd835513a60dec4de89cf24da203c46b881d24b2098a4e9c6210c66016c05984cd0f221e2c6178c41188e1a544e8c4b31d1d23c647882bb058e39e2478c8f11c9d273e72985491cad26f673985491cd926ce22d92351039027602d80b30872109c04e89af8c860bc24d4c5491d59027621a842706d202724bac6210c6602cc2668eb51d1e0dec259880886f73a3c2a48e9e813b1884314807125ce18e413e83b90b5e18bc2ac805b0f36027434982c71ca60dec732409d80e24b9c31c827d0772016c3218eb51d1e12cc04e405b8c8e191402d492d8b2a166c70f405f9d3e3acc72d862f0c4210d421383690aba017c70240d5821616aa02dc0d500b622ee3c5863b0c721e3440dc3bb0e85016e06a805b1175203622d86a11086214a404c78d0f163384671872519b51c1e3c6878b103603d465287251945016e3c5862f0c4220242ac805b02124ae4321880d1d1e3a743838e9a914724b422d4843917a228a406c05b1012210c32192b9021218bc31085590c6613144068eb31c563aa425889558b2e336a406c05b0c8618844048843021225d495c862f0ab21e2c406881b246203d43b48ca4901b203431c87910f1a49e2406c64300b6087c005862100e218cc26280e88e0f3a2c70d8dfd0ed216642a68cfe80bf0d7c2a68c8080b7016c31c87910f1a49e4406405b8c5e1884404855900e218ec31c878f0f1a1e2c314827d077216bc321805f1d1e3a7474d8e8b1c361da42cc805b19fe343c383828f06361bec3aac6db1d2d017e40480710c7209f41dc86430c4218a42d7827900be25d21bdc78b12aa396a04ece9f256a388a02fc62f0c421564038863b087618cc21a8427098a255c02f802b06d2074442183330f3603940778755013a0dec4d48e5b00ba1b0a4d4c20d06be2f7402e8e0480bf01c43c8878f087618cc21c800f2556017c07149578f221e2c7598ea9096216544ab497586b225d24d3c595130f497c24b49759d7e3ab471788d58b2e4a42404c6390f221e3446a92790c76043440448d58c76043420d85190c521884038863911a925ce3b487308887110c28b495f8b36125a4abd22f186122ee6d18dbb0f1618cc3108439084e36dc45d89571b56152432182f11b5e13343b486c300ba311a40dc78d0f16206c65049579b7622ec06a80710c7618e431486210872109c08685190c860bc446ac27d077216c245dcdb71b46035403886390f1618cc31786210872109c2ac864305e236bc266827d0ed20e4c45d84b119d60ee42cd8d929177016c29d863b0f1e1e342c785090e621be446a8db311ae22ec36d870a92ab395c70987690a92166467f492d90a623963b488bd11461a8a464c7a1102922ce75985531c090dee14787910f1e1e343c08c8718de305c6428c8316fa2bd45e484d707fa0bf40ec83d706f5220e42188c91d35210e45988828d87))))) (q (q (q (ReplayFast.packedGroup 6 0x384186810698ff12c42494c778aa6005442f4c738962217a637c605098931b62a68a1c98d71b345e34c65a5520992631c185012631663de879898ab02e407d4c4f8ce64a4a626c5a902162b62515c27f1455278e4f18264988f1e743f8815698870f84184843c9883192423648799c3e387421e44b9897221e43a74c2f8d9a1bdc3a34c2b893216da611d2a904c50ede36a834b076d30762a98bd298370e2460bc5870289304e19c8206982322fc4094c0f869e081a5f7c64717dd302e9ad8718838f071c1b44bfb86aa084a21dc9f31132126443f8449246a10ea5fbc54d06be04ca5fac54908b12fbe122822c97b315345e9c35f14392f2e28d8504978f0d3c1994bc589e61eca5e1c255090a199a5dec49908992eee01a8033204d29b653688708b4714cc2d14bb9821a0cda5d6c7a711552ea62499247118127ae322847f13d52e7601a803320712e06258881694b3123452c40b18566099a056c0b1000a02b25bcc7470e8610343d14b6f870a1c8225dc4bb14cd2da6086833496cf12cc453c8a708ad2d96159821496b3054c0614b5188fe11225a7c53308992d2e2c7853b15b12d1e1c7872096370964390474d8e9a2252572c4730891168e57285168b3f167c2d186369613175c3a34afb8a661454572c00708992b6636985188497092c1164ad7802a1e72567c4b1092621a491a9222957b11cc2224a9d892e2a6e97d850495271d9c3884a8f8a3629ca542c64705aa2a06124822c834305e40f181a10c6d29fe290850293eb165c4fa4a77a5f6125a53ac7c5104529ce0df850294e300d452b4a6d8f4e098a534c0230902112a533c47b08d9298e23f844494b70b041314a598046112a52bc6452505114e258845294ab005c3d04a538066401a528c35f04291e6e3cd8494900f201c20e4a4d8952292e0d780e89493163c24b4a47917e2232522c2bb0429290e914826290f712e443d8894948315fc3904a3788e6146c22548678726219a519c0190f4128c636a8b66945f0aec13148f591ea1dc2516c029110a491c400c597100128ae1198204945312cc91f8492944b112422684730a36288e22c8a21a516140a50ec135002a286e09892bf0f39285e3d288710925283e00a87a4876f0e9419a43ab87560eda504c4f302090ede1db843c940f1ccc31f4a058bbe0fac0b244a389461132501c40b03a9280600a87a093ff15242a690ee93f71d9c35d49f9892e14ec254847093ef165c236846f095214ec4fac49725f622624f9c59725fa22624f7c2e7045927b6159826293d712a4236475d8d9a1d743a349e981da004c3cc87bd0121279603a926893c709fc10448f5913623d24b4c34f1195235e014844c91971b541de88bd82120cd245ac0290411229e249889f88e61264224485d90ba1e5244ec481005e01a2385c7670e1522662cb8506912f12cc22d48918e9e1adc44a488d8e22141c3b3858f0e911c5e1f087168133097404c414983ba0522360c1db0d81178e3c285e28a2716fc4b444638f16144a0ccc1db03310d6e1ad84628f8f15cc3e345758f0a15d2431c05f111906760ed819c909b0e1c98c47198f0e1c620cdc1db03351dc63c187708ea71e143a940fd83be03f235fc7890d7d1b163c486c4827f077409f413b83ba04ea3acc7850eb11d463c2875090632134418483f913a218a403c89d100d1e9641f87a48feb20fc3fa47df907e1f7a3e9c83f0fa51fce44887f28fbb22443ee47b991221ee243dc8b510f520be45a882e905722d4415488b9196222a3f8c8a70fe11f4645387d08f7b22f43de47b791ae1eda30cc89f0c31225644c86189127225c30c4849912a1862423c8930c311076424841c8f27211c20e40018f2600023d2c7a500011e563ca8000838307640e041c383b2070a07dc1df01f507160ec81c48f6b138429240a181421ed23d1c78b0f4506b63c681ac8f67079c3d949d78052112a07cc1df01f11ae63c486b881df0e1c07749d3804a4b4a083c1e7020d04060f38100820b079c082410383ce040a0d3c1e3034d06960f181a48357078c0d541d583c207520e8c1e103a1050e0f28142828b07940a2477f8f161dfa390c78f0e41073e0f081ce83a707840e9477d8f161df23bdc78b0ef51de63c587788eef1e2c3bb47658f1a1d924dec07713a51d5e0f38756828f07940a349a987ce4d524bac05f1cd9211611e841d108a206646588189097107430c93611095255e20e884d1095255603980ff0155200624a850509324a623f2c4970f374bec28344cf8a92165494744c9858e0b048d742f3899e187c26442ed85da108c17947818c4218cc2668eb31b5e0dcc038405f8ce2275c02f453d80e23ae43208e4880bf017c33b87e4887711cc22c437b8db6397a02fc05f12ae3a747478e9b0ed218bc31085591d161e2c31485ab0b2a220c67f405f887601ec31989570c42131402d878f0f221994331805f05b200c44ee80e300c6087c955405f8c420dec3198957098a18f4400805f12aa14f4258879a86f70dec21dc62112ae10ec31484270b561e044de895500fa0ee408481d503011e0631486210b5618bc2ac8eb312ea36ba1bdc9570c661884262837b082e277421d8621084e278a1bdc6290c4216ac3198957098a01ec317855900be27943c0895506b20ee41bd89a904f5279631486210b5618cc4ab84c50a7a) (q (ReplayFast.packedGroup 6 0x10140ea4cf381d6038a678c30f07b610f2677c59b0e61339e12286470cd11f4e28287d3110d0886018822099cb37b46998cdf83ce0794016802119bd33860f081e3077205da66fc24300cd25760f381e104430b6406f40cf8a964a3a020c1e71316078449c80bb12ba337409280cf026a10cc2128369042e088411186ef08e2010402687a510b211646eb4cdd83ce07840f28a79121602dc4ef4cdb8dae145266ac02907ca1a040d6844c99a71a2c34683e50bb7176c3b24cd18c9a11b2665c61f0c4e2ee41ae85ac998f180c0e74c858266116c3efc7df10b1317636a8334988710142fe817303a1309e1a78330984b1b541994439820e0404186843881ef15ec07b4c138ce6190c5a44c058c022f4a5eec0e701c6180c205807903a12f4e206877a8b1b16341c89308971f0c640834b638b1a05125aec48b0cd10fb625283ec95df01dc13c840304f52ace3638643155210443584aa98c861b1c35a4a6d815e02a41888104894f19b42538a3d8d8e1a3202dc05b1885068602d81a08b3f016c2cf43ab80b60eaa277c05b09dd137602d84dc8e2f016c38b484d80b6213231bc05b0c6d10f602d843c93a30f8c60249b5852a09e24bac7090d4518be3178bb292ab317451e811315dd25260a78b06925b309461387251841236e56b92bf025922ce55981251381220e5548127136921de5518b6302a22d72431c0b7016a1ea2412c0ff00d11e4633b83bf04f51e3e0cd80f910b61ff23c6c02904091d1600f87448f170e6c13347078b364a5a0b4c55306be05a2377cb5517ba02dc4a2463388e6115a031c67700c518be655814d1675111e03e84468c53166c1cd92a68c4301dc055453d803e255221cc07b04f110d62cb8504885f00d41174427835e0acc074441b8ed221d21acc02b02c50c96016800e843329d406141ff8e4a2e3a0e6c47309664be209ec03508dd03be14c802504090176010805c81a3076c1e9808b129101c61e6861880bf008c224405d8486081202dc05d0566016c3c8878f0f1a10e42178427027a198c02f848d00e21a2c344827f094a0ac40ff82eb0f1612a406889751a8a32146ba40d1887210d42178427125a37546b58c851a7501c602e8439027a017c213866d05d607fc03880ef11b612c40688e4281df1e3c02d87910cca017421c813d00be109c33682eb042e07fc3198621098a01c420d853c80e304f402f879100b61e3c331848d0cca01743c686330c5e18a43108439084e0c9441286ef01de4ca410c8217094a0734344855905de131433792ab064216ac44187071d7e0d64038478b80b61e443c5860c909f08cc609482d8cda18fa3d4ca6d09251bbe3c7878d0f521bba412c7910f1a1a4421f88768fdb126422247e98362030a3dcc82504cd1ebe16382108f3700bc23747818ce218fa3aac671054201dc13c46c3821a1462233c237096a2efa1b9c56b10910bee35c87af01f10a3e35b86b884d7492c411421f8932146c46b405d827a0172031c07d077e09f2030c3b904f90176030878f0f22016c331848d00ba0bec6a68e8f00c6396a07ac5950f350266464821280c738146ef8eb311662f4a030c2fb00ba017c73c878f0f22016c33286630c661884262878d0c5210e4217842703fe390c03083731b5e00c404c8d7d00c60ac414380e30d1601e433787ed0fd216c41e08bfc8133017417d806106e636bc3198621098a087a030c2fb00ba07fc72180610f1e1e4402d86650cc618cc31084c500be1e3421c842f01ea0ac425280270d12113410f8105051e19bc1358098851f18bc310821b0ac21e0207ac7910f1a1a4421f887701a31904758405d8f22016c3c7866308e618cc17d8621098a017c3c68439085e0a3c02e81ff05621a44068849901ea0dee25892f881eb25d471e82871ae901763c8805b0f1e198c147848d0cca08cc239863305f61884262805f00ba03d41bd8467057a115c6a08d7110b213ae00987a488cf1e443c68439086a10bc2138dd51ad634ec0098457109e214c0b89233250e014c24984970932021c2c7868904ca19bc2338e6486f703d417d879100b61e3c33184730cca08cc147848d00ba017c3198621098a1e3421c8435085e109c61b8c35125a37544168e650cde2d241bd40f585f61e4402d878f0cc611cc3328233051e123402e86330c4213143c6886309d630dc61a866f16921d5202ec7910f1a017425889751ca635146ba80130422205440887b9248e48cc029826304ce09fc043868b092a19bc07a835889d725d4431882d1d390a3e3c7879100b61994331828f091a1e443c68439086a13ac12d428f8f1e1e4402d86650c660bec31084c50f1a10e403084a5004e1a24226866f043e041414789751b463a7425a82c110590a3e3198621098a017c31784b1013209ac10d85610d8601c414789d084d7009c66389e481331884217842719620f041358e87013236ea663c629085e00340548c058212089210fc03100e64aac10f80e881a31e443c580d0980700a418d820897f319bc5a440d1980603445fc4c0380ba1e443c58c030d2e3012662c02d04590bee02d87910f160bea658c5cd0b6132960148448994700d41184c9d85da0bbc01a830b045d01960328c9b871a4c2264bc5830af611a264ac6d30b52042c28b4c8d90a2115a643c33506660e4c1aa922a990b004c6114c8381d2) (ReplayFast.packedGroup 6 0x1a9e21b84250d4e1eea403c1c3100a1adc0f081e302f634740eb8437084a07944758a971a160c1c2b888070d26322411182ea91d707840f1817b1c5a26ac3218e208ae30c1c3a741bb83c22e1c65685f507fe06ec653830709ca15c40e188050d2f1adc362457183c22e1c21b8425016602dc05a8c9918421ab417741bb83c62c040dd8bfd0d061a146558c930b960f5c04285708377078c58081e102f606ec1e980830d0232ac2e585718eb215c40cd467f932a06b40f081e302f619fc34b863f0cf219ec0dd8bfc8cff26540d681e103c605ec716882d04ba0e5491486d903c2078c0bd8d1d085a10dc0f28a97167a18fc33f8d110b9606643ac811111d631842a8834f0336020404182b1181919fe0f081e302f6079c33e867f199e02b40668d60a45307840f1817b18cd1a5e0f081e302f632b4653863f0cda388434b8695254d319e71089ab8ed238a2448c30709ca22424d1c66d252526560f081e302f638b43688995134310cc2168437084a06e24cac10d0a66145a4bcc7690e21259e2528d60837709fc0f381e3015a3584043808315f906b60f081e302f638b40f3842d0c5606b44bc87650da210b40f081e302f638b40f381ad12f210cc21b842512f606e62ca8878835b07840f1817b1c5a079c21681e5124e24344bb89a30e4e26840dc81ad037626520dcc1e503ce24340f1892703c205ec0dc896692f704345b481ad0a2d25e64bc87290e4a25ea4bcc9790e5626aa5d8c255040928862a4893d9442116a3cbc4b505821ea20ffc1ff0e521c9c5da41ff83fe2e1a09dc2b303ce0784254813a8c3303946c841bb8226370209dc0e5027506e60888dc0836f00cc06f413b8172364207cc1b709ca0c1c425841d031206343d6893d01f206c409d41b7860e06da0a4c3070af20df41eb8149036f06ec0dc81b5083a1eb449e8bb082930f5c2e584e5060e15e41be884b0c3206dc0d9879701f206140a44b8b83c22e1c0f183ff07ee058463386310c4610947568b6e960b1b6438c49d583c2078c5c5814f160925260f081e3129126de0f081e303ca26dc0a789d4976303e40c2813a96732ce40a68bb0a44305342e58bb293c307840f181e513c205344e14807824a0dc440381c4a13707840f1872b0e4e18ba5c6c1e103c61c944a4c949171927de23f89f69ef3152453f44538962112c226847309324bdc229475d8b9e1d72702ce0520d93afe08483a306693af61d08335001a09ea75cc77302ad3ad60ed81df01193ace16c822c9d630b043504ead8ef6304c3bf40a5814a35c2754c311020d14de29a85370c6d3a7e33a82e104f933e625a82c719f13a7623784e908e13a6e3378748843308641334dc98e0616646e44e978cde1b343ad87469d1f1d941ef834b16d13a2e215842302e60f023cdc4810f353a1e25a89868c1318243bd4e8385ba0b3c21e44a3804e128a73ec1091cf30cd41bf833681970a843aa89bd094a009c31080cb015d341e20082091a0e081a383c4b10e0e488a739c52d089539b600f92369ccb141496c872e9cc300cc0704e5f804e4bb272dc64508fe199a0cfc109033d395e00380a89ca709141174e4f8a9a106a724c1e703c210dc21280e501c200c41754e458a92152c7044ce182123382721cd33046e37b271ec5f507fe070a71ac6d1066538ce0f381e50466011c0378d249c5f12a40704e2b8f6e1e52713c383045d388e1c3837f045d387e31e83e107ca1a3a073c025055a0822072c0e50012039a70dc3a30879385e0bb8e138ba60592705c485005e11b227bc06700da13dc3d94e059fe606c483f4e01927204944854dfd8966217a6fcc37f040d37ce03680670afa13dc31b4563860e13943a7455f8ac618742af4def8afa1562449c4df0b82224a6f4c60903a9379608686d71bca4c2c19b4de58dae04342058d0303a617f428c4de18c7a18e4118822f06660cdc201830b070e0d3421e4ddf8b0615ec23742a985560a9421e42a385460aa421e4dcb881a18043bf4dc587ca06b2602c4710d6a10543398c0493df00c432589ee9b87191c3334dbf8a96140a6ddc4f7020936de09a811c9b67090c010802d0c8e2fbc103805d1b5f08bc204837f00b507f600181fd045936ae13c800504093516323824507160e146a2820695df0a645774da385361a326cfc02104aa366614d820495df09e413d8aef1ae9364e2c4858513ad2f4e3028bd29b1f101c3bd4d8b8bee18dc2be857b13ad137626e85ff13ae15ec31b44ef8bee13ba6c3c4f3020d35d6012829901de358c6ba8208953b165454e4d8180fa09ea6bcc27b04f208141048d6707b235e26bac3d91ae935f633a82789af3100c6bac30b087935c62ee81649ad717640b24d6784120e1c1024251804209441034d63853200940778387041135762bd85609ab71fd44384cd1806a33426a6c021048635326a9c0310c960b9c1184d4f8baa18da6a6c20507c2081a6a4c2450c8e08146a2c003045d350601a84709a7719c414b842b083e09dc13d800500f6081412282f09a6b16542834d3189ce132a696c0b5009d328e3268ca280ab04d402a47e58b2a1f92693c24d198913be2be84ee9a4312d424b48a5917e2292689c64d006a344a1d4c3a904f5344e116827d04f21004683c38119e1341613e8cf104f1340e2058cff8c06075267ec4b519f3125c98180c299ef))) (q (ReplayFast.packedGroup 6 0x1dec0b041499d76027431181e103c610940a4877d1d5e05843b48eb682933aec691842d0c561d9404e86310c4610cc0f381e103ae078c21281e50d8e4a4c36b877b0e423a8c0b085992136329c6548b87160229744bb814919551cce31184250cde1b543a4877f0c864a02392c5490b2e072a33fc4b111a9186614d827683ff499c0d6c7cf000104ee0f081e31671027604e8e9703c2078c0bd813b1ac238940f381ff035a02b20ffc1e103c605ec09d8966835b0ab40d6413b813a04ec36a866f0e8e1d24311842503fe192c3bf41ff8cde281a09dc1e103c605ec708809d1d2e18c421981ff1c2a19fc09d849310d221c491a92250f4e18643d4876b145e0af46c88e2109821b1c3218e190e4248b230cc66f04fe0a1c7078029040a08cc10882b3057a3884363929303761ccc345413b83c2078c0bd81ff1c2a384404e861904fe12a43378437084a1c9417586c70c8604ec35847258952079c0f080e51552364425a8e208c3307840f1817b0952186404e8e971c4a1dac40e92250c82383c3928029247a081230cc1e703c20acc15d86188ed7079c0f08a2f04c6364415980e48e4b07840f1817b013a19bc39286870daa1d1a392c4a90cde1daa33fc1e103c605ec0ff8e1501020274337842d086e1264392867f0952123c2d182b10ed7329423f8e1909623884363864325261a2439986b08e4b09fc143868d1c1e00a4102865f194919fe24c84f51a6e385470880810866079c0f1842d086e19fc70782b104b608dc55f8085127d19fe3378ca508e611fc70c845710a648cc13182b3057a3884363929303761ccc34445a383ce078c4a9808515a907fe0f081e302f6027474b8e250cde188c21286d50e921dfc33786411c1e0a6c36386430277281c345409d83c2078c0bd809d03fe384204ec1e103c605ec7168e290c4610943bd813b1c2a19c40f38635082e36442d182b3037638842658769096a02722d1c1e103c605ec09d8e150ce2105c31184250ef6168c16d81ba8b4707840f1817b1b22188c212877b1c5204ec70a89bd1ac238b40f386351c421da425a88271152491c26584931322021459241ff8c4610943bd81e103c605ec09d8e151c5a18c421981e7085a10dc33f8d9100f63a7c71085a3095207fc0708595001600cc43c86d710c9168e0f081e302f604ec70a867100f609ec14d8e0f1c5a38a474f8e2104fa0acc41388a9248e10cc2168437084a125c24985950c82126443c8e250d9e168a33fc20b0c4610943bd81e103c605ec09d8e150ce238b433f87250c7619c416392931c411c9631d8e29252602cc3118635086e109471082f109961da425a8c388cff07840f1817b1c5a109409d8e150ce210cc21684370cfe165420c88788cff07840f1817b0c4610943bd867f05660b1c0dd8e208cff07840f1817b016604ec70a820b0c4610943bd8671086e19fc707829b04f609dc00282f1041208141198211102a491c24b8495095212643588cd50d1d19fe0f081e302f6188c212877b02763854338867f095212d471086c70d6119fe0f081e302f604ec70a89bd1ac215c600d898683ff07840f1817b027638544de8d611c5a079c0ff84b50962364470c807b1cc107fe0f381e3131a33ac64c8b210e4e020c0428ce918021a1c66441b983ce07845cd898d016a30c209dc1b90276188c21281c38ef606ee33686c7106506b63208e0e827706e40f081e302f638b4311842d0c5610943be81ad03761d940ff81e103c605ec7108e290ed204ec496872918a104ee0f081e302f63884714876904ba10cc0f3842d086e109409d82c1057a364470880e50062070c11880df045a16541aa800d00e621e46b086d70a320cd429d93290e2203345d441ff83c2078c0bd8e251c4218c42198e290e421da468786db1a2106e60f081e302f638b4216862b0c1e06b40dd876503fe06e4633842d0c56183c0dd876503fe07840f1817b1c5a06b40dc872b0e4e18c421985710e4234322b8c693085a18ac30781bb0eca07fc0f081e302f638b40d681b90e5607943938a95072a0e6468e81d706fa1b1c684830709ca4b3c2b841b9872a0e640f081e302f6389412e863108661c840dc87290db6343a0dcc1e103c605ec219842d086e10940f28d11153e345c1be867f0dae06e233fc437084a19fc0f28a9f1a3a075c10589a11772085c5f880470606211233fc9a305d507fe0f081e302f6183c0dd842d0c561d940ff8cb71c4a18c421987210cfd07fe0f081e302f638b430781bb1c4a10b43158765035a18c42198e290e421da43b5878f0e4a07fa3c7c1e103c605ec7108d1d03ae07946558b0714be32cc2df857911221b1c657467f8db632d2307c623084a1dea0ffccab0db632a20ddc6d1132a07840f1817b1c5a19fc0ff82b3037507fe0f081e302f607fc3218e21058226ac62441ff8c86079c0f081e302f6364407281c3245231220e1ce210c4618d415e87f91c2106ee0f081e302f638b412e81ad0db2265433f81bb072a0e6435381ff0ab202cc0e1860b0bea17cc59e8d0b19d61e3c35680831c42098c5d686a28ab310dc21282e90c960bba0ffc1e103c605ec71686310c4610cc2168437084a07fc5d98bb512f626ac43c8e210c92386471485590a922eaa0e1c6a703c6070c401856b25ba201c30784df09ca1d646668d09166e1a1c0cd80831811) (q (ReplayFast.packedGroup 6 0x171e66f8db28b7b01f467045b58afe2dba2d9c4f9171d164e03e87908aef043466d439187222d8a032c58b00c913a636b8bb889bf1b5c5b440a18bb202821f9c6d1069e309c1998393000e278a1f8c205000a09ea1e8c38d02890f3e363866486a30d4410143a98cee0ea21e5c4e908910f262998515078f001c22543c5896e0b1c40f439787423a0a180c40906d10b0e2da861b0b650a362a9845884031a8c4218810831f1b4437e418d86120ba20c5c3df0e6a1d920b0c0250401052634c874e827f1cec2fd877c8277188c21286430efd045604d8623084a1ce43bd40f9822604fc29588890fc102762e58758813702740f381e103ae078c0f281490db23a5c08a809b02761e1c0c5818d170e29744bb860f0af205842fa80f907a60f3c0c7818707ae2ff462b8cab0dee1a1c64f8c9307a2224a07cc09b03c206345c381e3013a052474b860f02c20ffc08a813b03ca29741be857903ce25dc3c386d903ae03e45fe82ff060103e604d818d03ae02740f08b8703ce25dc0c581e514ba045409d878706fa078c0a48e970c1e05841ff857901f2329c2fa86d90d061a143178c930b961d6426f8372831b062c08a809b0276052436c809d13c215e41be818d0bc618ba0c6c09d0136075c08a813b03160f244f0837d03ce07840a6893b03c6052474b860f02c20fcc0c685770f0e1a043418b9510ee02b404282ff1b0a1e4c1cd882b051906363c3830709ca0b0a0c5c115013604ec3c381491d2e1b6404e81e703c2075c0f181e51602249c4e18ab50af20df430781610bea062c1e383cb078a2b5459d8aeb0d0e1bdc58c8b291816224a0c5c18d03c2078c04d8ab5013a052474b860f02c217d458083f1022a04ec0f289c306fa15e40f389270f0e1b640eb839705fe0c1c0c58ad50aee18bc3428753163215ac26f85c710910e5e3c381d7060106360f081e3013a052474b809b0c1e05845808ab507e2045409d81e513860df42bc87870db2075c1cb909b0602062e0f181e7124e2c0404e82ff060e2b5434185768137052474b809d0c4607840f184250136062c395876a8317027404d815103c207940f18153135a045455c837d0af21e1c0f3891502923a5c36c862303ae10940c58aad09be16ec38c88cd119e1adc44d86b90bce2adc0b086c70ef9062e0f081e503c626b455c837d0af21b6438c81e303ce078448a88c7119a15ac35b834315761a0435c8ab6813704540a486d9013a079c0f189b713aa15e41be818b123a026c0c68afd0e32231c466856b0d6e1ae4581868112920d0e2de8750831b07840f18aab0bd2079c48e89b706fa15e43c381d709be16ec3fd409b83c2078c0c58aab0bd2079c48e809d136e04544ea837d0af21e1c0a486d903ae164c04d8afd09be1fea04dc09d0b2607840f1818b155617a40f3891d136e04544ea85790f0e052436c81d7031a231c467856b1136139458186810d0a252404d8758831b02744db811513aa0df42bc8b050291062e04e89b7022a27541be8579029e062c4a4859b03c2079c49881491d2e1b6404e81e30e32233435b86b917121a0434180ad170621dc0438d84831702744db811513aa0df42bc81490db2178a08ac1491d2e02740f081e3031606344db8115029e183c0b08343171a196c5c281131bcd196e0f086f516ea04446f3434383c2027474b818d022a053c4db86f1170a044c32d4115813a06344db8e970db207840f1860f02c20d0c37886f315fe2b9c08a865b8b36379a1a1c1e103c62aac1ff85e903ce24744db81e512922e342de875111c223a49a186b70ee21a4c35c8b030cba196c36d8ac0831b3a5c36c809d03ce07840f181e502a2054c48a89ad0c1e058439585e707e6063455d83cb0ea6238447493430d6e1dc434986b9156e197432d86db154106360f081e503c626b437886f315622a9c08a8de68317052474b809d0c46079c0f081e3084a062c4f0818d0aee1e243bd816107e61e3c49383070d720d0c45c88af0ad61ccc1e583c50cc22cea3c7c789013a278436c81e703c2075c0a683c912760c1c35c88b9115e255c2b5837516ee1bcc31792210eb11cce36c81d703c61d4c4ab8b3b06ea19863798aea868707840f1809d1d2e183c0b08ab507e2278436c81d7072e426c37886f316522bac1ba811511de4c3c1a1418d8316052474b818c8aef07840f18b37029a2eba0c6c1e103c6027431184250ef605844f081e703ca1b1c32e865b00de06341388047009a25fa0c6c1e103c62b2c0a68b568317052474b809d03c2078c307816103161ccc653418b83c22e1c0f1809d02923a5c30781610bea1e0c5c581e712ee079452e8b0103ae0c1c27286b9116e22e43d6818b179e198464880490aee03f40c6889a8317011c1bc80fd0316255a399c1e712ee079452e86c70cba196c5e786db80de011c138cd551aa21da46a54149885a18ac3998765029209c431786db0f1e04ee04e813b19511e3e21986310e4118be04e81e103c618ba138c149085a18ac3998765013a18c421981e103c609c40a8815315761b6c3908ab884e30524216862b0e661d9404e86310866252436d872113a905263998ebb085a18ac3b2809d0c46079c0f081e3084a0524338866d1cf61df42cd839b02c22c044bb8cab07ae172c3ac88e90d6e1ae4653867b0cf209c405680831afd052639981488ed7) (ReplayFast.packedGroup 6 0xb048e2430986123aea4b6c39d12d9028e0518d7081f3171407c430184460c022e4c7890b912e1603b8b84927f19d449f45278c8a149a5d9c6471765015600a8054890719142414b8b80ee2e2a419c02d10650f3e3c283ce92ff19dc4bf414989ae052244ec02311392bee3678afa9a2301f468850218c8a1e6a80ec01f01fe00ac0354ff18a9a072a75dc181081e0bc2759c2e10cc13abe061858f072606bc0c04ea38b1e060274fc2bd20bd0dde018837685a30b4421e4e8f8cde4c6a3a0c75b0e8139ce3e8811e9c4b09140b041fd840607f41024e1b8b32072a32dc03505b2196c03d86710d812246323824d11212bbe03b8aee970701dc5c14e1589521982707c2550042081a705c07b04f537e636386610cba06341748cd30616080a6f4c75b2669379e36386629b8319dc3ad82a10d1d36ce3209118970b19dc5c24daf8eb61a2a6bfd28b08b132de3668cb69af304248b14d7586be29126b0c1db03ba047a6aac5950962033a6a0c2330ccd344e0df8ab293f727ec3984b958c8e2e52418cd1315d51d663ac82cb106223b269bce51192245f2691c25502c124fe005864b127e0cac31f4d1d902a1eba68bc75b0d1133862a68ce09a2704246e08c909a2319c414f83a704f5343e2cb84969a1b0d3c1044d098c021dda674ca0f110d33861af8ae699b7089c2814cd58da218fa667c7690f71333615d90569997126454d474f8d8e1d3a664c8c924d91fbe3f7927c97131d6c5c48e96996f1d6c37f4cb58a9a29ca573c59512f22b9c2834cb3826a04c2658c65f0d2132be2d6809a995b09141024cab8a7629ca253c2a1094d32a63208f52994f166c7434c918ce2324254dc5971536211264fc2c104cd27e63d281cb10e227e20cbc0eb04fe065a64cd25f12bd324e2cb89869923001c006829b1af132262ca8e86990f334c1044c678212436a624c39b256523d6084914691e704247f8482f98921e72241c4830e36198a0adc1b102b61e72164c78311e906d62a68bf714a20d7c3818711036606c40da82130ee20be4479882f0591318608490e698af04248404c5182124232624d2bf026530c645f8978984f0b043c54c21858222c21e6d2e1038a0f3447b4bf1857a1e8440a882317e130360849088981704248744c098212423a602c10922b12e0e5c18b8a98030d541f94bfd857a2fc61318a2b04212f3e14c8208978719dc13e4bb98daa4b925d4c39b16e9149e12a84851752149a5dac59b09292ece0058007048a08bc18e8206975f1b5498a4ba9872219a25cacbef048a081c6d78204971f0d7c1094b8d9c46016a5c5c67515dd2e263a08b87880e1dfa5c2caef17070a64467474f89820b9c3a78d5296ef04248a947cb896a1f2a5bad2a9243d2da608490de96c704248354b578212436259dc10d223d2ce616380c2966f0434084901e964b0f740d24b2184fe2ad23e5c2c10f952c6625f84bd0c6d2c1e25a91f693db09fc4f64b058b2e221c43889f911312c0e269887a960312d43e54aff821245424dbc7a1136d2bf61608c2295d7042483f47fd905e1ff20adc7f102b52b9e44288c095ab04348784acb821a41d2560c5210a092afe2598986954304345504abb8966490255cc53b112d2ad624c853c9567152c44c4aab89661f2a2f1c1cf2616178c3a44aa983b6077408e4aa790e231fa4f0c1b113c12a8608490e08c0f181c0e841a7867e07fa0b3c167034d297e4a4928b1b7d0f9e0d283dd07ce09ea1b5c36b11d929762908dbe8edf08f43b788b89413042489c4a07a53e02f2378c5830b0e1bc24f1c4b7058e1f2a4f0c5530265275615992e72341270e25b82c1036208624dbc823145d26ae16084b7101926863b386a2932b0d5409940678466019a4c8c54b10b90f4607f800b000e0f424bfc3bb04f525ee2cb877c87a31bc41e8806a925b24b403349778a96116a4b3c2bd184525762a592951b7d14062cb87a5110e14024a4c54b08b124fe16d82309263152422d492da62e05142c5806a8bbb029c05585dd044924762fc8cb091df14ec2f448eb814e282405745278016001c29347578d221d5c05548cf83c6079c05348cd86a60eec1bf84e8918f102402d48bd8c5a1582449c3dd04492246016822e839f17f40e74879a04212c480e4745805a1d1243bc383028921961868104855f0f6c056429d80ee0a72153c2af054e10f2422c597092920ce126806c9057043419948258736487a403c39309bd1fee15e90448ff30eec4de47e1846e084a3ddc3bb09bd1e4e2c786c28f23165c930478f90e212521d4c3b911790a7614e83a88b5f16bc04d4787830609fc057477d837e14123b5c2bd190d0c061c0830081f315cc07c45c983be2242200c4011c3503462e480d0834301d40d047538dae3a3a3a7c64918091cd62018d748e671b5466546c19a26328a1e7c3d70d810f2e32183ce8793139c1e542fd8d9e0f220a4c2fd02911bce1c08df8819701e406544399d5210e2378c01f104906663c281988c3319c430c46db80623aca361c6d70d851a0e2458e728cc319b455440f78bee03da32ec66d1565196e03d895c844301ec11044478772111a030c07d00c118be3228bc28977192425d45758b9615d20cec5cb033904fe203813e814b0f9c052460980f63a7a2f4c64d1a81179e3228e0a8827104c30445e3882637a209ec64d0279)))) (q (q (ReplayFast.packedGroup 6 0xab47088e771baa36746b7933b058e2b744ac8085182938463b582ad0c4618d40db84c51c9210dc21282eb04fe079c0f18e111c663a3472c8dad1af612cc15d8e629c67384421b842505d6079c0f1933b1c66365c6ab82bd1cc72b7404289589c6710dc21282eb03ce078c0f2930d04c62b7450f8959103a021491a92251ad235cc10886331c6538469848da10f2e3a3260ac437084a0bac3118635098a4c2a0dbc1b7266e070e311842d0c5610949a041b7982a04240e181b70c9220b45dc86d70da24cf403c8e111b1236e46d393451b61070e60a8425016606340e18e590c92109421684370866373c311882d17721b5c368877b1cc6395472e8461268b14842548a9c8653188c3158649177220b42d583290135070e21280b3031a305413f862308664d141b4835d03854d160f381e51cee37744db8015113a352a730c1e703c2130473041b783ce078421b842505d636b403c81b6a67b188c0f081e30c5605e42d5873d26214ce6311862b0b564c7260ac623085a18ac212933d182a01e499c86d70c8a18fc3379341878216c404d5339a67a305403c8425085a188c31585ad01360f0499bc6d50cde126a60ac27f182a4cdc99c533d84fe305499b8437084a1a4c17581e703c2037c99ccd9d1b2e019e6c482bd04c62074912882303ce0794500896712fe34a40088066a66f00bc0198d291b3a365c6c4801512cd4cbe31f8e118c62188c0f081e3085a18ac21286d70daa15742d58471013600240058179078131ae72a85971c2130e6311862b0b5a0ef42d54c358b1e348260ac4250c461a4c3bf930d0c6a02cc265843705d61dac13f86310866079c0f081e303ca0da425a8a1f12b22b745b58c39182a04949878e090932021438287691abe30d470687cd18d61c82986c433085a10dc21293408ed7079c0f1842d086e0ac499b87cd004e0fb4054807500e64ce49868e5708fe10dc219866f0c7e191c12d85590c4618d4263865113464b0c3ad932f0ed639dc6a58e8d1cb212cc15d933c8ed74cbc3118635098e4cec3b5532fa65e36523b5c4370866096c216842506a61dac99e934185820b1c6ea533d83ce079450f8959008e2efa72bc48d07d91f360f381e3001a395a0dcc1e703c21f340dc533b896212d46d0426b84d6098a99cc6230c5616c498e5337886e10b425282b0a66b188c0f081e30c5605e40bb83bf0b5532be311862b04da01f4657532f8c8236c2995c4b708b54ca63238780a64f152c0e544cd8c4618d4322864309994c9602689088ed734fc69c876b1a954c8612a806ea63b026c318862303c210b431a842526394c7e95480f2a63b0f0408481a0a633188c0f381e10c6a00c406f80e105ce1312989c58f0726026a987ce031bee1e5c6c6473d8c4607840f1862b0b5a16ac39e8176a61b18c431181e1085a18d431584250daa1b5c2d5809b065a06841e0530ba6163a346d087971cd14c2e21981e1085a10dc21281e5261239dc6ea8d9d1bee12d41638a29143e049c5b55309a61236b46cb87a9857a12c43d4530989661e5c3d482bb1cb14c1e20383c0978f1b445e35301a2860d748dc52fd8baa14e297cc241068e142e2858206a5ef17fc2ae421d8c76087419948938bb2224a6d5c6d7021a10146d552f5875e01e492052f1a5ba05123efc7df08b133c6014927319e20822977c5fb0d854ba636192690af617fc2b052e5845e0c2c1184cc58cde2de2123c24705a63312971c77f0f46180436152e18712177a96ec5810b0e1452285c003000e142c11752d9862a041a96bc64704614b4e81d84b1206d175e2bd85d70c6d4b3e03a85b0a59b10242018421083e0d4c3688336a5970e9462e52c9a58e47f42cd915ca58f165c2ca916488ef114423b52c58d8e190c33352c38c721a2295ec02d256905960b28d710bb2113295dc4f30d214ae62c3844aa56b008c007431989f20c62956c077053209d291bc6d1069e48da950c1ad1ac10c4618882049d733ae4440529d8bb214e294dc54d0a0536fe6df8a371291316662c808ca5330f8c0b2529787c635aa941c38325054a5600c879492ff0af410847d38a421f4c93348c786fe25fc46392e6a5171d6c3378e970e8617ec2e685aca50b1b4419a52838b024c2293fc10d0dae287456b83550fa20ccc19c8120a4f30b54124822a85bf19dc3a442d185be0b4293ac9af2282165489c49af8b364c8220bc9af082d49ce0148206a4d749ac8e5859b228d49ae2ca8597229d49a636b810d0a2d49762e785b0a4b70d3c1015259a29206c48804325803e0c9292bd0f3234a154c8ca41fd859a07f21abc4e906ae137a92ac869172321044134133972204ca929d13f0ed244ea928c55f0aba15f4236524d89be31741615241821205dc6d5c40b066d23de14b834b04f618f41048007066907f611f81fc8c0f037c30380e29057146c54d45df8dae20aa0d5c5df035520e641c88f6844b176411241fd852236ac31c81fca47f0ee403e827486330c64081523d875a0eec3bd4dab85220b346d5523b8016000c368834f066648de6838334a4631b3c0058515000613ba917c6cf0a2d48b633d8d48824304d400a812087d31b1c346868907d2175c3b2522b8d9e14cc28a52298b9a15ec2fb863689df13bc225522186fe0e1437d44ef889a13bc28b509b8bfe132a6a7c44b089215ec6a74ebb8576) (q (ReplayFast.packedGroup 6 0x1b7e03c8176807b01ec01e42619b7a078c36f8ae903ca28d408789651bfe49a42c787a510e219046f6826111ad1b7e4b28dff1b7a1b640f1862b03ca0cfc6f684df0bbe15dc93485b50ea62cb40888a870dbe2a22596cb2d0dbe2cba3a9c7370ea525966de86d90c6218ac27d85210a7238044b28e2f251f29646994e4588e6275a717c52103ce078c00a80ed1abe009c4bd8deb26da010432089d31bd925960f381e303ca25944918111121138066de852103c2078c6c68e011a6600547178deb021201e49a081789c5f34cc00a897a9c0318ac36c863109f614e452c415f8212057a6e6c6411bd926163228bae807b00f4015930c82d71b4c988403d807a00cc32286310c46295c4ec855c807b05ac9bb81e703c20884318862303ca15849b588151c5e37347228e0103ce07841108433084a0da436a83bb25ce4de404d83370566163c00580e10952261442f803d0421373671781e703c20884219842506d24b9c9bc82b31872085450e8dcc9c5f079c0f08221086610941b48e450daa0eec9bc809b066e37fc2c7800b1c5e4a3a9b5d36b02d54dee36a83bb066d3916219842506d239149bcc3bb09d14dae9b587a09c8b391461c8dfea6ef05ac6fd81e703c2088472892e705664ddc40a8a511d314dde5008dd682d7079c0f082211a720eec973809b26ee163c0b58d4303ce07841108d3905660b8410a8d4b102a12c4925535d8c46079c0f0863501c24d7406f416b83ce078401980e101be12a4159816b04294dde699818986be35420c3c189030e212a9bacd5901da36229b9ce2b00a54dc61dd809aa6df0d5404c536b8026005c00a81e703c635644e98dc6a6d3146c2bb53678cea4a4a9b2c51b0ef94d8e4648210a6c312643c8535f896a343a9aec2e1098936b61aa83931b590ca60f081e306514d6e1c9935980360a1c6324ddb850e376a5f9ce191bae06146b94adb802a2fc24c2ce55251e39424a8c92512a2022c4c247e383ce07840f1876b0fc64d645f9808315b54d6605a80b917254d5e2c78495092e12a43b5535590d221c491287a7148a4acc9a9c355072613a25decbbd092936b66d692b284e709cc31f535183c2078c03e8178a69f34bc0098d58a69b19c413c53498a9222629a3c23704214d1600b823701314d062c7877ca67311fc4eb4aed8e7e2d2251dcaed022628ea986c1e703ca008c24680689c2308cc0374b1f802a006469246ab8c46079c0f08635098e1aac06f494d80321e923b5c1e703c21dac4a68b1f011624bc05d894a963f079c0f081e3123202ec48a494d83c2078c04380b7010a2a8a3b5c067010a3842033c1e703c62534045892080831dac033804100624c3458f81c30052058a986c0410d522c7e0338a318daa4c32354c62303c2078c31581c30b560424194c07902f101063b5806719be09fc31886230c6a18ac020864d163e15742f484a9099628c404d839317724ce4194933b0cda328c368818b0d521a2424c8ddb1b3a34fc4f48d6e9463188c3158a310b552c7e03380410c9a00d421b84250dae2c7c1168bef905a0bba5a9c433085a10dc21292a716a52c7e03382450ed5086e25a82c1104d0106033876b03d2086c0208ce51b1a36f46fd8dff096600541f9ce4510bd01063b58067043618c431185610c6a131c66f81e317de30e40208d291a8e34bc2598cdd163e044c49e404198720fcc6c484b300810fce61c813514022b5c411927719ba28746ce8db51b4e0d547bc83f31b6130e62a585531d4d2fbe6a18da11d32375c74481350a9a337210dc76b0c62019c31185610d862fbc10d86d7086618c439080670ed6091432386650cf618fa10ecd2924fe362210dc6d7021a019c3b58c0f069e4a1410e85df0c7e086c61c800e97df1b5c21b842500064cec1778beea677192c41641b79b1a06dc694530d8c8e4c426fcc0351bf10106020803b10bd4c2e122864704553a3691a88290e1e1c4c729c45908e6339a6fcc64d1ca5365e00a8e2a836f28746c4418d8966365a033c0670ed6063472c81b70c4618d43218bb9038601e433684c71bf1396636889a29c6712643fb4afd877a16a404d4067831a06dc13f81e703c2188c31a84c5086e109417580e50012019c7318e3315fa3a3415d82c11cb13a36004800503ce07840f28263143e25645b5881d246a115c22d84730092049c0348d3295fb10dc21282eb03c6079474684c91bae2b7450f810f15f9398e259933b1d1938ce21b842505d6188c31a84c503c2078c0f28e771cd237dc6e984b3261a2b7450f8b6b021e049c42f4dada44e2912033c1e703c2188c31a84c5086e109417580e500ce365a61cc1750e7e070a033cdad00ce367260ac6230c561094719809a831b30540f081e3031a002c731930b02ee30e499ec6d713454c2e0c68e63182a188c31581c30b5a4c2633986d32525398e0058c1503c2078c0bc81c3101f1b54627418d831a30540f381e103c6037c07086ad0d56398c40781792502070a407c6230c564c240e1880f0b594c260f081e302ee106461c4e6383c2188c0f1862b021a398c04d85ab033e16b2731c18d03ce078406f8c1501c21aac3568e49865a18fa719c3570b5938460f081e315ba02d45574dd588e632320c6c1b70c4618d42638425031a198460ac1b70ed609fc311843303ce078c2168635086e109426282eb1c92) (ReplayFast.packedGroup 6 0x18ac2128b4f021206e41e085ae8373053409d84990352381c0208de8829b04ec24c81750f9a357c0a68007001a06a470386d1021204346f58dff089a146c3d0879d0b6a205493b833911e2383499183bb25ce0cc41598355044608546f8417582ea16f42668d8d027612640dc844d004e357c0118d3301da36f4008820f04fe1cda0dcc20f02ea13346c681a91c0e188c31a862b0a3614cc6ff8caf266a37ac2d68597013609a40dc84a9098e132c54e8649175e3832107c175099a36340d48e07027612646f486711c1a1a3c107851b0a661bb46ff85051539083e0d48e070276079c0f18499015a357c6f481750ce23834107814d089a00146de827b07264abc2de8dea82eb06a4703813b0932079c0f18df7008202b46af8175050e37b41a788b482eb06a4703813b093201040f381e3015a357c6f48e0d0c4618ac0ba8005089a14cc6ff85ab0b2a168a0bac1a91c0e04ec24c804103ce078c0568d5f1bd2070c70684cd1b1a37dc0f08437084a05d40bc88230da2163c923849726ae14145f744cd899a1a9401e81e703c20884338829b0c1e37c470681a91c0e04ec24c8623086618d421b84f519aa390c12d86450c8638246fd84c51c0612c43b48be28d4b00f4706807b027612640f381e3015a357c338860f04f2033417086e2899b06a4703813b0932188c0f381e10c6a01046f481c30d5201e42998afb089a111400180e108ba131436789a283f7146c55e417583c2078c13280f3072605dc6f5414d803236f209dc1a91c0e05d45fc81fb027637dc02081e703c6133401388cf26da01cc6f58d8d0a0a124c43887a70c86363431181e103c618d470184cb05822dac56e814d04cd133602086230c6a10dc2128559099a1ab43eb84c4899b079c0f0807301c2000c46741fb827606a4703817503f61246020862303ce078431a866f0eb61a2c5a486a701ca1a9493241fb83f605d409d81a91c0e4c3c33984910c962d22248cd8d027601046fb81e703c210dc2128df105d20aec4a5886316b507ee6af8175027637dc02081a91c0e0a1c6f6866f0eb607ec3454175827601046fb81a91c0e07840f181c302ea4c746af810902f20014266813b02ea026c1c98e0d1bee06a470387f70b2a37fc299926882eb04ec0e1862303c2078c315858f0b56125408588710f4e05d40bb92cf1abe25346de41758352381c311862b0b561b3c0e180411bee079c0f0839302ea099413382b30922363406f8003119e357c266c2871a1a37b2248d2b3058237c499d8e02827704ec706820f099a36343a984cd1b1a01ec09d8e0d041e079c0f080e101be12a415982e10922380c4348841104e38223a9c02b1a6612544388a0f1b7913360d48e0702763834107849510da22842de86230c5616c404d86d10f0214141c98deb01661cbc3a58753099a37fc3e1c533245d133624a809b072621b43f881e5153605646de8113099a29ea3a9c1a91c0e1b4408683211bfe20ac37f46e39c061da47044505896612d46fd86491c05083e2c7859b0b2a37ac6ff810b26a104ee0d48e070eb61b343388b490276206a0fdcb490ca61b7a0d4c43303ce078c21686d9035207ec6af820f13a60d4a107c1e703c607ec6af8041094a02b20fdc20f1bd606a419c81fb0b1e165c6ff92690a3616d20fdc20f0db210cc0d4842d06a60ce436f81fb0a091b7e01482051b320102282c0291b7a2ec46998a0f10e216d410f8494841f1b6421981a9085a0d4c0148dbd041e363408482610b7a1b8c0af83231bee08140189295046637c491289a312fe380a107cdbd041e14843a98dfe841f36f400c86d903521b7c10780b3067218c40f381e10c5610dc21285b50b7a1d4c6ff8539126e02ec3d2895b110e0ba417785050b1e026c191933a8ea71b5c36f84b3096a37ec4808e028dbf06a419c820f0dbe146c6e686d90c5618c429c8753005216d43718cac8ea71b5c6de80191be21d4c4808e03058e1f0c05f49018c9220b23a9cdf10166188c0f38635086e10942da85bd1bee0ba426382bb12b11b7e6e686df1b7a09fc10780190dc61cde6f5818518b11b8e2de80408dbf083c0f381e303ca36f436f8921120e044c4c446df841e1b7c6de801903ce1cdc371894f0116285a39bc20f03ce078c49186e39b7a14846ff857708ba275a36fc6df0c6a02cc31184c68dbf083c0f381e303ca24844838989022636f2107c0ed1a6602cc0d483390db218c4311843303ce10b431a862b086e10940f2835319be37c4107851b0a7222746fd85b50b7a37dc02082e9098e4d54259876b092516d66de80190ea5083e076928e8353079c0f181a91b1a083c6af802700e64bb2130c1e103c61b7a107c737041e36f400c82610a361d4a107c1a91b1a25946ff8dbd067e37b42ef80290412010421981e703c210941108368835325946ff8dbd0dc60cfc6f684df0bbe49cc01482090b6a0e4c1aa823304fe357c39b8deb030a0064519800103522054931808d01da02d4672820f1be11b8e130851b1b7a1b8c6af80190e6e1d4e0ff8dea8e6f16f43208ded0052010410446e580824db2371cdcd0b6b009c0f181e70412274c020426192ca37fc6de85b504c11b760f381e303ca2404089891a8b6b1b640f184df0bbe15dc93485b50e6e1b74371811b0dca2d0a36ec1e303ca255436e8a3a8e6f10b431587370ec9))) (q (ReplayFast.packedGroup 6 0x79c0f081e3085a07944848913120623ec47c85c50ade046c36e8e3d06a6200c36c88890a4501c601e814b03c2075c0f281c30326020c4e68a151422282c3c185f51c7a15bc2718070838700f40a581e103ae078c0f289c9135a26fc4dc879f0f0617d471e856f09c620d4423863f0b8619f44e34189807a01e40f381e100660384085832908ca143c06f827304c10446311862b0b5604420aac92f03963762088c09b007a04ec318862303ce07840f1863503ca15744ce8a8b17562ccc0928c81064e0c6c2de81a118be01040888c070106356201ec92f027618c4311862b04de158401e85b10d86055474c92c91fe23a220aac13b0c4618ac01e85b10c6209bc2b086c3125e30e40aa8e2d1c3a056e2ca81ca82ab188c315803d0b6218c4137856101361b0c09d8c39072624bc0ad815504de188c315803d0b6218c42b0842501361b0c1c9892f02b604ec61c81c30866079c0f081e303ca1aa41108369031206de4598af4831309bc311862b007a16c43188561084a026c3618393125e056c35481c300f64d7401581e703c20884635843306d204ec61c81e5029e26ec5be89df127201240c44155884a00f4311862b0b62026c0e1863104de158409d843303ce07840f181e515162eac599812519020da418d822118be04446c4403d807a009c3a940b18966124a01ec26f125e04ec0f381e101621b4c0aa8e291c32154c42f8795095212cc25892351b22388401e89b105ce03920aac0b1086610940db803d02aa14441b4937882ab24bc6c18db51bc606140aa4511925e02c409d89830f2a48d421986310a2214cc39085531ca606dc05885110a6610cc21683530f7506de13780b1125e04ec4c1879d0fa21e5491a84330c62144429987210da6146c3118561085a01040db89d3051a28342399319001a1464673835309be1cfc5e649d39b06274c75b4a0da46a04ec49781e103c607942a98a0d146a36246ab8185034e22cc7468d94946b04ec2a98896941b04ec2a988971b6106de49780b10276260c3ca92350f42205428885330da628340db8eb71cf639744d88d751b61283609d8d6f1ad2360c6ba89b11aad06de4c18041016224bc09d879d0fa21e5491a87a1102a1b4c288851b03ce07944e98553051a205c4d88473031a0d7c5c788971c2206da4e9c92f1bc6069c9338e47067222d24d8c13b03ce078421b8425102e12a40728c4f05d5260e21986310a2202c429987210a3609bc09d81e103c610940f28e991ae626c45f98e93007a0104734898313a60da4728835f1105274e1378dd7263200144978cad034e38e24c1c26f0c62188c2b0813b0866079c0f081e3084a079456988b3124a021c1438af5162e38e41b4843f19cd02c6288851b04de24bc09d80b11d323a2470c854d0a0102c609d8c390c4618ac2d6809b072624bc3d087950f3a208c91a92770a0624bc0f381e110be12a444b8da7007a03940588e708a2318c4311826f0ac2260c288809b072604ec0f381e313a6283474c8e891c3235cc2a6859713e626740428b32941b04ec4978c390f2a48d45068a351c523a9c740892f0b2e16d251ac13b03ce078422c881708e612a4225800500060382506c13b187224bc5068d911a26369a506c92f1bf9274e4c19370937724bc09d8c3910b914463698510936309bc4978e1917e605546d049838c62188c13785610c56246e2bb85ac8923260c174426f892200a4137809b0866109448d8369130729c407b80c484df124432289830c7e18c4219826f116a0d3c390847f194a19e43314983892200a4318862b0da21b5c29c80c484df09bc020491b8c4618ac04d84e90b59124624889830c4618c42ae81e503ce22742198437084a0da412d864508fe295c48d86690006002c36880c50dea0cca4c1c6230c6212442ae8a70892312440e186711305124636b8433085a109424892690a660d4c2ef8e8f06d112460868623086610b431a89830cee19cc39f8c15249a00d41a981410922132a4c1c6d7093525b601984ca92cb12a44acc92f130d2556258895e929f24bc6db813a929b165424a4443800e110a4a5c4b51bb924ce0d882c116d524be49780110ea712943a9492f925e24cc00c801b1b8d24ce4978d65003a3562497c92f163e4d3a497c1e703ca1234990491b8c8a18c43118433086e1c842ae8669204204f412d4905826a2b5c3e8811c8317062c3454863821205e2415c2332471206e39b879f0faf02143e6c08b11f91e7e0f381e303ca1cdc4d8808711f1055609d879d0fe205523a9c1e703c602b4054807700811bb65ba82bd0f2a0e4c3cf45a38dda168a39bc1e303ca26ec0f381e5141a020c482415583620554989820e8ddb079c0f081e30dda2ab404189328ddb079c0f081e30116021c48a46e380422ec2354c59b1b71056e09d815b0d4a3aaa0adc13b0b2e056a353c59b24c11a962cd815a8c1f19243c045b583ce07843d288b110e20acc24b84a901c916be2ca8ff08b47079c0f081e316be2a8c042892e8a0b02ec45844cd83ce078c4c18bff01062c52198c25d03ce078401981c3021201e419480e101be163c25482b3254d09a60f381e103ca02ec05c88fa841f06c462340d58c4607840f1862b013603540bb41b98b2a033a0d4c4a9130d05d64b68798829b00740e5413b829a05d4003813b093206a47038623085a) (q (ReplayFast.packedGroup 6 0x22d436f83390466020c694889d19be01a46d0818d08e605a46da4083925e1e543db879d0fa201c409d8135129e020c02740ad8bca04ec0f381e103ae078c0f284ad09660afc05d80b904d2245409b8135027216fc4258d1f113a3462045c067007a021c03c807d093224bc0f081e31ba636243d287a110e2208c24a84930b1e12a4259894b02f6375c33683930c92099c31f82b3022a1aea043c067125e1e944388499015a02162c7849480e301c46bb8067093200f4497808500f2355c3d2818910e202c46b9408580e235dc04281891ae5021609d80711aee019c24c803d125e07840f1854b0f4a37f44388d57092a163c043817880e3019c24c803d125e07840f1810b00e205e42c7926080e300f40338499125e002403c8d570f4a21c424a84930b1e12a425984b524d235cc6bd843f1881019e066808500ce355c06884f51a51019e038808500ce022c06a413f8a9637f2045cd731ade346c01e892f0276188c0f381e103c618d40f284c71ab212cc4ac87a10f4a163c411887102f6124c1c988b104ca02d44838921011604e41e984db0a25035603880671ae635bc68d8085007a052c497813b0c46079c0f081d703c618d40f28041098e35642598b9316c2256449a8aaf0f320bfc1e985bb073a066c06189db0aa20afc09b841c80cf01c40428066811724bc09d81270f4a216422a40678c62188c31a8041098e168c03380b70ac204ec2d18193024e079c0f1895080e300f449781e103c6113c038858f02f60e4c06a813f0312022c458858f03c2078c01e819f02f5022e22780710b1e01042d1892f02761e9443887a1104607840f1803d02f602d405d8193024e022c0cfc595077a3a12045c1e103c600f422780710b1e05ec1c9826509f618c431181e703c6124c045855d124906260f081e3007a113c038858f02f616541de8d84827f035422780710b1e07840f1803d02f60e4c0f281e7113a24bc09d813f1aee35bc692810b1ab205e409a8ad700121e5445892bf0f6e0acc16082bb1af635a43248ca3045a0d541198d2d025904fe06a844f00e2163c0f081e3007a05ec1c981e503ce2274042892f027e067c0c48d3e833f113c038858f008203540f081e3007a05ec1c9892f027603b40c981351ba606260c488b08327079c0f287370f9a1e7a0c4c44f00e2163c06a804105661f8c0f081e3007a042c0bc80050d861174224413f889e01c42c780410b4607840f1803d02f60e4c0f281e7113a24bc09d86230c6a39c46a380ed0a0a38ac03388b109960acc15d86491caa00d41168233009e04d46ec40d583ca079c44e80851aae34a4068c13b03ce07940208d89026a206a042c03d00f207840f1808510c5021e01e807903ce078400580e1095224bc1f940858b1e01c40688393125e079c0f089590952039415980850b6a35ba042c07101a20e4c02081e703ca168c40d813b00e224bc3d08815007a01e42279319024a08542da8e4c80cf078c2668067010e021456840d1889e00f403c86310c46079c0f081e30c6a18ac0bb80d5000e002c08580e101be113426285390d5a1aac5a440ad807a07840f1886280e300f42de8071027e04ec0c985470a7e24bc3d288710312347c01e814b03ce078c0f284950082125c24c80ad09a635cc3cf80d1010a23f20c9c92f00e204fc3ce87d10f4a21c40c4853b007a079c0f181e51d12375c24a84990b7a15dc020851b015a047c3eb8d72831300f42de803d03ce078c0c480270dc90626038813f1ae604ec0388127125e01042d187a509321e3a09fc13f0a76002452b413f8a76188c31a813f14ae25b408841558006295a09fc03d03c2078c52b8003001603140bc89a30a1a1cf208dc53b0223191496a40f78a76026e0198a5680e301c404d815515fa00f204dc13b00e200f449781e703c2078c0f2819f15fa0d740048355143a026c44e81cb1a8d026e9868d4280e324bc31181e703c618d408880710136131c6d087a510e2125c24a8e630932033402080ad1ae61dac2ac866d0831026e04d80cd8b7a00f204dc1e503ce227401e8111021604ec3188623086607842168635086e109402080cd1ba634bc07b809b034235649ba893b12a62434092828712de300c1a040f7822203346c48041086e109407b8d5902360014248892f24be4d5a08dc04101ee356401e86230c6a03541c986d7023600d498d866d04bd046e6c48dd3086610b421b842505d2373c9ab9249256503de311862b004e4b3c46740cd827601040f281e7113a00f4088810b125e18c431181e103c618d421287a50f4221c440a80f7034249a436b851b0ef649fc10e8d3f1a4a354424a80cd1aea09c499d8d3881ef04ec49787a510e20104088811b026a010449781e70f4a21c40f18495092e126425480ad01ee079c0f181e51382242c5098cdd0106355a07bc0f714c5046e0f281e7113a078c21b84251a52125424b8499095212d40568d4b1a4a19249ab82e90bd219b44044071807a044408581e703c201e4038811b00662594070411b807a09841c9892f0276375c09a85b51a8639a401182b680e300f4088810b04c20e4c49780710b6a16f47344071822200cc52b803d00f2079c0f0803301be0acc07084a902160ca41308e61027e0e4c05980f70a1e1174232818900822d4c955811b00e20cc46b7411b93ae13ec01e814b0866) (ReplayFast.packedGroup 6 0x11bc97b846c812b06b404a8e67063e39bc060802f09021e6c09e846b0c9237d472584a914d239fc73a85310a5a0d7c13886111b3503066fa8d3d03ba076411787d5025a0304725835f1cfd03060ec8d3d03ba08bc3ea812d06aa1efc0d680951cce04f423e80c0845f374400a81ad063e39bc3e793691ac106b60ee81df035a34f411784f10faa05c4217804e89e337d429d81dd03b204ba117c1ad1a7a02547338df50a7608cc2788e31046e392c3268035045e0d5450e8dd089e308cc04a8e67063e39bc2ab802908fe396c65284f10661110e29986cf088a110c22541ad812a17547334095812a296404a8dd1035a006472b8d6c835b374428d92a0812b025469e40bda60602f204ac1dd03b6025428d8dd1002a06b204acdf503ba076404a84730fb21f7c097409583ba07644eb844b088a38c40088027093237446b68095025e1f662a98e7e812b07740ed81df0fb21f543de81710f9e025402781eb15510c7e44d81dd1bea21dc0ec831f1cce04bc95f88550faa1f3c0b887d90f7a076c0ef894908e622240118029004e374469e8e311ada2aa4432804f03d61fb404a489b802222260ee8df510ee076418f8e67025e4cfc43f92bf10aa36fa43bc31f1cce152473f47e180520a9a217c0151ba10c7e23f87e0818307740ef81d90bd210bc65184a905660c7c0608d9b01ba326c47d47e19bea07740ef81d90baa34f43f0864d006a04f4668853b095204bc43287d90faa275c1ce81711c62005c0278233045e08b494182b3063e030447d80dd1b351f862ea8d3d1bea07647258e7f0a9a2fdc1af8865257e275c40987e11c61219628d81dd03b2336c09744ed83b607642cb8eb9113106b60d6811e863f13b418f48638a92140a42bc795267e04ba426c1710fa918460ef81d9058e49b430880c0908f0ccc6d683349067163c55d481b821a00f2404c24f0409200e03a81808fc70d9497c47d790ae34823e6d2b7248e1e840088b668f3f03b450387948b17162c95c478f8ce226d23b7c5f909ce04da2c4c5890e411756011902114b216dc2f3857b0baa17fc1e481368ed7146c66541ff803207fa068c48d0046034452c4753a5e2161c43b92e08e7f00a445a8205067208cc09080550a36391239ec1b10a9637220bcc18102f20f746b8473794b612dc51f431f81a6219218dc31b063e2de2029c053042101b60368c1713ad10be326842e8e6b01f4398c6710536366413d82790412359c185859e8e5b359c1688d7c8e2f1f1405f44f989f24aea372c17919ee05fa050c07d192a16a42c983bf014205fa36fc3bf0c11014e05c80528dbb042419a8e7d00b51b0636a807d06ba0b141d446ad861a36ea355c31707020452289c7b500961dba1e6c5f501761a6c1e64149829202ec1fd85128973135c25c46a987621d242068336838b0fdc2f981c48c6f17e4265463588221dea318c0c524e2396c001838f1482295a315c57d026d188e2fd85aa89ff221427f403d807a2f1a306c38f022902761eb809c8c0717c426a889a86e7076c2e583730ae9175e245844a8b7f001c22443458be60d122dec4f301590abe1ee82ae8b7716ec2de89fd025627c22dec125024e2f222ddcb55139604a45a645b5a2e2438c1af91488b4740e475d91b08b3f0f642018114868300a401a864d045a10bc939820508120d022acc6c70c19154629681368a8f12c415e92a68a7f0d7c2a9813085ff14cc17f45378856107c13d82750cea0bc2291c73104ce1d9c15984608a2720ec0e24511846e3baa287d0fd220a152487f450d890e04da282c64123e113be2bf8de689bb129422644cd856612b2263c641225912b611b801726c51246143801b1845119641187f302b111768b4859522ed115634482b186260ac221fc40900b510f632685e91d3a17e409b443794a206c4396420f8032061410744338bfa180c36142cd87720cda149c293059a09d2216c4b524aa125a213c487089110962ff844909ce0cc220ec515123a146220cc6cf0a660e0a04bc02f003e1b8c12a8527012e1006242802f00d50e0e1c18514839b1134225849903990fce006800b01c50f4e951821087570f6408a403d807a48da1cbc03d24750e0e01e84ee868300f45c642d1807a0b42198c03d1a9d0ca601e85d685ff00f491842c5807a231a15fc03d24510aa601e8cf0854f00f45ca42a3807a3242141c03d171509ce01e8aee84e300f458c426f807a0a9a134c03d0a6d098601e839684bf00f41514221807a100210ec03d0551079e01e8df283cb00f474141e3807a341a0f0c03d1bc1075e01e8d04838700f46c541a1807a1cd20cfc03d09b9066e01e86c080b700f402d4193807a167a0c6c03d0755062601e871681e300f4078413b807a213209bc03d0c6d045601e843c81ab2fdc2138a5081a322444198383182d03361ae86d5077a0d545498748815b027c754408b805208149398ca508961a1433585850dea0e2c39040879b8a32c2041c0790392320a038c4b31919019e2a48a288083007c162403d83c6079c020803d00ea397a020c08b008200f4043807d00f2367449787a510e2019c24c8493095212d42598e771cd219b4324932e808324bc01e808700f21e9443887a11046019c03e80410012001403884990276079c0f081e303ca1254249858f02f60e4c132826705120a1c14180ad1b2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c6c28980f1196e24bc05689a304da2e2431f86470636126c2dd81df09321b6485580b5033306640a5891a816b039405a905324020b1c25a8adc816b03941529061096602d2152c4b106f624845918af1024e2b72051ca59125e1d6c3378689014605b428986cd0df21c6c09b81930b1e03c465b838b0ada02b427980e508ee0e4c31f864713460c6c32a849b0b76077c24c827f0db216344eb844b0a2200441dd81b70e2a24941e78ff113d24002051c75b0cde1a2436686f90e36144c0788cb7071624bc2b680ad026e13cc0728477072618fc32389a30636195424d85bb03be126413f86d90e460eac15282950896296400880a30b1a0d0c28888e7036e222c2e581990ace1c543ef823706da14a484a856f13211c5677b8ef10f2e3b6a2b3d0a7214642844e18ff48a2341bc288906c86870d0c2e1809d16510dce0ed878506e624ec2b48cbe89e71b344d184630bfa1d02056c4f314b202b223bccb70d9a1d6c37c838b125e15b4337863f13460c6c32a86890e36144c07885bb03be11dc26bccbd18ea30dc4c7812719d911de366875b0df219bc31f86550d121c6c28980f10b76077c26b8cc3134a340467a8c4b0ade13540258303017211dc38a80fa89af1b343ad8cb70cde1be431f864713460c6c32a849b0d121c6c28980f10b76077c18284d70cae22dc41f875d089609b4002800301c2159c34c80b91ff91d764c0899f12e2258c228820d0d3246f22b3cc3d188a30a42b3804b08ed1bbe3a385fb0e85195e26b86c48b77195c5fc45138d9a268c28940f189ce1dbc078874083bf1b343ad86f90e3619bc0ef849b0b76173e3a085bd8bee15822ddc6010ac1077e366875b0df219bc0ef86550c7d077e962826d0d9a1d6c65b866f0df24b1418d8689125e29642de858d0b76077a289c66f0d9a173a136c75b0cde1b34231874318861d020efc6670c8a4b146e1875b0cde1a2449786cd0df232dc1c587230a261d0c3a083930b1e05b42bb856d03be0394441826d0769077e05981df120515b6201805a83bf1b640ef451385fa32dc366875b0df20e2c49788fb01ca199c32292c51b8619bc344849907c209fc36c87231206144c08a84070eea1d1c3ae85ad00c602940ef901120161ea480645138eb6370c3338645196e1b3437c838b125e23ec0728903258a19bc34486d90e46108c14a87a31d2e0e4c22580a306ba077c44190050b2e403a0efc35b0dde15b41b881df0a26044c1638bc09207402428786ee8f8f3bfc76281851dd50dae5918ced0f8e0dac2ba4849923e2c445858b0f16262c3427285eb1275158e53781131981144e0ef856312822f6c5ea8bd717a2172c28945639092240c2718785013a0dcc47486b70ac62f9c2f58bde909325144a18935128d077e5628ac3122e2b1c5648acd0bd613540ef884892072f945f48be117da171428948f98226264c4c4899912fa17ac49b46af9252044c4cb45c98aea044c67a45138bd617221bcc90b11f2241c4818935122105b60b689a8824f0c1c28940f986f203e40938ba5024a31e21e6c0e50d5e220c1ad83cd129e044c48a89188d5f03940db86af129621e643c92d3030a3dc47b685471ed524e60db86af927229e435789da927324e40898cd6929f0d6c1e68113016b2abc49080b515b9246655280b71231252e1ad8113079924561ad83cd017602e4089891492933b7c79984b71e5d24ee2b388488b87170c3a848498f0a170c424426f876209ba424c8490ad61d421dac3e10cde0a5408a83b50e8623ec5e145cf8c36173c5c448fb8822016a289c36f041a144a365c6cb12190eae3a08e970eea0eaa1e6c3cd11f62e5c05a8c2c91f702dc05c8b6c879b26241e6895a86b70d6c48388fb017623fa441d011201240342a3900a836f06dc441812b025226b2295d07720e241bc2a3907286db170c295836d0ea124e60898126926f13541b949358bd613543c28372925f19bc3ad868b0d9a193e37c864f17f1249685290b1218a151c85d44f189e2169409b45b18bee158431285b0923b4de416287ba8dbb01f41dc80610dba09ea489c5971d0d24361a4834d022910362d48c9511960ef41ae86f7185e031c206867325c510de1638436921312d45ac8d20920b327c1608b9110391fbe2cc87ef11e11196079839b08c923f660d806e919f12c464641a1937a06843aa48c780663102459c02b00e603fc303489d8ce2366432f8da291370c2c204821705d5222600a8904845b00d4326822c90cb0954246808a907325fc913926e8c63191423f86630906161431841ad88fe06b206bc00d000a1062050c07d01420efc031800f0302035c2f6c40f19fd0dc6839886520f50d8e38483f906e204a42f6883906c517b638485ec824f049c0948b7a90ef2bcc5938709166121962a49074808f0be40238c548fdb102c08a47df8fbe4c944be47df8096011c53243cd933624dc484896b07fa04941e645ed87f217b2051c3e301451f66084803c8ab3156419944ef8afa13ba2adc61f0c5a156a3eac0191d991d8e00180050bf217f40744317862e096a380c7630df2387c38047418d9a19bc3a047bf896e2572308c5df0ab308c427445178c861562118d2e50462388c2cf44f18a32145c217c5570a6204da212c4991bd10c7e31d86fc845f1264008844883b3007477841ad88de04f6212846c8183) (q (ReplayFast.packedGroup 6 0x9fc71943f5896a0b0495343e9a59630941b2811487af104c0bb81810ba6188a1e7c5491445095e12b8114879b0e6c482437986f24c5a1daca75017d0eae18a860687234944238438d8a4225ea1bcc38d1c4d0dce25a89f486df00643ce404d895201321b6c23700a90dae15e88410d410d8e53b8ac086c3165c56042d785ae04521a2cad70fa20482118c231066d0a767b78287205907960398bc3053a079215fc5cd1bbe0afa1a1c0350c9a008c09ec79b090204f2036c02300d90c169458046814316a4050430380261e7a17cc6d70ea50bd625a87d68107187c04142cd8cda0fa2043c08711690b2e36a86a8857f00d421e42ad875e4902152c0310e9d0a4e32184ee84df01dc149426d82120b3211ec6431bcd079e2fc925c83bf191c93c41dd874223da0e9c025170906ce26088c6835b191c69341a78032069a0b0c3ed094a0ab40b080e70cbe4cb4043c78d005211340438ca482fb05f4108419d8052227465241998016001c0c8c645035906362ad82be808b48d4022845882e70b7413e416f8afe04da021c88700861e92098c459017711cc1f6404d8016003417380e8808b489499f8131009a084a021c87f0a9648d4021922302dd010e009801510fe48d42a59225267e002c003800d017606340c8817308b2116c2398045008612a4108812f056606bc0d880e90892126440780f5200505ce3498881033205cc40790ac82e7152c46c92330ee605ca0ccc0071efa2e0c8504191831a02ec2a5887f0296005c00a9225267e48d4005800d2122116422d8045008612a4108812f056606bc0748e04831b02ec0098017002a2204325820b0d26002c5dc893f0fc2152c46c92330ee6424c84f81738f160e6c07985990e7a372417b81590e5e06cc16587fd033902ee00b801515d62ecc43f854b002a315c00a9225267e48d4005800d08b2116c02280430952084409782b3035e02ec07488f282df0054606854b000e2204943887f246a11642398449093221120b6c5c10e9a11d2035c75b00d503ee07d8068829317fc30086b0824f190482f41138c82477207ec6c9026d03ee09b85810206040418a81e681f310ac17540f1846e02de1438838816b143c05a91c10a96472205ac54d0aa646ea056d1510a92454a051c19315b102762d3813680d710442018742808f011c366875b0c9d011e65b86cd0eb61be433786890e36144c4d1831b008e1d1c3778733026d012e3c283d70aea23a447686b712ae149417c830312c1011e366875b196e19bc37c838b0c7e191c4d1831b0caa126c344871b0a2603c449785bb03be0f8436c87230ada02b403580a5024e027423184070e763ab408a85e105ea0e4403780b5008e0d6c05186b70096149448740a391d2223c1a18a95031a271c4f38a910b7213f40a7859c8097216c35b80fb0a4a012c5354047816a03940ee80a301f2011c26b834311d21adc292836b19b1011e4a480470a4a052410680fc808f22dc45787ad0ad603ec0238343016e2dc207cc6af0a4a22bc2b583430eba135a05ac6170c2a184c07c837911f2028c05a892281f3138c27284d9197502760938cb70d9a1d6c37c838b125e01ac137866f0d12029438d851301e215b405683930c7e191c4d1831b0caa126c2dd81df0db21c8c3a0858f072201bc04e84d10c2604dc27985a701ca0eec1e680f906b60de444184d9127103e630b80a3016a21dc07c87c6816b185c089884909c213541b540a38fbe01340898848813b0d741d88723071615b4052809d060a02d4059816d06b6163c137839307c2045414a80a3036e04d407c409d813a0c0c17c86af11fd05b62fe840502e6074a04ec149013a03f607e8ae0813b0dbc106809d166a2c8c5a089c50d360d8a04ec09d11ce206411e87df02262a3454c8a7d0bd60dca0a4ca4f18f6044c57b41278d9a1d6c37c866f0e36268c24d81c50b9d03f661d8113144d02762e4809d153102d63c4816d0a4a076c45b88af0ad6027426b818d0ac6066408985c50c062a7a051c0e5016a076c05181130b8a052426b887902de0d6c3c486570b1a22b445b88b9007220dc3d6826d024e0dbc0ed8361041a255c4b1819101f909b66348c8f0ade180a0a4c1db0f0a0f5c2ba88e111d223b49a186b70a4a05244ab836f191631c460c85f124f61dc20a4c12719160ffc5bf412787ea0fdc1fc8b72814706342ba88e111d220d435b8525014502d605a8149162624ac59f8ae3024e2be20e2c601170d01ae36689a30cde01ac0e287410c022e220e2c06b0d9a1d6c37c866f0e36126c2de41998ae615bc537418d998233d463e8999024e30f20b7cbb7198626946258d1507f602dc2b787830689028e66c8ba718f6028c4cb416d8d8a22b445b88af26861eb42b5816f0b8605b426b416f92461f7c07d416d968a2be41fc85f10d2a1dc20a4c7510b86182c5958b1d15be052455840b591c223a441a86b70a4a2c8c57b8ab71252028e05b81c480d71b343ad86f9196e0e2c497866f0d12144c2b680ad072618fc32389a30636195424d85bb0db21c8c23b80a309a2187c5c4826d0e7605b405a819910ee170c47486b700d6063417a86c516822bdc3848b3480d7163c1c5816f001a001c00583b500d616340db852a83331d6c33786890d9a144c49780ad1346028c30f8b8908ee1b640cc40b58eb619bc34486cd0df2) (ReplayFast.packedGroup 6 0x5262a4815a81ef152469a40c9840203dc3fe80c909f60b0c320917708ba17cc8b084cf0822152445684a90956408c8b785170cba19b433086c70ece104c3bd82b305c205242b383fb22ad17ce2ea8f19002e3fc487245b5893213d2064c7fd01ee080406484430b6a007447085950be61abe52c86af09e9238678e9165004622be2a483188be73c4c45687b91e2d16d607b8237002e026410080f7046e1ff406484430c5e005c01c86d109f60b0c1aa85f30b6a38d419b83d90692165442d93070782108c12d8beb0e12072a2dacb69115a1ee42da45f38da2302c3dc885b066e45cc8ad839316e9110e84790850f720c5e45690888193175423f80c906aa4d143dc885b07da3c5c78883171d8d03262ea819908fe13ec71a834901921c6c37a80c500060302100c0f70ffa080217ec53308860bf422285f724b9080645785f311c2222c36b863f0f02268c10088e70046123427a86830cf2199c33183870e41239e3208f1891cb19048b04201846e19048ab9161040245ba470c5f3115e1b4466a88cd22ba239478a848d09ea238433c8d4091cb08dc470c7811346454c8b382018ed20af44bf84b10401233608688c78f8616c491545f38be611f6318888b0dae11a631f819908fe19e4364847d08d211122f9c47f0baa1b440f38f15046e268c1f691671f4a02dc3c0915283cf11fc17f85330be605040f38444915f45b484788af118e19048bb48c7a2ca043436b87c32456163c29d9243134645ca457c01d0baa3c748748835846e1afe4648b8e81ef1ff441a84fb058603dc8a085950d7e22b489b85d508fe3c341f68f9f00263fc486c46bfa27645042ca86c70c6244dc26784110a9212ac35f46319cb649c43188b4681ef03dc8a048ad8962133a07bc6d10f02268c89a913b01ee06645ab8d55226d03de15e8595199e0e4c21690190da20cdc1aa8849226e03dc5734835a2721ff48a0907f0dae18fc3368781227644d415e883506aa212489b85d51e1a4364500881514a104f6011802f027922763209174911f4b1458d823c8f3f15243cf488b8c8245a2441c53322a2455443cd2690aee21de2c7853b248521d629d815a90b71b443c047b98da220b2260c4c11d651afe80c913b09524504363866d0cc2145c15982e10ece104c31a91350ace05241fdc7b919f62eac1cc86bf10760fea42bd2690b6215da426c6cf0f01212615e88488e270acc11981bb07961d9c389870c906b268c89d883521b1212610a84b1106f23944084835857a294440884e9246620ce1c9826690330d7c86c47df8b1e1f7a403c339100d1ff636a9310858b0eec162833488df146c2c7926884e300cc138846e8ff711cc80e47df8a761b0a3eec53b159d1f5e0dd8bd30cc11f1e10e87ad99a622d23d1c54b0f3f009c2528a248f2f30c442a46078c0e25e23c4c47f006a193466a80c10a6a18c433c8444894312842224785895223ba3bac90d250918be2a6835f196613869608b8e8803016c13e426184c20eb4270431994e628dc42e4317857a1242064c669062e198a04bc02104aa179c04b862f0802032418c476f85fe1f823aec2ff01ae0f523a9c1350a7d09c6138846c8ab31b5c2ac41e38bbe078c26f47518046112424c8ace8e1708f428b87130e150dee2998b4f078e1264239837a8e9f01ec80c45878006160e00889f880d3161c2c180688e9b004c42b416f8bee05ba39ec2371df918ae2fb862a8aab18b40a241819c2e0602138c55504e1181630287768e774a8c109464f8c9e478a39ac4b1130d1cce858801d23151c562a6800b001a48d499f922508b612a406a46c58536382a358c0c50d5f126428d849525f60572354ca71028214ec25487e48d370a1c91c4403a5ba050a1f5c29b010d06ae1f581aa81f3100c07c83c08d2b009c0574673890e1112327c6930b460b1c3fd42bf8dae043415f457d8b0615f42bb45398c36187429c44f18c7618f435a44698a6210bc05184f1083a11a223ec52d08fa1112311c0290e69185e36185770aa316942a8435980460d620e8cdab03a118560c284648c2747f41cd915c8c1b174437c44a38a62128a305ccb3109a0152303c8c10fba32ca300c6270c5a14e423dc47b0896111400186008c070e2c520460189ce299a2f9c47f088517c63228b48891319140b5405f893a122402f45cf853622d22e4c533008d171624e84268b8723349bc85bb87ca0c6a2bac39b0ae90afe3268515057e1462113ccb3044e29fa2cfc54b1575167695287a709a116362838227196515d62cc88748ae7006400d80131dd90f6619b83d90665159e1af856714a115b6848801b1ef915ae1af8b8f0acf304438842419012045211fc23f048204522b1c47f036514ae22592fd08910c3e187860c8a530eb408a452590a622046df45138a92225a02dc2cf05ba016c2cf8e0a84af0e1c12b451187420452287c5530e0d13ce2c28576857f00d415f441f866a0cdc1ab837f083e0d4a277c53b26d113861d0807b0f1e045226bc1b11909031e36a83370e8e031c3398dca89a34acc4338a4488ef49a408584df252e05fa23ac4b71366327a21ec5490a4229ca208c4b3099d101e91587c30a7620ca202c393066908c61188332813f027c5e243fb8be607021fcc07901d10e1e1c083870bbd0eae21183aa87ef19b451e40a985764d8a053c0a70152))) (q (ReplayFast.packedGroup 6 0x191c322874f078a20342a4922310b20c5c42bc01d0f49137601384dc901b45b43b4880d0aa64382406d22310aa22fc388835f21c10f16322915d22c64b24842814d0a9a437a162c6450c8620341dd863b0c820f14162830522e90f16182916e858b0eec31d82c5001a4b9c42b82b310b24a94528830521c90b161dd863b26f60d54162807b10ee45a48118549078921de31d8304901b0eec31d8641060a45823a7d133227e44e489b913b119a1524911885510b249dc45f92a507761d3c5ab835f11191d3e9bd8355058a49b43a74751858e209a306c751101a032443b8641021a1834845801d0c8645bc258888322e9100603d82610802137a43bc6410c8a4584086860c8ea3032440680ad0c8e44cc321914124a6191489b913b0ea23c3425888768ea30434011848d056e1d4480c853b058e1e4c17a4877a0fe191489b913f002a21cc86c480d819220340564833a45621dc3e1480d8c8618e42b3c5670b861eea2b3c0d7123903c61dd8cc526f102b606486450c86191c07880ad119a159c8a69149228a451c456914e8acf190c322880d22b245e48b8916322d6165425882bd092e09ac2b38868901b190c322880d113a20cc8b991670b2a15240a68316906718ec25882bd11ce15242a9916d1092209c1aa88ab15421e9c4198336913b45548a988ad22b5203632291510c862382056c0f10192190c32286470c722034056914d228a451c48185490c82452c40cca8f008d02b606486390c8e190c32280f1101a02b48ac9171057a18ec3209175060a0e4c40c908c815b032431c86470c861914078880d113a02b447491670a9219048b780470a36422400e8a7291d30af4258863b0c82239c2a49169060a0e4c2a382670b1e20743a08841134102b68aa9153015a488c42a92770c82455c472c0470a36218a44ec0c90c72191c321864501e220348a8864511ca1914321915f057a18ec18290850726206600e88b0901b44cc89a913f227244dc89d854909620af45679223101a126442986bd0d1a48cc13f926e81e3032432286430c8e206447480f122e2458c84684b1003a19048ba8dd505f903c606486470c86191440c88e901e245248a2908109620074435c87321b503c606486470c86191440c88e90c861914078810d10d62274306864122dd183631d853305fa1f0c91584870caa1834315489d89620af443c85330c8245dc44e884881e3457c8a888e50a661d7452c80271e2603c47d148e9a26644d48a0913f226e44ec42484b1057a22761aa8827115613a43d388329033190c3228647103223a4476917110f214cc44e48ed8c8e190c322881911d223b432085c922dd23b643c853309621904845801d110721cc872486b910621aa474c6410b92458240cd133226a44dc89d84b1057a44fc40c8215103e205429d924714921b0a466d141227e44e489b88ad2275222e36492c2862f423c18b908490af12c491188170a9243821c5c72116de0e2c199453d894a14f2354c0350d511e26258885f127a004428d845288bb165439a44438926140c0f3c4990a361112064c7fd03ce215c22180c90f110afe01892aa8193032415f84fb0c82222c22e90e500223fc2445c0d112351a2e363868a88871ff442b81e7088644fc8b19179211a23a487344438da20afc445854d0da2110c00e882d119a217c25888ec919b4b1c0e5488ba1be43a4456882d21c50afe27d9137228249d44ff82bf21b203d401187db913e1f6a42bc1e70ffa215c89f916b119a227242bc1e70ffa032448f89191116215c28d80d10c82458478c90e52116248e2a9927e92430cfc1a2491983ce1ff40649139226e215c86c851b0aa641fc93f8918923f079c3fe86d1119a44e48ae908721c2007443984b1105a459a3c4d1750ab3190489f41e78ffa03240f385590f1200d453881410a7612a432087e522ed1e2627d80c9006a49d489e819120fe00440df8ac08ab3079c27d8789019111f62a68d34857f13ec93a8f0d20fe436400a8ff083cf1ff409e82bf0192079c23e42bf819200d489c8f0d021a0afc86c855920fe14ec1aa8a1c83cf079c3c4491b8c82458478c8549002e0c6248cc0d11e19245e2588872882f19c420b491580620b4c5404911930e1e140e5490f90be2d2c4c3490b8952241e239870a90df21bc24b49038036005c7d08e571e1d23fe00e87a091f70b149bd48f98962115a47bc7df112d224e01384a5054226f40578893089923be019819091db42248b988e9803a165499348e7857a12c43bd81f307a523868af9085003a1dea467c033028121ae32091568ef71e544b38567a44a07bc4bf44ff837e05721fdc39310d508063d28aa682b71f7c24b40c9819245341008f0f0baa123452c91450a36056c8a3854907f6453c93584cf115a13fc254914911821c2a0adc0c904023c3c246913302d60bf40ad4201819245348998201228e0fec8a780170acd17ce2a481ca8acf06fc69a854d21b50fee899864117f2452a100c0c92266005c0b58201228a19048a586cf05fa20b423988cf22910806064913302d6079c0adc641229503263fe80c9227e22748bc815b22d61654846801d04023c6c2ea83fa8403423400e859504020fee8b187b90e6a45c2100c47f046e1ee442d83ed22e2456405b8fa682b71b4408682fd0f8648ac23f858f0a76458c921882d22e1) (q (ReplayFast.packedGroup 6 0x232c1ae83bd018e0dfc4ba4127931216da078c0f1021a049a233cf851cae3bda0dac4b104020f14646412781e2049c0da84670036005c4cc801d0b2e1c2c4b5880f1ff925ae921854b20f51c2e2cb85492522490c44c84a910fe48d4414845908e61c2c7fe4467836a1e9442c8467101e403c82b8b8120b51f762588d0e8f93146c1e343ef8f4a0b7e438885916cd06d640781b5003a005c25982df1dea431483a84f5058e126498287e885bf00742cb82df0b3e41da0dac2b109661f24407800d036a478c59d92e705662aaa0dac79513c625c4891412781e2049c1f78199002e06d21f7c199000e23ec82641b5a09a1b2c7704155896a124a093c0f1101e06d40aa8237111a4cdc09390bd222e18bc90041b58332007485d82df2179055699b87a510e2203c093935f0b2e42f488b820f07dd049e8fb9115058e2c02078c7dd002e06d4078815512d6170c093496b8b9205523eec1b501e205544b580110036007476d8f6509ea1a0c9848499093e3ff43ee80a292d7055407881b50b8625ac093d309024d25ae60982c51dc9170e258890e836b055407881b5091208dc00b87a10c82414440a8c13209e25fc2e19042836b03c40aa81b509123b820dac0f102aa122452c853312d903c64b581b5002e007407881550c82101c77c496b82aa03c40da801d002e122477945c3846e25aa0dac1550b86055424481b4912b2d440018140836b055498480f102aa1b4c3d0843709a2476c4468f3a81e3055407881b48a33154c1af8c84836b06d40aa896f003a006c00886d30a323dfc27a86830932127c514853b0145146644a84d10b1e4adc55c851892df06d40aa85c38966243a0dac1b5091205520dac1b5003a006c2b3ce571f0106d60aa9309036a10de33b8566836b175436987a109a206d421b910881e31eec33b86d3134603c43ad85c28a8322c40a98986886f477c25a843682ab055400d80170a8225bc4cccf6f1cae3b8a4c9c35f20b5016615084a507da0164310496f8a82055400b801d1db615040aa801d003625bc4c94997a5fe2e3a4b7c96f1ec9153e258854f1269264e27a84991fee1b544078597092a3ff44c7d247126926263b58a689307190489049438c8248422a0c155003600742a0894312de3e0a4a1c1550a82260c3e689430e65260e0aa8541002e007477a801d0baa42ea2a0c155002e1504259859705be4a442cf89831312304c3208f5e9313006c72b8f9a930712cc2cb92912251260600e90b2912b12cc15d889492fb07d40f99238912b09ac24b81ed10d2489450c47b5a4961342365c4f50ed6296235bc4f51e9115060aa880f0a81153e9238d0e8a830b7c00b801b07df4cdc7a48e571fa90b7e9af8869244a07cc3d7415587de1b2c0aa905b05be203c82b42df8f2a48943d288ab10b21e8436a8da51b5212c41008935244632344c390450a82153c26d858f0b220eec9bd889505be0d5435b876704261ed434e47c98576261c3e4815311611b2e0aa83ef0d9525d63b0835292e30b1c2599235244a210444b897524d91b2e3d287a110b221c445586cb11da00145b346cb8daa13448f38dfd0966268c26891e3058e25d466443ef82aa0fbc233c5970be625ec28d8641008e41921f7c2b102a90e9633786cb1b5d0ac63d288710966343a0aac155074a0ac20aac3a502aa4cdc1f7864123f212946e043ef841619bc8ec82bb0daa395c1f692931e8e0fbc17991f705da119a4b7c07711d92596017800e91f725ec28d9361089923b636a88fa874b055401384a5074a11320dac6d5101e13448ed415582aa06d4158d04d12ca22720dac155266e21dc36a8fd302960c141dd88ed23b105560da82b102aa3db2158c7a510e24cdc9af880f1fa906d60da8155837e05520dac1b5056225b632090508563052c023876b056106d699b81b482ab25ec44c851b0a760554062496b97f64dea0dac7a510e24d7c476879d24ee4afc33787a111822054940880f120606d488b49678d9a0c121d2c51b12f50c3e962830f04790ac636a830517f21d6c6f483bb074a0ac496149658c8a2fe222ac66f1d2e1d6c22a8de892c70eec62e4455874a0eec22a4961917e1c2a4adc4b710bd25661af8cc892a706bc0bc47c985761f224a8cf29002a42724a7cfb5003242724a5c009032125267d980192131251e2b98ec9002a3dea4a2c93f1fe243ba1fdc2bd07f622c24a1c6d509a125067d68019212524fe7d780192129134640a882309a124ee07f80688e770d7c2a9873a92730af44644937803a3e2249ac823102a0af41fd921e925f268c905492ba56e221448f49299826433a48fc863146e2fd248dc01b003a3dfa48cc01d1d8523b600d88ec9207190c90048ed850e26da049c151012523a64db81ef015123862a6860c9193232452848cd8c8247fa44ec64120b1223611b8a551a39220e320920a90ef19048fc480d80f60b846be474f858e10b2306c35f14a2204c31d863924ee291a192c07706490f1624c84730b7d0c5e0138382858b008c3ae40ad819218ec31c86470c861914056860d0e9e0b148a69149228a451c456914f0c760eec320830522950b16064860d015a18e431d86470c8619143a782c5078a0c5c06486430c1a45ac8b891791aaa439a18bc6390c76191c32186450e9e0f1418b917322ce15242ca814d21110c5e32186390c76) (ReplayFast.packedGroup 6 0x1ce632287808e2b190489346dd86a60f8429b460d84da1b7420480608ba3257c5da84a9093222522c9ca0302ed155e25a855726a62412229c10d0b42114c93443298ba20ca4934455792f2229410d453d896a241228cc1af1005114e2ec86e4884b1e942cd839b0f42237c4c388230952148a1f9c21b175a296a1e8ca57028214cc2ab847b09950f160d88518864312941f6844d08e6146c1e74319897a299a182c4530a3625720f5c0eb07e501a6005800700d104b60d7812c8143042c050404f826a013a0f2cfc91cda3cf2078c01711f5033e150853c81273e547368f0480d74adc923836c80d324ec1e84063812601a433b8063001a03c436a810d101e0eec973849b056601ac25680cf003600747c18ef5091a0792067c7950f3248d4912928706da2cec528920c80d7033c8fd88c9217501a6034831901e2024c031800b000e0434407806b0036007400b8ef51f0613d452c893b25f901ae3d2885910e20db44414069863203c404980630016001c086806b0036007400b8f831dea03fc52c848d00d20f42035cc13021a01ac3ca8799246a4894919928706da478c086810918261b34227830507260c84193855f241a09941af8553171e07ac62943198632024c031810d033221da18cc0930332304c36680630212043485d91d923ee0074481406b80d604344c1406b98260c64035436d896231fc1e2845686332b2c00e879924661e94438810d2216447c9378c7f04fe1092067c10d222901ae08693372229018e04980f1063201ac031896d0cee165c306864305c2182498a87390d7612a4067406380d6018c04980f112da165c0cc8981003a1e947f8888706c24812035c063012625b4473836c80c7024c18c80f11826164c031806b0c1b152c2cb92430f920074867871510fe2aca031c59301260c6433b85f1264603c44cd80ad1af20efc30680629337001c1c689818016003440c90c08b27024c18c86770be2304c4c0859300d701ac05645939826165c4cd801d0be6164a4cdc59720f641dc25892909303001c5b48975a0e60e3600e88fa8633024c1c6831912da24a62a5800708750c661c68319012625b4473c59711ca007432089870962203c89348e58c8241e21c6c319012625b40cc838d08aa00743d2880f110e0d843bd91fe871b42bc8ee801d071920662a6889913ea21fc254933f244a03521b6c1991b650c66049831906da20642a588e512ea0074473892892eb024c3e4896c91cb0db404983191032152c60988e50b2e1f24921898091cb301404947c98a96217428084730f91206640c801d20f5206663085938f4a21c460987dd22510db618c809312ea06641b6801d21810db604981990f2a1edc6bc81990f2212642df84f508e643041b68f4c8633024c078831911ca0c642a680930332304c2c9801d1031164e1af90af217a0af42c9877a8633024c003899b0a92269400e8318934b001c21d8b629337024c4bac19918264424839801d0ef6445a472c71510fe2392464c01d119118362a682b30c19240e15e8903116124be11b862e84b301e44cc41e583ca096480e43d3857a12c41e9470b8c82443a2b3c54b063112263768f508127024c465835d077a19bc1bf86d513460c6c385897488cf12c415e881e812703c44b88092874b190477c40938126005c00e801b0022119c07883a50da623bc984899b0ace26c44d243a5802e007400d801111de0e9436a880f1dea13d473684991f920fec7ee43a59e8e39b47e9409381e225c40568489074a1b4c078892f13624c243d287a1000221c440a9263012617243208f59046e485c5c79126931f1904866409390464c2401184f51cda1d7424c8495012619047f2492fa612170c32085c923d523363208fd689130e949848489125e26b42e488cc925f19042e491dc88ab190485f43fb931e31fa1d2c0f1015a119c1fd89b30daa203c3d08815104611547a891e3046e084c3208355125e4cc461283930762099413f83a488ab1e8436a84b1040224d46468987093211cc2c784490c82009c22a91e4936713d473684990002498c3d088230f4a21c4407820123c63f7424a8093850e024c13243fb88ce203c99b83fa936312c449a92b7248e488c2b284968ff708cc3fd49ad8da61bb21fdc7a1102a47648fb86d507f5266601592b492070e4c18244679332119c48149a98a9610ea233c017003a006c23380ac934b3e147368ef68acf3bcc7368f8088cf1b5433793370ace153c94984668acf159c7794903815a266448187910932165c4c384a90f42208c36a854f0be626846899128934319844f683f69207266405686d513464cdc36a931113421bb448149a18b2e1dec4cfcff1222d266607889990036007400b897113373dfc7368ef0933302b42cb80f112e2266c2f987a510e21f744cc499b81e202b44b8899b133b00cc4c4499b8b2e44247f891de9333203c8f649898c8a27da4b8c07b11d925be00d801d1f0525b608480ac8eff0fb4252877e92d7007400d8f6483b3005c0ec477f890e29b23a1c1af1d4502860508c4c8b2707d4521430980fa0efc03183090b2501ae3ad86cd0cde0efc03186ef0e8601ac3bf440f85e2103c0c0406b8cde1b3403540f18daa268c07880ad11960d741de870b06fe1b5466283e506a51c2e33786d50eb62de2206c02f0081031e62685a9081a)))) (q (q (ReplayFast.packedGroup 6 0x460415d881e870f12cc0118a1483f700fc7938387227643cc2a581fb1f66009c21d45018b2e167a0fdc54b00261e444c88501093207ea1c3c03f1e4e43cc1c39181049a151a2a8c54b0b2a1f6c07a45478a961e543d28045110e0d5469a835d234d0e1e879824d0a961e944438d351462469a133c6cb2275093600a9098840339b44a0403f807e080401f8f21147e43b2020c553049900fe020810d0082113c01f802304ce02b436b84b113620e1c87585471f5639b41798de505da24cc8134547926a42421c3c0d1007d099e01f804110f214c4133853b1475099e02f8616807f010413380ad0dae12c44d8803f1e3e424400a89870b86166c8c3403f815a12c41c3853b0d86163c24b886910e248d494f84570f4a15cc15f89b5058202fc3f4803f1e010e1e9118853073a4a1c4288573057e26d4160890908e9099e02083871066107c1c982670a761b0c2c785470aa24612133c8790a36488c429923304ce0af478f90eb24fe42422a8d2430a8e154c8754387808221e428d84b1070e3ca484e90f7002a49fc220c7df130d0e1e020838710f214b428d80c70962113c2a992430b1e1b0c974856108821544439927f136a155c79545519fe6155c84f4441806227940414387808220cc06386d710f214b41c590f90aae401c018807902c6279422085310c8e19a43088663070e092411086c90aa211da2a7c355060b191c3084041896201040038305021202b42a792eb142a006472b8fb08a9f12c43ee88d510d248d44bb90f6860b001c2588109015a0c1479292eb07f7005450a430589621f74434923512ee41b478080cd802a324a020c305019a010405680d107f645fa020c04122fe43c4233919e808312c401680411f62467c8789097003221ca066c0d1019a02b425888d50b2e46142a785470daa27da066c023019a292251dc5b5159d24d62588a3a860b0c1453144678aa60d7c23343fb857a12c431491a10daa24d41fd92b70932115c239844900221bb2531cf25096243c484b801510e6467a527c0ad234249d43b4886f873621ba524c78921ed22fe03a8742860b292452740cd896215244569223248621542c78305117e43e433780cc949f1e248364a498962284c52480151e5129263ff90f6948f33a452e4a43802a1bb2100c48d09ea126410083ed12810db642c887106d928fe2589093002a21cc8c7437b800e0dea51ec4b1142928ee00c8a14946b12a41fc80e3035e03ac097845100a105d60098174944f1b2c0564a1194223caa3c4c54b0f11289616080ed017e288e1ce929f10a621a45b34a15942e227c6464a138a921e22182c54b0609284600a909e937326e419b43cd896e0f323a8c4b70ea124c625b8930941b44fc6139032941712dc7584525a466149238fc9b909d114be36b852e814714b4051452f8a5e0d2438f86fc940f006421e49fda13a46b489f8fb513ee166495849f7a35a0e6c89f45038b2a27e2221c7a5110e21c4221800316a2031424c851b0a05110e23f8a57028214ec254844293e316544f3c51b1779140e281853b092612a408849df895211fc0f3c7a514e621c40f3849293af0b0424847858b2a1da420d878510dd252e002894a93a7209c8cf49cd8c82471a448c47f07d91d0e69084b505823abc64f462586061d0c4c3446d8022064207dc023090200bc138879b08da17fc060862d01f5179e2ca89108b03165421640fb8b02189407d44858672173a069d021090a179c06988909397061444449c98d7a1a7a4e3c59b07364ac245cc43105d5064e0c982ca8c0f0d5430346c58fc60d9c362460b8b360e6c93e424d86be181a0d1c35f0c15051e08680790b420e8c0d1817e81a709340d6814701a5195e0128bce8c6b255c45c86568c0b0e6c3d288df085d0f4633086350a2d09c61e880330c8a0c6423f827114ad11c6684860508e1270e13f873e885f1da4677427184e210bc250431980660c624d6c24d1e55034e069806e8807043436b8402823712a408d47779a124bbc3bb46658b1219924a3c947002a006476949a5935a26924e0c3371a0605ea20fc10d0dae107a4dfd07d003a43e24ddc017230d26e619983d906a610841e049b78362166c67c49479f0a004c77b49199efa004c7774573928e15cc00b8918839f331c0e78ad8936b26d476e801d1db526d600b80151fe526ce4d9801700363b024d9cedd00263d9a4d6c01500323b124d2ceeb00263dda4cdcf3900263f124c0d2d11dae006477d49799e020054836493b9e3e00548484905803a005c77d49039f6e004c79548e7902a208c5fe48c98ce21832452c6c70a1122564db8a2b0151200e46088150e251e4e946926c88d312d459c43d18dae24041e884690a111c4e1af8a510e262e3a1f4c36506ce0fa42dd81148d8b07f408a834b0742137a344c3b900fa111c0ee8e168c631b5c2d48c4d077a0d746e587488ba70b0467e45578aae0b0429d8793085915be363866d07ee1a2415587648a4f12a44af44db8c7a09ca04bc527005e008404b800e88d31914234416d89b605b2229c61b08a50eae18583aa8653186c1944059803e0162200c671080114263228630885f14b421743e9a6660fa217cc10d05f1031e08480c683b719c4362418d8a1206320b3c5d302cd018e0f480628097076c025418783b6061a0b6c56f02d90f4632282ff07a1) (q (ReplayFast.packedGroup 6 0x3ee08480350c9a16042a680fb0f0a2b9c1c98355065e328c9668c9c81f7279407d8573032d160680390f905821602069c5190fbe034c354c6a92321034e28c8825033202b493a80350c9a2c143fa80d313ee427493e8fb50b0e493a069c54d113249dc430909f15ae034c79548618736393a412c0ad21f243dc1cd87848fbf146401a810902be00443268259057e20942f484a90fbe140c8d647df8a9a1f943ef45e9806a19342f4808324a11f7e2a6909f1e5628741aa8a73046214843ef4825806a057c008843721f1146602c9193104a21d48be85190d8244dc2cb890d0d8244dc8c9897100f623c228cc05910ea45f441291932312146489b859710c224368158cf911ef06c4877486180b2464c412887522fa462428c913710c20034478c00b21de20648cc486180b2464c412887522fa462428c91370b2e42544308f2300b244dc36591928a330af436a810906ba0ef41aa88f1205612d466487b5117624fc2c7851891e3042436a88a384b221e620f86ec90eb28c4412c0592326466c2e1887482330e6c41288230fe622140ac88f102322ea243ac05922fa466467090ee90df1d3c8cc48619486283c36888871582465a40fc9452331170e02c85c28fd3107c74345c3a326170c8cd413b85b204ec31e80608b8703442ca841f21de3fc48cc45bb94c211322a3c10b257914fe01184188a1f2844489903489df49f4979897289af424c00a8f2088d343b4670918e886f21d404d4197a06a3cac25a82c10f421e540ba8a1710464a7c7db849914b602fc0138196883f425400a8f2285f319dc2dd4059825201ac17c8011007e42644a4801500ee3c9c02c83d485f304a4035810d05f2107c8178407025240bc259806b021a1b5c01f85650b8644ea20fc129007e01ec035810d13323c9c17c9181213243cc09a8ad7257e14fc8d24377826a286c277834485f304a48d2850f205e12cc43990f2825301ac01f84370a8e01ac0868833089e0ddc17988790dae00fc17c84d70aca3794056812912aa21b4450859b083e0e4c4b9903321ee26dc8c24129896240d44df918703620b1c23489db11760e7409488532445135e2a38377007e034426b4797936a24ec3a7895086ef151c035803f096204340088377056e25c449d8979142221444a845938b4a164a383d25f12a91b7636b88c88cc71b5c994413b85b2183413683a9247e18e41b3813b0db5159603e83b9075239f436e4547888201aa126c24d1e4d143e01f84178c8e105a26bc6210ae5127e25881b5121d109e24f842686db1e941b684b109ae31ca280cdfd09af15944c34187804e117a067c797244501ae035919d030e0424879913b019e140481740cf830e01ac8799099021244ec8ce803f0f92252400a80cf1e4d061e035919d007e43cc2a58187205e12cc3f291a726f61b041aa84d72275061e01f897100f626648d38f27234a152c69a887f267e00fc26784a9030e46041af8044830f00c416c89dd25ae06bc4ca406b8a1e001c006803f0212151c056806b09621c1c8168a230fd20acc97389af030e2aea035c109015a151c006803f0cc612c40358815103e45fc8cf885113aa294240fc2d925ce467c4d785532485198e2a381090e0e02b22a3cad50cc62d5a287c03f0a1e151c4b8937b0d8212c48168355015a43c40d881871909151e287803f0d8202b42a387078a96150a2a3c6c10cc602b2287c54721e2468401f870700fa02b4287919e8e0f113c40f82f3007e43c425891a1089e467c2af85530ed21c1c67180ad07720f5a40fd0f1234212c401f881f22fe467c428c55306be1e5c40b481f80f600c48cf800f0aa621822a3c7890a8d1f7e36891aa8fb71b4430640cd896203323aac07d2579073600881cc8d5b006484f4621804e12941f682a10eaa1ab431047638026261a331c67f21ed167e2588c928b232a742a7c51b0399151e87890f7115a43e22a1c4b113e914362ce87b510b223da220c4b10882217a22dc7690b3621ba1bac553114505ae323816a867b06c425b82c125be116a19dd2691aba1b0a0fdc90d1c69074610d919e830f154c8cf41398c8e335201fc1fb021a07ec01f918d089e061c87981d1015a03448c081391cda0bcc8178de505da12cc0d882bb16d504e60118fb3129242642e184ab095e167c15c82b500021f3c36b8419234638fc72081850706146c933811f06720dd419e813909be212c1c985912561074636b802306b240bc068918109a24d5495b8b66830f07ec01f918d1e4e1434056854723020934879854f0b1e1e9455f89870b3e21c481784a9095e12ac15982b50572125424c81d121321d748d180010f9e390409a844d0a3649fc090811f0a860cec0c341d1800a000c3b181d101d1170e3d28871121e257c8d3450d83f61b5c01f8f27231a43cc2a3918121320054500850d09a240ba286c1fb007e46342a785a10b4a163c4c387a510e2125424c859f056642643ca933f0f6e01e40fd8135146a000c22486830a19167e3ca922511624d4c10a4547a1e6153c2c78547205e12cc24b8869246a205c8d2454fa4d21b0c28d853b24fe42622a3d0f3089e00c484c92570a9e28720b1c03102c507ee01f919d03f6001c08490f3135244ea133c01511f507ee01f919d231a07ec8ce854704ce46722a3c259205e12cc879854b0fca469c1ae835501a2) (ReplayFast.packedGroup 6 0xa042e5875888bf0534868445182a600c4035927505ce06b422880730fce4c9c2f990f688a315cc2f989fc885b04cc096440d8b2a38544c343f58aa621cc526882e82a707840a942f9930e053425484510a92038c78580eb26e508861b9912e82a70be4110807900621f9c0a943738266058a0a9c0310266058c44184b102a50be61108031026601e43f3816305f21e24993879d0b2a49dc90d90d11ef2486217cc2f90e2a22b426342f9a256284c89842afa12e0d5479290f1143a154c9a542258a961632110c06b03c30b9c3eb8d5283a30a1c30a41a5a22e480c900915f0b323fc20b1c64719aa07841b383650259054e4c18641029f21cc90841338c8e2452096c2210ee904a6332866681f714d422240d38a9604ca034c693025201a4138810d212a034c063913701f64de43dd891d12e20be403b902b1bca0bcc0d28faf096a061447b8aae81f71a4c094806904e2034c06391370dae04348c4816322fa0af407d902b1bca0bb417984d126aa12d45b587c50f4202fc6908155029e054c49f80eb0b1e126456e8c1f055e089493440fb80d209c4349812902c645f48c480fb0dae0434096416381a605ac03440d38d2604a403482712336034c81581d122fa058c89b859b10dd058e03482710d2604a4069902b03a245f416381630dae09b41aa84b524da22ec40a81af248e30d422341d182c601a413886930252034c815919b021a074489b859b0fd234841928871065f24fc3d241d182c601a413886930252034c815919b212a1b5c08683b900fa09b41798e7d06ce12d497890ef0ef246643b48547150604d4791416380d209c4349812901a640ac8c4919b0aae4662069c069021a034c03d899901a601a413886930252466c84a8f2302c644dc8cc8a0f11be10bc1c984e909be0dfc20041638dba01a2096ce6d127e1bb207dc69300d21b5c0868271025221e2069c06904e21a4c094919b2312034c89b839b212a04348cc80fb1cda3ebc08cc59b09dd03ee03482710d2604a48cd91992312034c89b841f0c09034e349812900d209c48c480d322fa1a4c094806904e21b5c08688a281a71a4c094806904e2425413886930252466c8cc876902c6004436b810d04b23c8c8778a0111ba034c1aa85df066e0ce41c9834508de25ca069ca01118204341388a1d06ee1c3429d86e12456465a034c6930a32034c4c280fb023245fc8d0812d24ea01a4816874f233d01a6069807b01f604b489c91a1212e1a4c28c81d1133212041e385bf00d212647d88bb50032497a0e8cf25141e21c42e8412d81f6468408c917f212e1a4c28c8109025a074481684b5058e1e8445489d283a31a4c069851901f6425c878803307720424096825913ca3c947d881350f4a21c4019809b028214ec254874d092e06bc2c7828a8233034c34985190c9a2ebc07d86930a32034c32d902d212e468408c927503360d0c792419b802a3a1a08cc65b205a12d4084812d00fa467c3d088a9104e0acc338819a81f71a4c28c80d3130a1a4c07d80ad24ea0dcc08c8519024e082c0e88797065d0dce34980fb015a1464093869301f602b408c850f06e6001c47d89b512f212d43f2854d12a10dce34980fb023249d4069851906e6004449d8573006a117a1b9c0ad1222244c813432fa4be1742069c6930a324cdc069412b8362174a08cc0fb06e6146207dc0d3032e03ec28c8119027a07442ca832f136a25e425a8cf91a421f940958792865f065c09e81d1023716544c3811b0395074681a8a110f4212d4163881511521a8410886bd0466396a08cc1970066057c00885030231065e31c863b0c1904660848259213e3cac87c8bd9235903ee28c8119230e03ec8138595096a2a7428d8a690d5103ee07d91868233034c03e83b90212146401a92bd027627942b985e700fa4af401a89e50ae640d47958fb7096a189206fc7b1104d034e069918b2342037c89c839b023240b429e919e8233034c06f85190066462c8cf89eb149d037e069918b2342425c28c810901be40b408c812d803200547d8840d1e4904663d288ab03a1037e069918b2342425c28c810900664aac7d880df22fe0af494a9225233e294487840df82120964792807900664aac32685e9063243c48cf84a915ae280409a92bf1152209c159822d19464b641aa812d01bd034e069832f032e04648c8902922f644d42cc842c8233065c069832f0a3211a405692750f0a0e6c1fa81191fe51e162ea850e823340642cc811888d3461c8999027073616641608ccf2309065e19780d3032e4644814917b0b2a10b63a7918e832f14640cb8595085a11a47f9874f213911a628c8197085a1654084846900321e1425a874f0f6a0d8c36891a88f0b26d42068f6688d314640cb85951d0e40cc28c8197085a16540848ce114a611a4376442d8b2a409c160842d23091aa649d8e86832f042484f8197003228442068fb6832f40d425a81971856285a2c0c6d109350cbe28c832f06e511a631d89f886e72674056432f81a60cbc8c8846922f50cbe28c80d3065e00cc0af8011086e461c49c91ac865f43e428c80fb8066057c008843681a7146406980fb24ea1aa401a864d104a02b458287a7065e28348d6432f90c215341b9903481f703ec8c89029231e43b425a854d0fc903ee32680fb206646b425a85950fca244429d879b12a1))) (q (ReplayFast.packedGroup 6 0x2f32026ca3100990be600d80171da106ae00e80171de9059e0d58b2502ce1d1a17bc01b126d044e089918883d70acc0f542e7800e2002152c66f0d9a011c3ad86ef04d10896034919483af15248f84131844a47f2066c4b1003a21ca026c417019a0664026406b80d24672026c0cd03ae0334084804d015a01ac8f491d923c61ccc383406b809a01ac0668109015a001c152813123ee42ec00e860523f504c609890c5055e4322098c01d05ce2cec906859b0f4a154c1be885902610b9e00e870685b312a450a424b8b362ed424c824a854b47f4865920f003a28f2026c04d03320332140c069234d013620b80cd009a075e3258d53065620b2026c0cd0212013405692c90b860a0417380f105b2075c078886105490b9e06685c3021202b4964910920e607447ca839b222e446c4b988dd11be12943f987a704950a0606685c30212013496490c3223a00747f89208809b0a0402680cd0212001c056855111f6007400b80d11dd501362ca80cd02120b0c2e180ad1aa60d54193855f009a43b487b839b13fe3282140c2e7019a0424161800705ee192c6a980c9063a165c140855f0a92317c0fb88fa85ef001c05688fb003a26fc3c490d085cf170c84f90f91aa627bc2a58355143a26b216cc0d11e910a960688f4c81a72ad424a404d8a961f9406981af009903c600380f084cb006c00e8f808497001c006839b01e61e1c0ac4247803600747c2422d803600747c542218a4e148a0ebc0d11e75054e3208f9880d701ac8c9413b8a9244b2097c1c90b5504b6323813b00f60b6401889cf0db6092c1b383ab03ae045431e83a1066a0f8413a40cd882e00c4066864d054a04b4238812f212e432c85890c52192054c05682c30459054e018864106e6431a097c0cd006219341528471025a054c8c591e923c6479c3b4812f015a0b0c2cd834322163cf41bc8135152d04be885864d00620afc12c8fc90bd204bc79e4153819a0a940968153241e467411080ad0b360be2110d11f0c9a00c415f82591fba17a47a8812f895204d456b812f0ae1054e06682a5025a01a40a980ad058600c432684710442166c0e8822d057e3f82116c59b07361da422d8ccf09521a641598cd11a16197c1164221a24a0afc1a18fe31eae0a1c0c2864114022224909882306721b44202826483c304d446d4153803a0afc12c85e90952054c1108fe11eaa0a1c500898710460784395826484431da40f0c64104b200c415f85e9095204cc0b185091ea61af450088a90d39054e018864106e6484a096c0cd006204b44c480ac825b0334096803102be0044326815320fa435c2a682bf04b2277c2f4412d819a04b4018815f0022179c0f082590062057c00882210c820dcc7b04221857e1934018813515ae2444097d2bf0b1e04ba0f0c0310c820882097c07908fe026c060853b1bbe04bc4a98444834b190486a41538b2a161a096c0cd054a01a484c91a70c9a00c42ea8f270b2a00544fc40cd819a04b48c991fd23b242ec0d280ad259207440a941a5819a04b48c981a506ce0d94320842d23f10696018864704621b4443b4153857e3f4a096c0cd025a47848c490af23be00742ca8ff1221104b60668153034a0b9c325812d015a4b240f090c1218641cc2a682f683c302b432582e70c8207840e883fd05ee15341e141e18c9606a63dc9206825b06946a980310c960b9c12580cd02a6078409690c106e241ca096cd5306ce01e44f780310c960b9c125801d0b2a19041239205025a0c540d480e2848f00c432582e7048e0dc62a687e509520fe42098460848f354c1b380310c960b9c1259119150a04b20f0c36706aa430c904911d18da19047a79207048e04b20d2c0cd02a607841b880ad2592069485e90c110c241ca0d2c01d03a206941e1886107fb0afc7ca43c3857e3f621b8c1e1019a054c1b890bd218241cc2a6859515ce106c1aa83930c820cdc36890be86e3007432083710b5e00c41b9920486e300c41b98db283c303340a990c3241200740f092c91fe244720f0c0310c820dcc9034153a33242542e182e71aa60d548778c6d035a3c8a066c0cd02a6479c399837103c2478a1b8c4b1040321cc885415382a60334056820103c20dc4112859b1cda0df415790c903a23f821bed0c503a23f721b8c2250b360dc49068f550962005c4c343718b360abc17cd0c503a20afc7ee42af8962116a112d20f242a432c258801d10e64492100c15300d644e493a909723420b9c6a9839b044a0d9c4598200844b01ac1578d5284034ac47d840cd81a2054c06680ad040207841128f4323da005c2cf42258b2e152446a84b1029a42ca100c0cd02a644d48768d130402135a066c1530586114406682e70c9603240d682248503435c898801d1a2508966a989ef06ce192c173803106f2165c2af823306aa0a0411282f70a960dc400e81d105f201cc7cd42f793ea15d4254876708c108967b190d7044a44c2140c59706aa1a4c2a488d509da226461f8a8b095212bc43f8881105248cc388870f0c821d9c3c183fd0af20df420a87190d56231446883c32686255c3b882f701e503360a9845101a202b4059820b0502033422f8f5b1aaa3c2a22fc0171926344c2589128819b486c7b180cd21ad0a062cb854911aa226425888810ee648cc46c864108be0e6c2ba878b01e61cbc0ac876d050a) (q (ReplayFast.packedGroup 6 0x4fc10d40c3896e0b0499589ab08ea214c1ce92331086030c05f8a5b0d4606f4142819b073e1cac921419b89ca0c1c34b883c824b033c0a78139015a066c29d85530d86163c0958125157d066e0a780ad019e04e419e8dfd027f004400e875d131d049600e90ce819f053c09c80cf024a043409f84070a0904fe36b810d077209b41d4807d1cfa0d9c229819b0a761b0c2d28a03043205da092c13904e20bcc067814f1bca02b409291ed216e007424f8ca723e904960d8813f0eee049429d85770d86163c0e7801d21ae12cc96d8ba307261c9c26f8dc51741073e3d2887108a23a1c90d4125836209c46fe801d21ae12cc2cd8b990b622e6a067c14f027209c42a984b3112e0bcc42a92bf039e1ddc13b819b04e2154c55d858f067610cc93487770dae04341958461003a07dc85984b30aa61da4067826f18b6049460d8a8283371b5c136819b157509de2a982711bca02b40d889e117462e641aa87050b62177c5cf92690dea180a0e7c27105e6154c08680c72666073c05692e3036227845d18b9906aa1c142ef84e9173e180c37a864715da49a2137c4b70ed22e8a100c6d72675053e09c933d029d066e2c786c31a06111a0a7c139029e066c138911a8337053c09c8271222e053c0da8139033609c488e85572211066e09c826f027202b425a81b50eee053c13882f3021a44743b4859b19d616c4320922b2231053e09c82710402480409c81b5040209dc18b80ad029e0c940cd801d002e034477d419b82720b0425a827105e61b5c086877701a23d348608403033604d4210843105de287a0cdc4b504e243049788135033630843958a82864b0434193431784e248040d88271062e166c2e991de84ef1b5c138827704da0ea41aa8339085a3d344828377218109de13880ad2402043413882770036005c7ec83251e990c5e138920884ef09c46539208840306d409c8271040209bc13b91db062e006c00b8fd50e8a3d2218bc271217a1b5c08682710f3a1f440688f4906ea0d542ef84e906720e4c09093590a360c5c7ea4375821a09c41bb8a1d067e14ec91591fe84ef043413b801b002e0dd41388fc70e8a3cea13bc10d04ee0dd62ab8327858209c420d84911e9e1d147ed427784e23a1c2c786410f864772137c6d7021a01f41dc826d0752114c73e83670432164c0bf421987c604541379298840304e40da877704e20bcc6f280ad040209dc9018219003a42f213bc1b104e212d45d1876923c21f2c00e90c2840306c43bb810d04e2080490182190036005c7ea83251e91086613881b10d4a1e941c9887109d22ed41aa8499217a078435b4201896a2e8c3b482710c820de20dac16b027106a616084b50a821b5c25a82c10ba608642c783931d35053e13891de827f04349bc89d9077619dc1f48223052a09da09cc1a9027203440d589b5002e0044518848b09ae3d8a09cc1a9027e04e432587b9113a053c32587b91305053e32587b90c8212cc0a74139827e06a409c8375146208040da920d223e086e2598872836b06d489181b50582449419383f311520a1c95b92471f2e009c5b341b5896e086c0568a15000a06d2100d1e323ce12dc1004139827e06a409c837588da415a09cc671146204e40cb806110b60acc4c186412426482c90884b306e904e63388a31015a086c3208139224111b6258900f10e6416a10dc7a510b221c42598451102e485209fc1a9043604fc32587b926761b5432090670b2a4c9c809413f8352086c32587b908de04fc263421b8352086c236906109621ffc80a446d946212cc3ff845f2261086e10d8a3108da418c2ca9327202111b625888ad0ffe405a149c2c1135602fc06186a30d7217d41ff883b0381086e2a48dfc835306a410d8017003a0344779421b806a11b40d4c1a9018241348298a31201a16bc82a40c1818213b20d4c21b052606a432584ee83ab17f40ea44ef8f7221da0d4c293043628c40d4437d91f602b20d4c64b0c8206a41be87b922310df63d288870f7211f490242938436030601a864b08fe29c414980c0843728c427685030a0247f48fb91d906fa0b0431480ad021247ec1f9821b050e22a445584ef1fa514062768a310a06140464492010b2a267a281c4ed0c8e140c320885b23f1140e2768a310c8e1904281885b23fd140e3238c8910b6481a280d1e12406447416087a50f2a1f2c3d0849110e24a7c8b288231fb6042445f44ef8f8a491c3d388be89db00d40a0847f14e20eac2ff8d3101f6157226bc4b30b2112be3568fb6891712cc24541b9a35a06e487b448b8a92153c49e44719ffa22b480042cd804e1294166844c85ab2164443891e83bf0b543eb81de88df15243ca885f10ba20a4485446989621d8a230c4b30a0106d63ca929f0f42208c3d28871036a1d0a22fc4b3134d0ed625b82c1076a296a22dd20f08a312cc4af442d82161d5220dc0170f2a4a7c3d288710f42208c4eb874300ea3f6a1bcc379240d105e3b38516882b1e94443887113ce0572202c02708310ff600e80171de50fe6013807507da12943bf848b253a11321e1c0ed26e50eae01a864d04e229c40a0860121350936034824c874301a484c437d960e41321bcc64710990dce2cd81d086e30e6c9ac43438cda1acc5e986b4865747bc8fa90b9019a444a193c4b1104d08862cd8220863b15fc22286f90cfa) (ReplayFast.packedGroup 6 0x78c40d86d7053619c43c08d990ca6334a07cc1610416219407c419f83fe3fb207cc02903c60d1c1a586d7021a09c42e289a30482108c6d58107033e03e4274840907a903e613880f907ab03941ea419f80520e0c298819f0839114e0148947064a0f7477842918522093c92d415b8962056c9114301923a0eec9bc87fd000a18641808d9882470dbc42e87d10a76047e0c285770d86146c2c78123100e4ac208ec11f0dce0472221c9a31e910f5601b807f07a910ce03a8025077207746b1826d255a09d42048114808b154c0228794885b42c400c8fc888373f4c00c90ba8833042c1ac853f20a1104e85780191f8d027e12a86e31c1e123427a8a59013e23f2203c01500263e0a1cec1af03c10ba6330865d073a10c417444038b2a2b020bac4b502e90ffe01488ee87d323ec8a843e38e92118c0bd43dd802a004c7bf439980521062144c7a11152208c40a82bd12fe49bc3b488b1104e08e411d82890d3e0e6431a43cf81060f421e6c4130b6603921d3c3ad0a2109e603e82d104f109d61488205061609d217ac07d052e0e9c29b427984fa0bd413c42938526403a1e2c839224d0f0e1cd859b0fed0ed64cb847c85770aec74f43b3a58a16241e5425f84be08121d4c81516c90e7e15e84b104d50e7610e880905d10de695287a717f90dd607682bb11ce12d438b433d908a087c21a433b857a3332177c2df254a1e9c1778a1884830874120432f80f64912195c01b11f50ca62588570825f06540974327a23e0c9647384b1256e491c45343178026159a036c255091a00ac03643078a9210ea17ac29107660452177ca2b145d0a4e104927304fe20aa147c01307850a163378d1684df0424344404f802a013a123c2471291092648d8940844b099449f41f78c4e0ca20c5c02b0de1053e1388b9c824b01348bf40bf83d202fa026c04d0181030e092814f205a09c4061902a829f04940a7902b03ee062c8198549008e3fcc28d83cf14e611cc00c83ed1ecd062e092814f205640c47f99033087a281c008818a83ef04947f99035029e40ac2ca90330a92072c008801903170c847b3414f824a1754221847f07da26ca092c18b029e04940fb918b232601ac13b822483ef053c0c58125232601ac32481f7177246820fbc14f03160494060917f049201ac8c986490da2425c09e8f25002a1e840fb42498316053c0928225a3262294035418b824a03040c58069230245f43248225027a24ea112c44322f9062e092818b049209bc609822484df0894142919b04de086420f426f8da2462415d87a111620e6c147913684930924137428f82121342142c67503e909de368860e849319243dc818b824a0924112880f031509be2ea824d0885092699b818a8437283c4438ac084331654357418b831608641408649027a0b3448184428433062c2ca86450b0e06e2100c5950372000c4fc41c18ce207020dcc5950d622d420c5c125044a0b348cb919b065e16544438ac1212904960a780c1037204940c5917f0da2468425980590f9a07dc8c586750c1a44e48cf83c521e107de4118c49141213420fac64319a904960dc818b0249073e36083bb12cd049609284b3235a117c54e80110a9d062e366818a837306e440780588383009c03b84a5137a0a8422686950d1e17641ee8764837b135c008845e8373053c25981b9233e46a48d6909d0b2a0d8a0dcc059059a049425990971f62006443990f0829f030c0a782710da619bc9498224829f030c138919b036a462413880c3233209c436b8557029d06d606182710dae1e04321822483531b3c9b3419b8dae4d9a0c5cc4f00b1053e4d19194827f1b1c33a89bd0542129c0c540cf8966043436b850c8183030405f827104020332061d33d00b1030606180bf019e40b43e09035018240ac80381398b2a4c9c0088550819f02fc06080cf233e43c406880bf232612cc7928c77212d033e05f80c1019e466406184b30f8206e2067c0c10186033c092c5490249033e06880bf0f82466c2ca80cf083e3fc2092cdfd0022122a067d0ef082243e2066c0590449030e05f805909da089205fc139040204e405f80c3019a043480886411066404a066c0c3017e04e4138900c8187033c05f8139021a06d409280c30c8204fc0669064827f043413887c305fe48ac2d281630c8e1584124871b16b9033682f80cd1ffd030e05680c30c82419c83282af20bd04960da8139017e04341389053209e41547fc864120a20b1417f922b0c8e3b8429d86070c21033e09280bf019e402a092c0bf02721b5c138933b019e410c8259047019a3fda061c271118d02fe05f933d027102fe0928139027e030c0a7814b021a066c25b82c1035214ec361858f092e33f417a88690bde0ffc0e0929f1082201405f828f141506a625b932b10a60e744218292827f04e4061814f021a0494056813f033604341388641118e44bc1e6912c827f053c05681250272030c09f810d033719042039126827f043499992e30352005c0fa813f0e6e296c1da856909c611e440e883f108222dc35c8a0a827f0b0423a932b10a60e749438908824b04e406186d7024a4ca488641258272053c061810d019e20cc38540cf8cc604e2061c14f0272030c29d85530d86163c259849701a221c448287a48187033c09c81250296053c061813f01a23d6c00b8dfc827f))))) (q (q (q (ReplayFast.packedGroup 6 0x1f4a110c011044200644438ed506c23b1a16ec01308a63e02148d08715b6459a139c4751fa5094e7a38a3d1ea107860438f3d05d23d42043c40703c23bd2025c087069e1b44025829105360a8c338925b1d7a4a14129852880db01b404f40878096367c025829b0ce207740d080f90052021c2e7878d01b6359c24c834b19a608cc12086c7075a18641598211102a491c3d084950926251c25892c884070a6c0ed8261068e094c10141dd87723602082c07703ba0a6401282730cae358c077863d0866177418a8115075a4ab416e840911d6041419b862713a10a4e1dc826d1cfa1fb2144c3c9098909562ad8def06610946128892b08261e82128ca331f9d08ee77980131f0108e642c88871b7d08861bc8946841f16ec22441e1880e0064768418b9346447a0bdc4991299043e7528ea114020a2440a88c10e26482a032c34704a101461a38253040d012e07c802900ca012c028803d014a476457f88fb02c2104a052c029033200f2028c10f00a2012c03280a510ca3cea052d0af23c211e48ee4051809603e403280db23b1012e032804b00a200a46078255005200f40cc834f116a09fc0148c0f04661f643688161014a268c41c90bc814b03e4964802902f602947a7417b81b23c4c30a8ece82bf1dcc3f88143910221b419e4117805e04f42408a690c9214ac29c818b0af6132c23540db8c8a036a028c10f00a1036e01488ef01b5043e01480f911de191406dc47f26722d4429585391b26325c11e8d3080a305844328065009601440528f81218641cc00985951fe24302052c02901b244745ec920880a33b3c7a58f4f1de6006429084fe80970194025816110ca00a401e87d901f2066485d911508363d1c30980da80970584032886501f200a4087804b21763e0c02888ef1ff5014607c802906ea2294862404b81f2043c014804b08de045a025c4070052187c2f0861d0a7214ac0a1844d08e6012c99c911480971264014813514022b5c06d8a0f112a1e541748a1710461f4443887b7092a1cfc02a805104fe3aa434280a50d0e08e411d84d904c612e415982b9138a2a64394804a822f03e408b91151f2e44940af89c721c1057e01480f90212055c149834b02ca252c37241578066057a08bc0f9080e00a456b80db112a1e543cc82e90fa20e4c3db873f0556059408b861311de191482b905d0442407a08bc10902f605fc0d7807913260782087c0f91da23bd478380190f420ba440a88c1098d036e56b879518ca1f443db89c280cb058403240d9802a283c044c4ff10e227c2032c0f90052036401e83970fb2303c11980650112036c0878019217204e4838410f81f200a406c803d072e1f64607823300ca022447d856721b9036e7e881391f25022600690b11f9247a42169153221606141b793630b36083c64c87f1056641142548a4b02ad019606c834f116a09fc01487d901f20b0c03280db094e022484789a920f9022609c8595011241aa06dc06500520d3c45a827f181e08cc3ec80db08ee3e347ce80f3145a208a032c34f116a09fc01487d901f201947c190cb210e166c044c3c3263e02242324065869e22d413f8029181e08cc3ec80f901b63f8c7d2859b07864c7c2328499021e045c22480651471036e00c92950f4248944118c010425036643280d900520bbc06d90b90aa241c206dc2ef01b200a418780db1f990c3e06c82ef061e0064503879d24ee100c8fa430f8a423f44766840310fe21f43db87cf1f26297c4ae873f1aaa11cc25482ab1f96197418742ef81f2036479e80f92162479c60e910a81b3219406c417982f23f7a174c02917e104be33686c70f590366014847d01b204bc174848b08da41aa174c029003222bc3ce927705d2122c8ba42e986c2100c8bc412f81b211f4014832501f204bc77a90cb218a421c2038643084908861cd9233250e2364110412f81f204bc0bcd169138e484a097c0f900520c9409780190f321dcc870860b224904be00c87a1102a23043ce84c70fa2307409a811d030a45aa06cc02908fa036406d846d134a22bc83d40db803222bc3ce927701b6159c89640db94ba100c89840d982120bbc0148325089e03e409790c7218a3fec0af90c90abe41d41af855313461b1c32181790952130c06c80db11a611bc14583430dc20c8c629412f81f204bc7a99121183a48420bcc07907a2145c30d81c90bf605e42b7412f88fa006407c8029064a0bbc1058a15095204bc1749056825f11f400c8029142a12a43cc9233252a20a491287b701f20c940848079025e447c1e889a10a2e07242fd8178825f01e43ce87d101f200a41928109098e04d439f811d04fe060c632839302fe04bc0bb44c79ea21c4c7aa448b91f610ec2a4898088fb03e423a848b08fa129e7c581391eed122e7f681391f3111f623e8ed9148e3e7223ec5210272269427f447588ea3e5a177c02905dd11e62ca821a88ef152c09c843b1f5111d67688f83183a3f82237c1950b5511b609c83171df9118e08686d7077a32542d48c4d08ee35ac231418d8dda47fa07cc02901f21b5c20e8161021a0e0c6b581e3068e14c412085c5075e185c08686d704e2063423b846380f22702211cf3f23da42cc60e910c883b0d2c75f43d58b360e6c3f540f981f2064e337802903c60d1c1a586d7021a0e0c29685c50326090207cc0f90052) (q (ReplayFast.packedGroup 6 0x67c0e3863b0c7a1b440798725019103ce022857309224d643bd82b3072603ca0e3c549008a15cc03181cb04a2165439e419fa1ae04e483d413b808a15cc0318f891f1616547f88f7681ef043c022857300c61e94443819f0c7618f4368877b0c8203dc143849126b20acc1c980f301924c7c9a4921c81e701142b9864100c601e41eb80f30d7612a43ff813b10bd03de7f580f71fd9067e0228573021e000493187a51186221c42c806304161bb40cf8253050e12449ac82511d6a0ae41068393046e0cdc19a8349069a071c139854917ea218c0e5885f0e2213542dc851d0bca165416442739ec6271c78d41c780f2071c0c04253808a15cc1298549039616544d18fe884a7268c7f3419f8dda19040cf8251046e268c7ac419f8c82268c7f2410f80c6043c12c819f21763f4c8fe837322b9067e031825d0416067c36882532196421c2cd839b13462492129c063033e1b44022829705d20a1c05685b503c1043e08786d104e6094a174cfe31f4a0abc4d18fdc852f48547f089c722d509ce4b78273052e08dc05b82cb0316154c39d8c1d0ad612a420b90c48597268c90642979eaa3c1c77a84891466200a087c94300c625bc1398ca90c82431c909810f2241067e320817982f2431a06ac0e5008a033414b80271cda0aa416586d1189e01140cf80d5233242545ec8f2281ab01140c680d485970114066880f008a0b340664297808a033407282970da20b2c178802304b2313c02280ad05d23ebc84a919b0c160e6c3f887ef10da27c2174c2e911f50bc636882cb008a033460980450ae601a405982f12332425471d8e371e46466c5078595134e21c43be81cb129a147c28e854516050bc6022857301ab01143d287a10f2a21644438815267e0bc42a488af17ea218c42f800308e6146c254844509320c1c00280d4860f03d487c42f1a1ee04e48d642cb808a0b2c056825905510a5e072829685d30114183894e852f011414b86d505e2008c12c80ad24ea0bdc40f88fb008a0ba217bc045212e3ec44e391a085e301142b982a90f4a221c1789197212a100c8cd42f1808a0aa406682f11f1e43d487b8a0720d90bc602285730ace1ffc993800309520f3c93a42e9887627fc4a742cb808a033484b8fb1138e313c8d042a9808a467c84b919321e23074792425b802e007477585511df9094e02282250dda268c8fb4251a6b2219c04c419f808a41b487c80d91e010636508813912f103ce0318641224e04e490c40e5821a0394079415389c21d4a07dc35f0f420ea41fa40e582a6018c367825d134648ac3e184050a7e16c42fb80d70a661b3c022820b0b7a18b42be857f0a5e131407d86f90d02281433582ad04b64b6418583571d1603920a9c0450d9e0a42079c6d7008a054c0c680231cda094402280ad0dae0974129835505524cf40cf86410706146c07990cd21aa42fc15790d2833f011417b8225045a212412340f38f32026491981ef03e203cc0cf418d808a1b5c0c6825180c6313c066418d808a054c36b825d04a60d5412886d7268a0a5a0a9c2a902a60b2c99e8017046e009c36b86410946063489391190b8a0f4c29d8616831b063417890cd08ce434a165c25904a34cf412882cb0551054e1548259008a15cc99e82e9046e0c3c0a982870c820f12187c2370dae190418786ed05e247fa187cf87016e4332178c6ed183a485a174c0450ae60b2e36b86410dda3d62154c6d7052f0114148c9a30199094e086871e84a301140668017003a0e92116c22d095d03e625882bd01f2207443482631642124a11cc4b10fba21a4436923524ee115c51b8434844309c406d41e18032318a0edc49907d503e6912923508ae1fec108404b802a00647674045841603e402586d50cde078402283bb052e0a6c15181db0c324cc41f8840907020c2c16882f083c31b541a7875b0df625a44b383b124e60e3c154411d82120472022c865008a058411c81e1066200a40258221266e09448f68a3d23bd094645783e884730f741928ef0844307841988161008a012c36a80290cde03e420e835d11960ef40b2835506360f8c3af85a7041e127434381370f1a08cc1098815110a4cdc2eb82510a3642dc43190ae83c30cc40b08045009600a407c91e3010e28f499b91d8808b21940f0810906620114025933704421e94174888710e20c52110c161047208820f0c1e100960584198804504a60a443d282e9110e4cdc8ff90bd06c2457a148c02900960edc0b286d50cde082c1ae83bd07c604741aa858f0f421e941748815110e29147fe8ac120bd094e0258161066201144a382bd04a64cdc110425382c2260402586d526220ef447089a483c3012c33786d500520b741db833104820b2c2c7804504720ba445793272251047603c8322808b219407c833102c200a404380450212078414882e90002482c7ee90c516761f3c09a818502390116198833300961b54014816105ba0edc07c8087089e094c12083b126620c9c1aa8045061d0cce02580f902c2021c36a93370dda47da198c80f00950b761a386f30665088616e8015044108e60b08029128e0de411c89a4864b00543ea429786960a5c75e40098012002c476425f804a097a18ac33d06290c8e1db835d11960ef40c0834708160da218ad0e321123c5c5ec917085bb0b74779430fa41a0c948fd42ef8b2e) (ReplayFast.packedGroup 6 0x5a4322885b00ea42e20b4c47f02a6069423f815304e205a411b8179242644bc317921c82f311fc320815282d311fc0a985d502af19047b04153808a02ec0d980c2827701d48f440ff808a462403191e081f3007485640f781961882069cc8923a902de1bd88328153497c0aa40a78d963cba044c01d0ad901ce32091be803f03fc00f80730b360e6c053407580ea2244069808900ea175402285730c8202a407c82370276054c05b869b01ee417a0a9c8e90ef63dc209dc0f9046e02a43208063006604ec05b86450136050418c853b0bfe049c86692190b2a053209dc033008a15cc322809b02820c642ff81270ef63f9207cc0450ae602a407c88e90ef63b9207cc641008a15cc03180330c8a026c0a083190bfe03e4093c47f0c8a33541348445094219e4241813681f310dc7b040a98c8201142b980f9046e158c054819904a21b4445240a98c92190405487b91ee503e6324856311d21ee477340d380ea0224069889100e9034e2ea80d301f209c417c8063024e08dc0f78f571ea23b8c1f98f54824f09c419d936281f300cc320827101f208cc11b81ef1cb63d4493781410d7a2074254836a81f300cc03180f9016e0af41388fe3028225fc25488371fc103e613882f91fba482c07bc6d103320942069c8910c9204f42b1864904e21904069823701ee1a6c3dc905881ef192413887b91fbd034e32482710f723d4a049c0c304e2158c8ce408980ea024c04480450186034c0138157015a0366093824d11f5034e02280c300d2091c21b9337017701141404093808a01d4138806b011301d40228563018501d60228093018601d4003810d011203e407d80450276030a044c007008a030c04487cd096620544118a15143207b451740898212043400380450186018c04480bb003a3fec80185511fdd02ee00387a10f32208c3b992870176054c81287c9202d02ee82e824b166d02260868045018625ac04488f31ff61f247f74089808a030c4b58799250e04340038063011222bc0a99068811341747b78373166d01d604980890176011406180d301b2009c02280c301ee42ec4be84a51cae23ec2268ef3210a08dc03a83f924721b4413f88470dee1d5a07bc0450186007447440d984ca23a2069d04d01a63db40138ff9008a030c031905501b2086477040d39ff20114061806320aa007410c80f68177011406180bb0dae13444be87a0817702ec7b6840520a20114067c641018502ee02280c300c641547fc86d706e602b432084191dc2268c11b80b7209d022604980bb008a030c04480cf008a030c0319003003a1dec32090631cb2419a044c04501860224067c97d11d1022606780890da2009c02280c30c8241641909064811302247fd89a308e102260678027008a030c00e80d30f4a02220a9c9f109fd034e04080450186097410583ed1cae268c2398ee320ae0bb4179833b046e05f425882fb177e197c61940cf808a030c4b58641019e1b44832814920b1033e02280c3019e3fec7b28595050e268c1cf8ffc819f0114061896b019e16544d384ff0dda1e943cc81cb0bd612ac28d851f0a3a21c43de894d0932113401180d3050e3ad4248935904a20ae415a8395046e08d4695884a81a7268c7b840cf808a030c7b7829d1346415c05b87a9046e126427a8ee28177033c05d86d70b3a21641f684b30c6502ee20286d7008a030c32080bb134600743bd905e819f033c02280c30c824cf4069853f106641847fe8ee5183a4042072c49d0ce5034e02280c31ee60aec24840bb819e3ffa049c0d30126039405d80f901f6001c09dc8fb021f018c00e83fd0432430a07dc109019103e60848063259242ec8ae91fd003a07443d287a10f323f4c43888230ee6092a05dc0bb00c603e400388fb00c6001c365825a81f3042400380f9003a159c45790e681f304240038c090aa241aa05dc10900c6002c0068045017602b407c87a50f421e643bd887110461dcc862911f241e271c07d824b1fc103e64b781ab003a03e486240bb800e043c05d87a1142a208c25484a5134102ee3498641031600740f980bb2191043e349810900c6002c006896f0c82062c0bc86d101f60b2a069c09301ca01140848007015a034c8c988fb0d96107a069c045019a203c00680070212034c0848045015a001c47d86cb0319034e02280ad019a203c93a82f723420e6c15480ff014f029c0c1815908ca1fc413f886d01a503564d387a50f4212a4438882302f62682064c045015902ee2a98b8f02d21cec409847309522582049c0e501aa032405d8e6d004e0204031810f07fa024c11b813b02a6430c1da907282a718bc06c911c8277482406c90c08127024c7a685af1e9d043e0138063021e08dc09d819f0a92054c1e990770cda07d41664153971e4a9416a413b802e009c0318321004e03642b39130821f018c3cf8f0b02723d8a05dce6d0276043c77a90c920ea08dc05d8168827706ac8fd8f47106a4452087c10f046e04ec4bf88ff102904ee11b86410276054c0c5c18b0da2448209dc2cb0da24842087c1ab1eaa3c1c2a980bb10b9032608780c904b2011451340f38d964232064c10f008a15cc06480f301ee3e02079c0450ae603cc07bc0630ef6124432082b301ee1b448ff840d240d03de1288237088503ce7ec8ecf17b23e52064c0450ae6043c03180f70276))) (q (ReplayFast.packedGroup 6 0x4732149cfc10026034c8e682932612471a149c0d52306474c13ac029115d05d606991cd0c9204f479a80d5230605847e080131202034c8e68271238e1924100827481ab034c8e6933d01a6473432191c702ea3cd400b8117236a20b406a82758daa47520bac0d3034a4732069c0d32306440c13a83ed1cae11fc79a91bf002e05d213ad10305263f0406991830036474c3ca9235170209d2149cfc101a6460c8ea801b22060a4c8e38789023646fa149c0d32306006c13891bf02eb12c443991d2823f0b040ba40d381a6047c13ad337237d04ae0958046823f047c137c8651e69047e01490a909620fea069d1d501a6011c08f91c704e246fc01484b104de3cd41fd90a884df045c8da8271237e0d648a589550736166c43687f1215249f400f8fc0823f474c8ea80d3008e22b41ff91be81a7034c8e38271237e12dc01490a9053a2852069c8651e6a034c00a90a8822f045c8a586c123aa047c8df8271238e065c02b9183027a080400b8f34823f045c8a586dd238e440c08b914b0d8247541dc854b1aaa34d48e6887f0c1248d4023851323a5045e08b811f237d045e02b9183022e3cd400b8275238e1c948e9411f80ae460c08b8f35002e09d48e3811f1f82009c3c8849916a1045e13a91c7023e3f040138057230642a400e826f237e1204295862d022d09d608f8fc100ee015c8c18271021a24748df91d504ea3cd473680470966326400e90a884eb047c7e08077123a475413891bf0dae015c8c180170e0e0a4a08fd0a904ea09c48df86d700ae460c00d836f0f4a1f4442c811f0a76488c149c7810c86473213ad1c70b2e015c8c1801b23a63fc4881426f80460a5c02382b70f92440a02bc057044246fa02bc02921520a7c36b810d03c60e0c19c834b0a36015c7e080ef03fe452a077c02900fa0ee413782750525015e01481e30696043436b8077053210cc0778105030e015c2ee429fa152471c1018047052e0a7600c80151f82348c79a42978966324c22f914b0d824752140c5f323a509a63208124847b0a945fc875b093a222a0ead3670dd208f20bfc17f03aa05da128c4c9237908ae25984b5237906ce02c917c831b108445c4149808a09cc79840cf8fc60d9c1888114814b030401480c1014a063402e40a5824603040d9814901a205840529057201e021c48b905a814b05240528a13019d06ce36c8149075606ca0efc29b0ce2321a0d9c2511dc23fe4518812320aa11e48264149818209140d981490182077c1e592c51a8a162410e8351022906ce0a4864b05ca1f5c11541498cda06cc06040cf818205847ba802904a23ba418b9014814b03040b08f710052094477283172021011e12980cf207202948208c130cde011c81f85f10a3640dc9698a20814b02947fa82691dbe00540679039206e052481f40a5814a094a139c02112c909a62ea827304d2304c129c25300b909ce82080cf043240e2134d037019e40e481f903b14b213d428d849910c64bec63f40a59fea4cdc82080a50186007432280cf040240e2129c2691dbe19041294269a07e033c81c8ff52012093600a85211969071e08a922103f5048e12681c7019e0114061864100ba048c134884d032e0bf2134c1c7019e0114061864100ba048c134865510b509a636b810d0a6648ac3e184870df207dc31541c78dae03043f181c704cb191c1228bcd025248b43c683670439096e52084f30e41071e060810d02461b145e341238246033c13880752086043436789a31066411a091c76f0181017602e8045207a171c7738123002a3ffa091c05d008a40f43f0803520a2002c01490130f2a159c91a90590d064194146847319ce1b5c1c5405d8246416402e905101863ffc00e81c714b21234011852d147a223c82f41c78246416406180c1207a3ffc00e805d20a21e94438806320ce3b9c25682b3038e198482f82bb12aa4124811867103e5071e99e82f28247030481e80c300ba414403190670272404a02ec0c3018240f47ff801d00c6419c138864504024162016c7e3048600b40e3805c819f048c81e80cf02c23fd413890371ed2402436b903f003221cc4d192d282471b3c091901b021609c481b87c32456163c29d9243134640ea091c25b1fea04340a58271206e093406b82ff05fa10143f3847302463da212dc24d2082166c138903d0c82030c4328161267a3b7c7b492d30ec5094e43280c284a3171c060424d82d608d4126903d182640ec13880b7206d093611a903f04e240dc3698c4f1fea4b4c32080c302c23da400c8873201108d60228063018507f63f1823503fa0e9a123c20704120aac11f423583fa08d430c8d3b05ad03fe07f91ae846b0b6c30c420d84f609f414f82d083eb3f6c1388fe283e7042403e80610772077468889bd052a103a02dc07b04c209f402d833483df18243218e48825b013409680c083db3bbc7988f2f1e6a3b2c5038f3683a301a48c041c7925a13dc2aa87b283672f3412286cd079635141d940a38da6028c28a41a594b2123411e8585111d04b6086812c81c701e4071419f805206365d9803c83170914939933b01160f2c6a286eb0b1105f6026917a82f720b48f141799afe34d20b4c68b0bb60fda0a9c1690baa19140bc815310b601d48fa417990b601d47a2415388fe054c0b481790c8a01d411b827110b647a4317911282f3) (q (ReplayFast.packedGroup 6 0x614074812b003e3e42095c08f02720282074c0a101d603a2073c0a1011e03ac07380e982a2441a073c39b01ce0562070c10d02120b0c07580a10332023c83781ed215a152c196839b0abe3282050c199011e03ac85180a10286470a050c0eb0332428c87e81e1011e042408680070daa203c8de81d51f76059c2cb812b030a02840708255041204240868007032a16b2070c007021a171440780eb0332428c87e808f0016003430e81c50bfa17dc07480e1061a06341758145081206da0e2c207054a1d040e28209816a2cca103c0d30a72148459440a18b8a12a463782890bf20d8c05041e18332023c07581e12146050c33791c2828707547dd860b06e61dcc3f8814322f9078631e81e103db03ac837808f0a96150c4d190a683c3023c075815103c23e4400f866f220d007e0f68d23003e43ac00e82b1201107b600382671e0507860a880eb0c7a18e4988866d220e44044aa8d5b0c150546494808e81cf1dcc3f8888110da0b9a047c17b01d604340f688f50212023c09280e703920e4c1cd91cb0c82259c06940e782f6043407581ed011e039c79890a5024a00741f684a50b6e11cc8dd80b510b9039e08690a5024a23d487f80e7003a1e944388ad70fe2295441184dd07da129428d824b1242472c04e80d281cf04940e4864107260e6c069823d2395023e08688f5214a43fc003808f1e62054400a8209040e039c3ca827f04663ef43db81e1113e0152047c10d011e348c7de408f821a472447a90a521fe001c0478499252a48d404b91bb15ca0a320bdc10d02f507e6153804c83db043407591b102f72ecc02640eb821a002c003804500ea03ac03181ed16ee47a4399817b23c61c1c0c891d882f7043403a81ed01d61a4c321864123ca1b440bd41a78c86069c3dc91e483db011408480ad03da07de00388fa83db03ac0318075003a42e410c81d881d701d40228109021a002c00680c321da462c89a8819231d02be3ed810a8157009405580af01d6060c027884f111105a614d86710d8e1a2c0b481df08520f7c002820c83ab05848be83ed094a075404e810a83ab470c0f681d502c245f400b91bb09ba07d628d84fe83db05840e1917c83ab395c79741c3810a042a0c7c10b22f905be06981a1018f19048be40b9824a09c48be40a380620302041c03304e2020c1c840918952024413180eb01720acc07180468127024c8c9407f80fe246204ec66f16921944142404b809608ea024ca310212012406383b702c2118a024c8cb06ba0dfc33783bd0daa4c44407831b0eb61d840b7875f0d820d4c01481610146059408e849d0d0e0f8c1768637013a08140e1858b0c8a011c01481610456219432c824f048207b46c3840b016a0d6c4c58049197105be02283528147083c22685cd161102863a080d280db42ac13890a30dae0d1c837806d134605848538919122d00de042825301a61b4c1388c4f006e429c32080cd005221940b08eef1efa41bc0b780a0806f1b4c627808504a6034c1388037000e190416f80cd0f4a21940b0807f802a006476540378da6313c337808504a6034c1388641019a00a443281610b8a00dc051800f0a7628a424c819d0c6201fa050c271010a094c11582f30da6063c8d990a71f7e028433b80192292178c92c890f030a059c557418f831e127c00c81d5002a3b2a0eac08504a6027c27a806909320074054418f84e20214129822b21423df4050908103620c0c777809f215615b4439416f896228920b1c0310fc10396138829081af1c1c89440858a6649a4086840501ca0d34709858f0aee021439180d70d9e058c0b7857d0afe111437c84990e960bf415683570726125443688a10e5d05be29992690aee17dc138856081cb14cc93485770d9e1bfc37e81f701ca05ba0b1c10d073214cc9348577010a1c8c17f8271018204cc0b185b0810b1b3c2998271010a04343e185150bee15842be831c816f09c4861911d06ee3d3a042c0850b9209c48e186cf016e268c8e84135803a005c777408584e20114042806326120332042c04504161b3c299827109f60214861919b00ea03fc08682c524d210147a7858f03ea08dc0c783550269063e274826d07264ac40564135808a466c00e8098810b14cc0868577080a14ec09a885908b211cc2228499021a101409a88710a6602149344135858a1b3c03a818f026a3d149b380b71eb9063e03a8045017606a48c8413580ea4a944058045045a1b3c11b821104260acc1aa85df067207e413f8135134602dc8f7413581ae4d32047d0a5030a00640ea8f31139604d43cc81e10672146c3de827f011e03b4023818f116a04920c7c27f06720cfc14380d32362063c3388e0b0e3a09820eac5d5214a0a04092801923761e640f09287050e46c42468a590a36069c63f80d303aa4712140c6e304fe078209ac1351ce62b5a0a8c339214a0d1428d888913963ef485280150f2a1edc3ce87d10f324a1c39f88d704fe0a6424c91b1092a0544632426f84fe19c40ee41c9809a04949ac8fbc82eb19040d940db89f6036c0be801b214219142ea8f2d236e43ec56b854d18da080493b889906aa4c0206dc64509f6036c01481b917f246e204ec1950139042e32080d281ab042c2d281c90515034e06a918304de05d48df80d5230605847e080130526475406991c70b2a0a02069c0d3267a) (ReplayFast.packedGroup 6 0x4260038382820b001c96640fb800e493a05ec0071cd9029e0038c5c8143001c15b400f800e003a033c007066d00de01b844f016a011c0b0807f1bf9015e01d808501a6029c432910700763ce48568015014100ee01d9187005202f403391c28077472c02b80fb0076011a07dc033028212f425f8127021503e611592d2801b01ec00640f780ee224a078c23502a503ae33a827881d30ff420f40e7804e109a070c0cb1775035e0038e78819702cc06140c5802a0dda05dc0c10ac900ee05980bb0076470a046c08501a500ee01d910701f209c48e580c50a361e94443929b23ad00ee0238011000a000c013802300523f1479c9187215a001c000926301da00ec0a091b909520a1c9ac8303011a0e4c0d78183030a05dc8a7405780ae470a05dc0bb017b472c02bc057220d02ee04280d3215a12cc05d8fc5003219048c38029142902ee259802701762852050c271238602848eb40bb82c203e48c340a18aa621cc25484b123a21e8442e88c1120d015e02b87a31f89015e02b80bb230d015e05080568177028479c854b00362a3c52c40a18a96004c0df85070072020427d80d724d5019e4a5800704e2472c139803d1e72034c88390ad049a475a01ec007007900ee00380cb23a203848e18067017649ac8e5914f01423ce40738027065e011c88389131a4212d40d8803b0179039e79c8fc513361d8c48984a9119e011a065c0e1238602ec8e580a11e72019c8a789890196000c4cd88fa81c302ec8e58067229e028479c91d70cfe1c948e8899b0197009c14189bb11f502ee05080bb133609c48e187a510e202140698641230e0fac0b4849918fe474205dc085038102860038023056e011c2ea91c309ea12640588871215a1e9400c801d1f8a348c8c34067800e01f405d91cb0196470c8eb80a1133213d4023849900cd028605d91cb23ae028406591c3133609d48c3864101a6037633887da81af266c8eb85490ace1ffc3c48dfd000612a48e883cf008d032e33880ca810712a404140cb800e0284322807d1a220ee403081dd19aa1424452868516a2000c0c081f301ba050205dc08501a6188c053c641230d028672b80f6811f01348be405790ca3ce202ac0851e81013e0b0807e80872194787401fa32601148dd400d8196224a005c04d21d5001e00f80550332013c006800b000e25d200fc01f00ae0154021800d001641ec00e80d680af015402780070a921c0c43f923517ea11cc224876b078d007e00f8055009e010c00680630016001c11c912a80ab00340f4896c809f0034086800b20ea00740218b3b000e066451e911480870034005810d00ae1b444c180570da2003400588e5001a007402b86d10016001c320912d115e066488c401f801a002c0bd810d18ce43fc837801d0332007c4079107016a386a00fc00b02f6066487e810d21fe0384633400d8176002c00f80690186039c879400b803e0a8c005817b021a0034092804300ae1b444e6404382f60034005810d238a06640bd800d0016043409290a5003a46ec258887323910036005810d001a01ac0cc80630086002c086808f03561e94438804f241e3d445da8499218a08dc0038ae500a9013e027800b021a023c0d5806300861c1c053404f8016043404781ab0f2a1edc3d0881500c6042485d91f725923d1c7438987046e013c82684a903d60842047c043021a002c03180a12176023c8fe40a1821a002c03180430142029c3838e5712dd029e005810d02610286021806300160434862920f011f00742da86a6801b002c00f810d001a190c33a805703de1b4419680c304fa0acc04780a10f42205452889428143043409e81aa811f003400f867500ae0cb413e82b303de030c368880f0086002c086808f014225ba047c7a10f3220549438a5123f64854228905a8087002c0bd8109021a03248a3400b8016010c00f810d039d002e005817b0176007c084800d12da029c04787c901d2470a053c04300161b4402b817b01760744074813901e2029a074c043003e0366338858081770a8c00f400b80861b4402b801f008a002c06c80cd130a02ea06cc063001603ec022801f0212001c00688fb011f224c116400b81f6011402186d100ae002c066800701b1002e00580070322023c09c810e811f07dc07d4057a6ce007a021c04300ae05ec00f8117011e002c00381910c82344c0bd8d37003d023e047817b00ae03a400f81170c824242074c05702f6007c00e808f03a2030c073c67503dd023e02b817b003e2194082807e80af011404780e701d2007402b40e983ee010a073c08f008a010c00f80070cea07bc1c680c2811f010c00f808f01431fe40e0408f808a007c338808f074207bc061408f800e19041958f8680af06640664043811e015c084800b000e06446288d7914ba010c78d88650ab1023e02b810922e9015e084808f015a007c0228bb300ad023e047810910ca02b2047c08f003e0424003800d049a19043988f0c811f007c3208830803f0434005800703f2007a02acd9700a9007e04780eb0212001c0cc801f21f6450c8d7854b0a8646cc40785512371007e084819901d6007c8a2808f21b6001c0508551229d0286084819901d6007c8a290db011e203c3c49148803f023c07580a1003e203c0a880e1a20219fc882401f81d60424086926b01ce028404780eb01c2)))) (q (q (ReplayFast.packedGroup 6 0x66c89791270e0e020e46480ac806f066c01b407f8c8201da039d33d010a01fc00380450dae01dc338860d015a166c320806304e248148ff81c10e9e00dc7eb8123023201cc200407f80ee1904003806304e20214903407d8dae066c041807d00ee09c4320808500fe485c1b6920480ff001c01e808500ee01f4320827106be031404491ff1e96256403f4089810a01dc03e86410dae0db40c3807f1eb1020e19c807d000e01dc0f8809906aa177a03fc02f024501f603b801d0036001c03180850c8207047c34077800e01140da40738726035a021c64100b900f601b8007008a0e8401e90c50086001c8648063219642ec258885120e9010e322864110b6431a01ec007008a0e84320803d008601cc4568ce120e6036483c4073800e00f402283a1008619042ca90d30da219c4464849b01ee03cc8608f8908d23bea021c00700c6011486b8153218612c446a80ad0c82037486a403d800e01141d08043217a433c03190d10baa00f2021d0cf000e01141d0806321a210447fe807b025600f677b8237076a41da01bc007008a0e84042898f0dae02141388037002200f41b690be807b001c0228641074100de042800704e201141d08037014213d424c80630c82435485f805d21a602c43d58750806f02141388007008a0e843208ef9217e08dc25890d30e7641e2017c07b025500261b38066800f001c0fe812d000f00bc01b80570b2a001c02d8008800f011c017803700ae06f40034037801200bc003844f1826050c0d587f90d82011c1a780ad056202240d9402f801202340e7808d005e049400490a5003a1b440039367119247149358734805f0024007c029007900260698009011a09a40078865005d003e004808d001e188c8a3400f829602340048007238a06847de80290962113c33887310b8a219403d84391e62011c179803701da49ac161898c8013003c003844f021606cc101800f000e113c07c80470012343c4369277086a146c0e682b08013001c004800f089e042c0d9804300ee4202007c0090216003c06191330c1220341c9859705423eac9589090801f003c01c802f800e0a6c097880d006d003e0148009001e23ec021400f90ca0a0c03f40098012042c3118007089e06cc06181670dbe3c7c02b80130b2a4c9c87540098216188c02481c11f55001e039800f006600bc00380e10c4201f4039800f000e03840858671001e000c00480070fb60df203ec01700363b2a007c009000e003c056898900e5016e33886d100b61084218842901ae0d240bd81af07260e143a586fd0a363992012c04900ad003e039807d001e002436080570b2a065c2c14009800e01cc0468125001212640128671010602bc8a34083811a19c48e481831f7a052c041804700f613040a191c500ae49ac16190a507ce1da408c8185167a0e4c0b987788107052c04685b71e6219c40c18fbd003602cc0768191000a049c85283e724d60b0c0c28e87124e471425d8100804b002424c807300062d42004c00700e602340928025005e00cc0a780091e62015c00b86a7228e020c2498155092a12a48e2858f0cea111c03085ed0221020e00b925e804b01cc4c28007011a04940c18fbd00e6009402380830baa3cc2041c01b011a27a43cc826f250e49ac24a402580ae001c046812503063ef400d807300f604ac04687990d4e4a1c8a38493032e020a003c0730baa01cc014818d008e001c04681a1004a429403f89132102011c25a8693134e025c743402580e6001c04690a500e606840148007214e01fc06388fb2101001e0038029004a074c0dc8056804b001c014818d008e03ac012862300ed025e2c7813100ad0096014818d0baa011c0758025012e00640548f32812f025c7654077802a1e94438802502aa1e448a44007811a001c7de801901d64714014818d008e1e944388155004b12640ce400781d602348e28077053200940038145002a011c00090ff02e202a424c80aa81d703bc260808d0c8600a4141813d1e62021c075805703b6011c04682831f7a1a9c4f4914704fe01f417a872c81df0a0c321813d00fe080402b80eb98260882063c2830c8604f403f8029098201f417a80eb02ca1084100817f077e015a039c08d2376031c8a28597214607547dd80190ce201cc958839311f60014368810d04f609f403380d7087d031e33887db00e7034c063808d2376034c0b78fbb228a165c85180730fa612148be40c78c46031a046c271011a0214077816f1f7503be040808d04e21b5c0a4802903c6042485183390696146c07781ff2289052604280d3011a13ec32080b8811b05d401c808d0cea06a40a4863b02d2203417081b1054213c41e686ba836306a4046860905c2130c6c781ba83534c240464175811a05a40d4880d01a6190414d81a51e3d05a604681490da61b3c069864102d2030a0a4d367011b023413881750406367c0a484db008e00a416f807f0f49052636c802906021e046cc865303bd001e003814882ff001c0bf41af800e071a02dc00700b506ae00389628333001c4dc4195800e0b720c0c00703010636003832e830f001c2304183800e061a0bdc00703f505de00382be82cf001c12c4159800e27020a8c00703c9051600392448287001c4b84131800e0c22095c0071331049e00388ec822f001c118410f800e0f62086c0072509) (q (ReplayFast.packedGroup 6 0x1b402080c3019638dc71d919b019a01a484a807b0c12165409583b901d202b43c8897b0396324c2e084d30a3a17ac43d4041808200f433a864319aa1152020c0070c82007400f806d0082190c4d187b9027e481c74a8e91034a3f5c02d85951e96017411b84eb0ec60a3c3be81cb10e217ac0b684948083001c320801f00da010490391ff240a338488c40418012001c338801d003e01b442d87db259201041a4871d26ca0c7a020c0070ce21f6c02280ad003a007c42d8671000e011447d879112f6001424c851b088a194432a868d063e1c0414a8115075a041413e401f8012001c105801f008208dc7a384f50932018c8fe90bb003a19048fc86710fb61a9c8ae4041801247ec003820b003e42ec00e86bf222900be0178865005e01040b38a26805f0024020802f00ca013479b8f2f0012013478f864101a61b444d18f33115a19fc01d8049015901960048041005e058c7978f030f1204e402f8f328083002401780411eaa3cc47a3804d0062091415389ef00223d4448b8f0680570024026802100550106432800900821b5405e8007009a04948d891bb1f7a268c8e284f5096212646ed83930c8208f4069404182ce02f443280408057019401582431a9a24b403b80cf045101060048007009a049405691b11f7a015c1b990a4805f0024022807500aa00bc8ec8f3d231602f4031803702763f240b38023008202b435387070932478c226851b034d00be02a800900da01140178f2501423d4432186750c8233547a940a180123d5c7a38f5509622144783405b8c120b8433081bb098648f202ac0a100aa016c036807b008a19c405180a701920ee43ed860900b204ac0ab40a78a92165c392850713e6004443f8499246a2b945fa40a38ce215242ca88ad02f2141c239887f244a028c0648725045e27ca051c07b0772018430482b314a204ac784405b8142015403d812b0142015403d8127008a3c8c7a785950c82016c7a5405580ea015405e879f1e75015603a8045041600dc02a872300c603fc79081670e4a032202ac075008a015479d8f211e8a15242ca814d1de1015603a80370416015410c80fe80ab01d4105872502ce0152050c075008a028405e812b000a01ec03c80ad006e23ea050c075008a3d0c0368f630b2a3ca4320805b1ebd02361c98339014d02260ae821f129902160a0909b14ad01fe00880fb0ae501ce1058007201501be1aa807c80db050c11a405f901e00ea020c05f00aa010401f90a12166011484980632172086477881d9111a167c7fb8437215d017e0048041009a00a401f9083216609141a08239215d010600480410316013202ac0c9228501068508643008a424c32087b9216900fe00490b0806f01141244019817e011a004c0850dae006499d808d011200dc13880d10c8e017c06080a30266045c1b2825b0012146c2bb926900fe16c42d0862b0bee041c33484c511362f72004c0190dae017c04680d10ae64cec0048037007e19040379127219a3d64491921680331b5c046804100ea0024044805700e600a40f18109067201b428d933d0142015400c83d522924534258886a8143023436b80730052078c0849297032a1b5c01481090a6214b40f1834b0b8a090409b8617075e4bd42d28158811b05840468073808201d406986d70c82039202acfbf1f860abc7d040418dae02140208055001200dc99d803f00bf1f8c132404180aa1b5c0208037214245ec01481e302120ce428d805f1e5a0d1487d405f806e010402a886522f5015636b8085001200dc02a81d900be4cec320836d23d5017e02081c280ab010406881c2808301041aa8045001200dc99e803f011219040398055010a47cc8f5805f1cae2054124926d0e0e048c0b3915680e701140048037267a4d1401f405fa48e4adc0228009006e00fc320815b23d501060228009011200dc02f8085267a395c01f864100e647cc8f891eb216a01047a0405f808a1b5c044803700be02140cc405f80be4cf402280370492002401b842300df1104004405f810a13a41d786d7021e095c02285df06a610c41c4816700be040c246806e80130214004804504e200dc03a8112811b05dc0604009811a0024712808d018205dc004c08d0012028405480ad001202a426f8089072609c436b80852676033405588cd11c6208432088a123fe481c2179204815700dc13891e11f8e477c857811923b502a626f8089006e177c1b383c107b622d2050c08d0dae191c31f80a10fc6067c12281290cf61e32050d33d011a191c19c800904e2022405180ad0c220d5411280cd01a202dc05083711f023b3c0628f94814300dc1388fc7221242bc4e58f3a80130284051800906ca0c12004c6d701420304051800908563afc1a6810f028e0e8c1f083e504b6035405480ab0446085c33481290afa03f2055c0e309f206b408340a984e24cf426286c90151002636b8009022a028409980c081530224138807f09ce15dc6e2869081431b5c0508009875e0022050c6d7083a1f8c10e823f0f19025e10e823f04090236138808d21461b5c014886503c6042479783390a360d1487e408d89f6070c05c408984e2064c98480cd02d6018c0e1407f8c3e22f203ed30b13da352203bc2d305c60452039c037010a1c2a021c043018500de04286d700fe001c039807d00ee018c0228037003a) (ReplayFast.packedGroup 6 0x14009802f003219c40038045001a0ee40308609056612b402c400d800e006c022801f004202b4003801700f6166c38384ad056609f43208393002a4ac40068fe48043016c01e401f800e011402d8058802b190c00a8a0f130e237c25489fa80370024003806d008a02b400d91ab213e49d410d91a08037002400b800700da190490987252439006636893670ce200640028007008a016411b801700f6006c167878e80374dbc0bd401980f60eb40b940138012006c00f8f3d0032462c02291b100520a9c01a803102c200148228fc900260fba00fc009003600648c580450b8e46c200dc01b0032007c05980cb013e01140148f2d02c23ee4015801307de001200fc01f00420114014800f008e034c43288ef1e5a00148508a4721f5008600c8068803f002400c801f02fa030c8c685630c862ee484980052322463c02a85491a6a21fc99f875321d9007e0048045008e46cc2b1880f000a00ec022813921f5006e004804d00361f8401880a5001201341228341000a022c23992890966214c94384970b2a00240268a31031647ba00dc01b001201341228341000a1f84018801f00e624c4007885524ee008200fc009009a09141a080050fc200c43c686470fc6029400787bf0252146c34288d680374444004804d048a0d0400280d1001e42dc7a18a4723e1006600481e9009a000400d8037003e006403180238236054a00cc00903d201340008005003e006c01b8063004642e48fa854914e610f400c91f2804700240f4804d0002001400f801b006e16543be81cb0c8200640eb4021a222443c7bc9070803f00240f4804d0002007c8f3835f003600dc3d28795013208dc46192251e7a0854389864f00721754017401f8012442a00dc3ed0046002400d83ed08e602040f4804d0002007c0a8803f2216479c11b85530345007e1f6847309ba146c52f879f2221006e00484dd0a360fb42398021003e123400d83f8804312340ec401f83d202b44bd800900e2411200dc009004e07a40268001003641142528e5716a23cf402582df046e4a943d78e5923c5006e00d88910009006e00481e9009a0004031879f23ea06f482540198a36001436884dd1346006427e85491f9e0ca48f640198012146c002801903d201340008a5903b2018c42e8473088a444c24c80f48033296409c800903d201340008063217247d44978f44800300640028021004a007432080d30da207a44d180010b3e117400f4001800e006c012801d00420064002800124c61e8441187a5110e21640f491cf1f7e46cc2a48725123e0a1c42f81cb015a000c2478090804b190406986d10032001401081e91346429c2588025009202b446a90aa804b429c00c8005004212c402b84cf2155006e010864101a61b4400c8005094a268c1f684dd08e6027428d8a5f00ae057443f9101246a23e200cc10b0042009436889a30036008401680170f3a261c93b80191796137200cc4a91f7e12d44678018805b006c01685d51d9500b601083ed094a1374240809d0a3604d427f80568037008400d93370236015a015c00701b500960f485970b2a007a010c0092392002487f802107da190406986d1134642948e2801d0f4a21645c0802388fe0012010c0091f7a00940028023238a43fc00391b103d247240158021214a451c02481c90922015c1c985a30baa026c0338f310a76181a015c6d1021500960858009089e006c36889a3238a12c405a885e8047190c3dc810a80430024852800723620dcc99b8056803f0094056400580120084026801f000a46bc020802d0056008c9ad805c804700240028021009a014c00f91af008246ec0118057005a00ac36889a30b2a0a1c00c80f904a209aa02ec00900a60084026801f000a46bc02090a30046015c016802b06e602b4368806706aa04341a6807902ce0604797839d21f9014e0048021009a00140c74023801200840028041009a042c0048021009a0014016802b003e46bc0209359072608f2002c0050042007c03a9188800b01d40048021009a00b4015801b003e476404a80ff1cd61654857804b000a000c0118f3b029a15c43d287a100021df411b85eb095221c440a817104222534159816d00a64dcc679904280970024010804d003e03fc8ec8595005a00ac00d8414805b002400f802d23b2008402680ff0b2a012c857801d26ca1372016c0750059012e004802d0042030c8c99095017a3c8c8778bd9233100b60048021009a0752015c009003e3f1c010804d00ea3eea010c00900de01140158fbb1fa60084767800f14623f5c7ed84791f0100ae022802d21460024022802d10ca3cbc02e800f01a646ec037802b009645142cb815f0c160bbc93e808d00ad012e0048045023a11e401d402b8012011401688651e5e004c02e91bb008e047c03b91bd101e015a010c021005500b63f1806f00ba007c014800f0056191c1228cad025249cc189804b03120d9c032402b805600b203bc7a5110e21c4044406f808a38940ea405d803e42bc004801f23b2003c8ee8521008a46bc8ef80d100ba4422032d2a900f90176122801f0a9a4a6c43f888110fa221c99f92330f9e01dc032805d196601bc8ee4065848a1f8c00f8065215d01de12287e3003e3cec032c07d06ce097c02587a480bb089c09083550672142a020c009011d007e00f8007008a))) (q (ReplayFast.packedGroup 4 0x194026400d8012013401483670fc6091c1a58096800f0974001c00d0026005400b80090c5a187c00380030792157408840078c8a11ec28d85d5000e0114073857319563a7200bc013001a005400b80190baa001c022807f00da008a00cc0190006021200cc47f000e03c401e8045018600740fa844a802f004c00c800c802b004c0068007008a00540568017003309dc452401791920024003804500d6065c09e806d0c7a1b4403082b30c82484c7a9920b24224d1c3b488110a12210c4e440158026003400a82770026003445280158012001c0368045007a01ac00e87390c761b4409e8015031a009c004864124263d4c7ef88cf0b3612a43b140158012011403580f10c82010c653920a801b004c003806d008a001400680c3002a1b449b3803d003a005c06e80ad10ae21c445580190012415c383905c803300243d08815003212dc16389e324da256c351870922450066004845a802f001c02280c3002e00f400e80050032167c39290608033001c0228082802f001c01e801d000a01141588082802b0054009800d000a002400380450086030c320806d002e00741c38f531ebe10447b040178c8200f40d28ef8802b004c0068005000e0114061801700da19040218015015a02ec31e84cd00c1005600484b319262afc2cd9212801b) (q (ReplayFast.packedGroup 3 0x12a40f34007801e002c002802916a2002c0028013001201140068029028a12642848007266e00ea003c009000e01140068047005206e48e486c7238a168c25a80de8027002c4a580048017004c432800a8027113c061800b007200ba005c0030012003403a801500260164092800b0272017a009c00300ea004a00ac00300ea003400a8029002e006413a8567220900660048029001a28f48e240178c862ee400780290cda1b1c02887c705b2197200ac003001201d40068059024a46142a481cb0b2a017a009c04f001b002402685c7000600240268161001a00a46fc801300fa001404385251349004e0018009001a) (ReplayFast.packedGroup 1 0x403a80028003003400080090016001400380c3006601a40c8847f14ae233c04980110a76)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42408 : (runProg 6 (evenMask 217) (s42408,get4 s42408 0) p42408).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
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
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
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
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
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
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [63] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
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
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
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
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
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
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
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
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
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
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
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
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h37 h50 h74 h75 h89 h98 h116 h118 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u101 := (R u37 Z1871 37)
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
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s42408 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3460,(R (R Z7051 u74 74) u123 123),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R Z930 u81 81),Z4948,(R Z7792 u123 123),(R Z930 u81 81)⟩,⟨(R u96 Z1599 96),Z5483,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2433 112),(R Z6268 u75 75),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z247,Z3701,(R Z7189 u74 74),Z247⟩,⟨Z1096,Z5034,Z1096,Z1096⟩,⟨(R u98 Z1848 98),Z5693,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u118 Z2774 118),(R Z6486 u123 123),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z401,Z4738,(R Z7328 u75 75),Z401⟩,⟨(R u32 Z1216 32),Z5143,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5858,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z2998 u114 114),(R Z6765 u75 75),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z670,Z4866,Z7497,Z670⟩,⟨(R u96 Z1444 96),Z5257,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2275 112),Z6092,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3264,(R Z6908 u74 74),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3522,Z7078,(R u65 Z64 65)⟩,⟨Z979,Z4972,Z979,Z979⟩,⟨(R u96 Z1644 96),Z5537,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2475 112),Z6334,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z290,Z3820,(R Z7215 u74 74),Z290⟩,⟨(R u118 Z1131 118),Z5057,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u118 (R u98 Z1967 98) 118),Z5738,(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨(R (R Z2810 u51 51) u53 53),Z6641,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R Z483 u9 9),Z4760,(R Z7380 u75 75),(R Z483 u9 9)⟩,⟨(R u89 Z1286 89),Z5167,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨Z2146,Z5938,Z2146,Z2146⟩,⟨(R Z3101 u123 123),Z6794,(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨Z706,Z4896,Z7551,Z706⟩,⟨(R u89 Z1497 89),Z5290,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2328,Z6134,Z2328,Z2328⟩,⟨Z3325,Z6933,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z155,Z3614,Z7106,Z155⟩,⟨Z1017,Z4991,Z1017,Z1017⟩,⟨(R u98 Z1753 98),Z5573,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6387,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨(R Z325 u3 3),Z3856,(R (R Z7263 u74 74) u123 123),(R Z325 u3 3)⟩,⟨Z1164,Z5077,Z1164,Z1164⟩,⟨Z2022,Z5772,Z2022,Z2022⟩,⟨(R Z2864 u54 54),Z6713,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z4789,Z7410,(R (R Z612 u74 74) u75 75)⟩,⟨(R Z1328 u25 25),Z5189,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2197,Z5984,Z2197,Z2197⟩,⟨Z3152,Z6826,Z3152,Z3152⟩⟩,⟨⟨Z747,Z4915,(R Z7603 u123 123),Z747⟩,⟨Z1516,Z5333,Z1516,Z1516⟩,⟨(R u48 Z2359 48),(R Z6174 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3384,Z6968,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z180,Z3656,(R Z7168 u123 123),Z180⟩,⟨(R (R Z1063 u5 5) u17 17),Z5011,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1800,Z5646,Z1800,Z1800⟩,⟨(R u116 Z2674 116),(R Z6444 u123 123),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z348,Z3873,(R Z7300 u75 75),Z348⟩,⟨Z1190,Z5111,Z1190,Z1190⟩,⟨(R u48 Z2047 48),Z5826,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u50 Z2961 50),Z6739,(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨Z647,Z4822,Z7458,Z647⟩,⟨(R Z1381 u25 25),Z5214,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R (R Z2240 u75 75) u123 123),Z6042,(R (R Z2240 u75 75) u123 123),(R (R Z2240 u75 75) u123 123)⟩,⟨(R u118 Z3193 118),Z6882,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4932,Z7659,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1556 96),Z5395,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2401,(R Z6224 u74 74),Z2401,Z2401⟩,⟨Z3433,(R Z7020 u123 123),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3467,(R Z7055 u75 75),(R u65 Z24 65)⟩,⟨(R (R Z934 u81 81) u114 114),Z4952,(R Z7796 u123 123),(R (R Z934 u81 81) u114 114)⟩,⟨(R u96 Z1603 96),Z5499,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2437 112),(R (R Z6286 u75 75) u123 123),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z265,Z3708,(R Z7198 u74 74),Z265⟩,⟨Z1103,Z5040,Z1103,Z1103⟩,⟨(R u98 Z1857 98),Z5701,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u118 (R Z2781 u114 114) 118),Z6574,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z4744,(R Z7334 u75 75),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u96 Z1229 96),Z5147,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2110,Z5864,Z2110,Z2110⟩,⟨Z3018,(R Z6775 u75 75),Z3018,Z3018⟩⟩,⟨⟨Z678,Z4876,Z7503,Z678⟩,⟨(R u96 Z1451 96),Z5264,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2285 112),(R Z6102 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z6915 u74 74) u123 123),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3530,Z7083,(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z983 u81 81),Z4976,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u96 Z1648 96),Z5549,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2479 112),(R Z6342 u123 123),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z295,Z3824,(R Z7224 u74 74),Z295⟩,⟨Z1138,Z5061,Z1138,Z1138⟩,⟨Z1977,Z5744,Z1977,Z1977⟩,⟨Z2823,(R Z6648 u123 123),Z2823,Z2823⟩⟩,⟨⟨Z522,Z4764,(R (R Z7393 u75 75) u123 123),Z522⟩,⟨(R u89 Z1293 89),Z5173,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R Z2161 u34 34),Z5958,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z3115,(R Z6804 u123 123),Z3115,Z3115⟩⟩,⟨⟨(R Z720 u74 74),Z4902,(R Z7564 u123 123),(R Z720 u74 74)⟩,⟨Z1501,Z5297,Z1501,Z1501⟩,⟨Z2340,Z6143,Z2340,Z2340⟩,⟨Z3331,Z6945,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z159,Z3618,Z7115,Z159⟩,⟨(R u116 Z1022 116),Z4995,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u114 114),Z5580,(R (R u98 (R Z1761 u97 97) 98) u114 114),(R (R u98 (R Z1761 u97 97) 98) u114 114)⟩,⟨(R u113 Z2613 113),(R Z6396 u123 123),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z330,Z3860,(R (R Z7276 u74 74) u123 123),Z330⟩,⟨Z1172,Z5082,Z1172,Z1172⟩,⟨(R Z2026 u101 101),Z5791,(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨(R u118 (R u116 Z2878 116) 118),Z6717,(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩⟩,⟨⟨(R Z617 u74 74),Z4798,Z7419,(R Z617 u74 74)⟩,⟨(R u89 Z1337 89),Z5194,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2203,Z6004,Z2203,Z2203⟩,⟨Z3157,Z6852,Z3157,Z3157⟩⟩,⟨⟨Z765,Z4920,(R Z7616 u123 123),Z765⟩,⟨(R u32 Z1522 32),Z5357,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2363 48),(R Z6179 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3395,Z6975,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z189,Z3663,(R Z7172 u123 123),Z189⟩,⟨Z1070,Z5016,Z1070,Z1070⟩,⟨(R Z1812 u97 97),Z5670,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u116 (R Z2678 u114 114) 116),Z6458,(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩⟩,⟨⟨Z352,Z3877,(R Z7306 u75 75),Z352⟩,⟨Z1195,Z5120,Z1195,Z1195⟩,⟨(R u112 Z2061 112),Z5830,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2975,(R Z6746 u123 123),Z2975,Z2975⟩⟩,⟨⟨Z652,Z4837,Z7471,Z652⟩,⟨(R (R Z1411 u75 75) u123 123),Z5226,(R (R Z1411 u75 75) u123 123),(R (R Z1411 u75 75) u123 123)⟩,⟨(R u48 Z2247 48),Z6050,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3222,Z6888,Z3222,Z3222⟩⟩,⟨⟨Z883,Z4936,Z7672,Z883⟩,⟨(R u96 Z1560 96),Z5406,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2405 48),(R Z6232 u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3439,Z7033,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3501,(R Z7064 u75 75),Z35⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4959,(R Z7830 u123 123),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1607 96),Z5508,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2463 48),Z6298,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R Z270 u5 5),Z3756,(R Z7202 u74 74),(R Z270 u5 5)⟩,⟨Z1122,Z5045,Z1122,Z1122⟩,⟨(R (R u37 (R Z1892 u33 33) 37) u53 53),Z5712,(R (R u37 (R Z1892 u33 33) 37) u53 53),(R (R u37 (R Z1892 u33 33) 37) u53 53)⟩,⟨(R u118 (R Z2786 u114 114) 118),Z6589,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z471,Z4749,(R (R Z7341 u75 75) u123 123),Z471⟩,⟨(R u96 Z1241 96),Z5153,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2130 u97 97),Z5868,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6781,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z688,Z4882,Z7511,Z688⟩,⟨(R u96 Z1458 96),Z5268,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u37 Z2304 37),Z6110,(R u37 Z2304 37),(R u37 Z2304 37)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6919 u75 75),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3543,Z7092,(R u65 Z126 65)⟩,⟨(R Z988 u81 81),Z4981,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u96 Z1652 96),Z5561,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2483 112),Z6353,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z299,Z3828,(R Z7231 u74 74),Z299⟩,⟨Z1142,Z5066,Z1142,Z1142⟩,⟨(R u37 Z1989 37),Z5749,(R u37 Z1989 37),(R u37 Z1989 37)⟩,⟨Z2834,Z6692,Z2834,Z2834⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4773,(R (R Z7397 u75 75) u123 123),(R (R Z536 u3 3) u9 9)⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5177,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u98 Z2167 98),(R Z5964 u74 74),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R (R Z3131 u53 53) u57 57),Z6811,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z735,Z4906,Z7571,Z735⟩,⟨(R u89 Z1505 89),Z5304,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R Z2345 u101 101),Z6158,(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3339,Z6952,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3644,Z7142,(R Z163 u3 3)⟩,⟨Z1029,Z4999,Z1029,Z1029⟩,⟨Z1770,Z5586,Z1770,Z1770⟩,⟨(R u116 Z2660 116),Z6414,(R u116 Z2660 116),(R u116 Z2660 116)⟩⟩,⟨⟨Z335,Z3864,(R Z7289 u74 74),Z335⟩,⟨Z1178,Z5094,Z1178,Z1178⟩,⟨Z2030,Z5813,Z2030,Z2030⟩,⟨(R u113 (R u89 Z2928 89) 113),Z6724,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z628,Z4807,Z7425,Z628⟩,⟨Z1351,Z5198,Z1351,Z1351⟩,⟨Z2208,(R Z6022 u123 123),Z2208,Z2208⟩,⟨(R Z3179 u54 54),Z6865,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R Z773 u75 75),Z4924,Z7629,(R Z773 u75 75)⟩,⟨(R u32 Z1532 32),Z5374,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2377 112),(R Z6185 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3417,Z6981,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z193,Z3670,(R (R Z7176 u74 74) u75 75),Z193⟩,⟨Z1082,Z5020,Z1082,Z1082⟩,⟨(R Z1817 u97 97),Z5683,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6466,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z360,Z3881,(R Z7313 u75 75),Z360⟩,⟨Z1199,Z5130,Z1199,Z1199⟩,⟨(R u112 Z2070 112),Z5836,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2984,(R Z6752 u74 74),Z2984,Z2984⟩⟩,⟨⟨Z658,Z4847,(R Z7484 u123 123),Z658⟩,⟨(R u32 Z1419 32),Z5233,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2254 48),Z6056,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3235,Z6897,Z3235,Z3235⟩⟩,⟨⟨(R u50 Z898 50),Z4940,(R Z7685 u123 123),(R u50 Z898 50)⟩,⟨(R u32 Z1575 32),Z5417,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2409 48),(R Z6242 u75 75),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3446,(R Z7038 u74 74),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3510,Z7068,(R u1 Z40 1)⟩,⟨Z968,Z4967,Z7850,Z968⟩,⟨(R u32 Z1632 32),Z5528,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2471 48),Z6314,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z282,Z3761,(R Z7211 u74 74),Z282⟩,⟨Z1127,Z5052,Z1127,Z1127⟩,⟨Z1924,Z5727,Z1924,Z1924⟩,⟨Z2797,(R Z6594 u123 123),Z2797,Z2797⟩⟩,⟨⟨Z477,Z4754,(R Z7367 u75 75),Z477⟩,⟨(R u96 Z1247 96),Z5160,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2135 u97 97),Z5875,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R Z3078 u52 52),Z6790,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z694,Z4887,(R Z7537 u123 123),Z694⟩,⟨Z1481,Z5286,Z1481,Z1481⟩,⟨Z2314,Z6120,Z2314,Z2314⟩,⟨Z3321,(R Z6929 u75 75),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z141,Z3579,Z7100,Z141⟩,⟨Z995,Z4986,Z995,Z995⟩,⟨(R u96 Z1656 96),Z5565,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2511 113),Z6366,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z310,Z3832,(R Z7237 u74 74),Z310⟩,⟨Z1159,Z5070,Z1159,Z1159⟩,⟨Z2002,Z5762,Z2002,Z2002⟩,⟨Z2838,(R Z6704 u123 123),Z2838,Z2838⟩⟩,⟨⟨Z569,Z4778,Z7404,Z569⟩,⟨Z1307,Z5184,Z1307,Z1307⟩,⟨(R Z2185 u74 74),Z5978,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3144,Z6817,Z3144,Z3144⟩⟩,⟨⟨Z739,Z4911,Z7577,Z739⟩,⟨(R u89 Z1509 89),Z5309,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u48 Z2349 48),Z6166,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3357,Z6959,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z174,Z3651,Z7155,Z174⟩,⟨(R u116 Z1035 116),Z5004,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5624,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u116 Z2664 116),Z6434,(R u116 Z2664 116),(R u116 Z2664 116)⟩⟩,⟨⟨Z344,Z3869,(R Z7293 u75 75),Z344⟩,⟨Z1186,Z5101,Z1186,Z1186⟩,⟨(R u48 Z2039 48),Z5819,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2946,Z6730,Z2946,Z2946⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4818,(R Z7432 u123 123),(R (R Z643 u5 5) u9 9)⟩,⟨Z1370,Z5207,Z1370,Z1370⟩,⟨(R Z2236 u123 123),(R Z6034 u74 74),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R Z3184 u54 54),Z6878,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4928,Z7653,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1546 96),Z5379,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2387 112),(R Z6206 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3425,(R Z7007 u123 123),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3680,(R (R Z7185 u74 74) u75 75),(R u65 Z231 65)⟩,⟨(R Z1091 u81 81),Z5030,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R Z1844 u34 34) u52 52),Z5687,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u118 Z2763 118),Z6480,(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨Z377,Z4733,(R Z7319 u75 75),Z377⟩,⟨(R u32 Z1206 32),Z5136,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2076 112),Z5852,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2993 u114 114),(R Z6761 u74 74),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z666,Z4857,(R Z7488 u123 123),Z666⟩,⟨(R u32 Z1430 32),Z5246,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2261 48),Z6076,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3259 u123 123),(R Z6902 u74 74),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R Z904 u17 17),Z4944,Z7779,(R Z904 u17 17)⟩,⟨(R u32 Z1579 32),Z5430,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2429 112),(R Z6248 u75 75),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3452,(R Z7044 u74 74),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3462,(R Z7052 u74 74),(R u65 Z19 65)⟩,⟨(R (R Z931 u81 81) u114 114),Z4949,Z7793,(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1600 96),Z5484,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2434 112),(R Z6278 u75 75),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z261,Z3703,(R Z7190 u74 74),Z261⟩,⟨Z1098,Z5035,Z1098,Z1098⟩,⟨(R u116 Z1852 116),Z5694,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u118 Z2775 118),(R Z6488 u123 123),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z403,Z4741,(R Z7329 u75 75),Z403⟩,⟨(R u32 Z1218 32),Z5144,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5859,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3005,(R Z6766 u75 75),Z3005,Z3005⟩⟩,⟨⟨Z671,Z4868,Z7498,Z671⟩,⟨(R u96 Z1445 96),Z5259,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2279 112),(R Z6094 u123 123),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6910 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3524,Z7079,(R u98 (R u65 Z65 65) 98)⟩,⟨Z980,Z4973,Z980,Z980⟩,⟨(R u96 Z1645 96),Z5538,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2476 112),Z6336,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z291,Z3821,(R Z7218 u74 74),Z291⟩,⟨Z1133,Z5058,Z1133,Z1133⟩,⟨(R u98 Z1968 98),Z5741,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6642,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R Z484 u9 9),Z4761,(R (R Z7381 u75 75) u123 123),(R Z484 u9 9)⟩,⟨(R u89 Z1287 89),Z5168,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R Z2157 u34 34),Z5943,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z3105,Z6797,Z3105,Z3105⟩⟩,⟨⟨Z707,Z4897,Z7561,Z707⟩,⟨(R u89 Z1498 89),Z5291,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2333,Z6136,Z2333,Z2333⟩,⟨Z3326,Z6937,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z156,Z3615,Z7109,Z156⟩,⟨Z1018,Z4992,Z1018,Z1018⟩,⟨(R u98 Z1756 98),Z5574,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u116 (R u113 Z2602 113) 116),Z6388,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3857,(R Z7264 u74 74),(R (R Z326 u3 3) u5 5)⟩,⟨Z1165,Z5078,Z1165,Z1165⟩,⟨Z2023,Z5784,Z2023,Z2023⟩,⟨(R Z2865 u52 52),(R Z6714 u74 74),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z4791,Z7411,(R (R Z613 u74 74) u75 75)⟩,⟨(R Z1330 u25 25),Z5190,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2198,Z5994,Z2198,Z2198⟩,⟨Z3153,(R Z6827 u123 123),Z3153,Z3153⟩⟩,⟨⟨Z748,Z4916,Z7604,Z748⟩,⟨Z1519,Z5339,Z1519,Z1519⟩,⟨(R u48 Z2360 48),(R Z6175 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3385,(R Z6969 u123 123),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z186,Z3658,Z7169,Z186⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5013,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1801,Z5649,Z1801,Z1801⟩,⟨(R u116 (R Z2675 u114 114) 116),Z6446,(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩⟩,⟨⟨Z349,Z3874,(R Z7303 u75 75),Z349⟩,⟨Z1191,Z5113,Z1191,Z1191⟩,⟨(R u48 Z2048 48),Z5827,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2962,Z6741,Z2962,Z2962⟩⟩,⟨⟨Z648,Z4824,(R Z7459 u123 123),Z648⟩,⟨Z1385,Z5217,Z1385,Z1385⟩,⟨(R (R Z2241 u75 75) u123 123),Z6044,(R (R Z2241 u75 75) u123 123),(R (R Z2241 u75 75) u123 123)⟩,⟨(R u118 Z3202 118),(R Z6883 u123 123),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4933,Z7669,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1557 96),Z5396,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2402 48),(R (R Z6226 u74 74) u123 123),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3434,Z7021,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3496,(R Z7056 u75 75),(R u65 Z25 65)⟩,⟨Z936,Z4956,Z7827,Z936⟩,⟨(R u96 Z1604 96),Z5501,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2456 48),(R (R Z6288 u75 75) u123 123),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z267,Z3710,(R Z7199 u74 74),Z267⟩,⟨Z1116,Z5042,Z1116,Z1116⟩,⟨(R u116 (R u98 Z1858 98) 116),Z5704,(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨(R u118 (R Z2782 u114 114) 118),Z6576,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨(R u65 Z450 65),Z4745,(R Z7336 u75 75),(R u65 Z450 65)⟩,⟨(R u96 Z1232 96),Z5149,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2113,Z5865,Z2113,Z2113⟩,⟨(R (R Z3020 u51 51) u57 57),(R (R Z6777 u75 75) u123 123),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z679,Z4877,Z7505,Z679⟩,⟨(R u96 Z1452 96),Z5265,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2286 112),(R Z6104 u74 74),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6916 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3531,Z7086,(R u65 Z115 65)⟩,⟨(R Z984 u81 81),Z4977,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u96 Z1649 96),Z5558,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2480 112),(R Z6344 u123 123),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z296,Z3825,(R (R Z7225 u74 74) u123 123),Z296⟩,⟨(R u118 Z1139 118),Z5062,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u37 Z1978 37),Z5745,(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨Z2829,Z6650,Z2829,Z2829⟩⟩,⟨⟨Z531,Z4766,(R Z7394 u75 75),Z531⟩,⟨(R u89 Z1296 89),Z5174,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨(R Z2162 u34 34),Z5959,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3121,Z6805,Z3121,Z3121⟩⟩,⟨⟨Z721,Z4903,Z7565,Z721⟩,⟨Z1502,Z5298,Z1502,Z1502⟩,⟨(R Z2342 u101 101),Z6144,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3333,Z6946,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z160,Z3619,(R Z7116 u123 123),Z160⟩,⟨(R u116 Z1024 116),Z4996,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u114 114),Z5582,(R (R u98 (R Z1762 u97 97) 98) u114 114),(R (R u98 (R Z1762 u97 97) 98) u114 114)⟩,⟨(R u113 Z2614 113),Z6401,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z332,Z3861,(R Z7277 u74 74),Z332⟩,⟨Z1173,Z5083,Z1173,Z1173⟩,⟨(R Z2027 u101 101),Z5795,(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨(R u118 (R u116 Z2879 116) 118),Z6718,(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩⟩,⟨⟨Z618,Z4799,Z7420,Z618⟩,⟨(R u89 Z1338 89),Z5195,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2204,Z6014,Z2204,Z2204⟩,⟨Z3158,Z6853,Z3158,Z3158⟩⟩,⟨⟨Z766,Z4921,Z7617,Z766⟩,⟨(R u32 Z1523 32),Z5362,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2364 48),(R Z6180 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3397,Z6978,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z190,Z3665,(R (R Z7173 u74 74) u75 75),Z190⟩,⟨Z1071,Z5017,Z1071,Z1071⟩,⟨(R Z1813 u97 97),Z5671,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u116 (R Z2680 u114 114) 116),Z6459,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z353,Z3878,(R Z7307 u75 75),Z353⟩,⟨Z1196,Z5122,Z1196,Z1196⟩,⟨(R u112 Z2064 112),Z5831,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2976,(R (R Z6748 u74 74) u75 75),Z2976,Z2976⟩⟩,⟨⟨Z653,Z4842,(R Z7472 u123 123),Z653⟩,⟨Z1413,Z5227,Z1413,Z1413⟩,⟨(R u48 Z2248 48),Z6052,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3223,Z6889,Z3223,Z3223⟩⟩,⟨⟨Z894,Z4937,Z7682,Z894⟩,⟨(R u96 Z1561 96),Z5411,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2406 48),(R Z6234 u75 75),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3441,(R Z7034 u123 123),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3503,(R Z7065 u75 75),(R u1 Z36 1)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4960,Z7831,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1608 96),Z5520,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2465 48),Z6300,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨(R Z272 u5 5),Z3758,(R Z7203 u74 74),(R Z272 u5 5)⟩,⟨Z1124,Z5046,Z1124,Z1124⟩,⟨(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53),Z5720,(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53)⟩,⟨Z2787,Z6590,Z2787,Z2787⟩⟩,⟨⟨Z472,Z4750,(R Z7342 u75 75),Z472⟩,⟨(R u96 Z1242 96),Z5155,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2131 u97 97),Z5870,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3052,Z6784,Z3052,Z3052⟩⟩,⟨⟨Z689,Z4883,Z7532,Z689⟩,⟨Z1466,Z5277,Z1466,Z1466⟩,⟨Z2305,Z6112,Z2305,Z2305⟩,⟨Z3317,(R Z6920 u75 75),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3564,(R Z7093 u123 123),(R u65 Z127 65)⟩,⟨Z989,Z4983,Z989,Z989⟩,⟨(R u96 Z1653 96),Z5562,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2484 112),Z6354,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z300,Z3829,(R Z7234 u74 74),Z300⟩,⟨Z1148,Z5067,Z1148,Z1148⟩,⟨(R u37 Z1990 37),Z5750,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨Z2835,(R Z6696 u123 123),Z2835,Z2835⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4775,Z7398,(R (R Z538 u3 3) u9 9)⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5178,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨(R u98 Z2170 98),(R Z5966 u75 75),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3132,Z6814,Z3132,Z3132⟩⟩,⟨⟨Z736,Z4907,Z7574,Z736⟩,⟨Z1506,Z5305,Z1506,Z1506⟩,⟨(R Z2346 u101 101),Z6160,(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3341,Z6955,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3645,(R Z7143 u123 123),(R Z164 u3 3)⟩,⟨(R u116 Z1030 116),Z5000,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5592,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u116 Z2661 116),Z6416,(R u116 Z2661 116),(R u116 Z2661 116)⟩⟩,⟨⟨Z336,Z3866,(R (R Z7290 u74 74) u123 123),Z336⟩,⟨Z1180,Z5096,Z1180,Z1180⟩,⟨(R u48 Z2032 48),Z5815,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2936 113),Z6727,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z634,Z4808,Z7427,Z634⟩,⟨(R Z1359 u74 74),Z5199,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2209,(R Z6024 u123 123),Z2209,Z2209⟩,⟨(R Z3180 u54 54),Z6866,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z774,Z4925,(R Z7630 u123 123),Z774⟩,⟨(R u32 Z1533 32),Z5375,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2378 112),(R Z6186 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3420,Z7002,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3672,(R (R Z7179 u74 74) u75 75),(R u65 Z221 65)⟩,⟨Z1083,Z5021,Z1083,Z1083⟩,⟨Z1818,Z5684,Z1818,Z1818⟩,⟨(R u113 Z2718 113),Z6468,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z366,Z3884,(R Z7316 u75 75),Z366⟩,⟨Z1200,Z5131,Z1200,Z1200⟩,⟨(R u112 Z2071 112),Z5837,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2985,(R Z6755 u74 74),Z2985,Z2985⟩⟩,⟨⟨Z660,Z4848,Z7485,Z660⟩,⟨(R u32 Z1420 32),Z5234,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2255 48),Z6066,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3236,Z6898,Z3236,Z3236⟩⟩,⟨⟨(R u50 Z899 50),Z4941,Z7686,(R u50 Z899 50)⟩,⟨(R u32 Z1576 32),Z5422,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2410 48),(R Z6244 u75 75),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3447,(R Z7039 u74 74),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3515,Z7069,(R u1 Z41 1)⟩,⟨Z970,Z4968,(R Z7851 u123 123),Z970⟩,⟨(R u32 Z1636 32),Z5529,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2472 112),Z6316,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z283,Z3762,(R Z7212 u74 74),Z283⟩,⟨(R u118 Z1128 118),Z5053,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R (R Z1950 u34 34) u54 54),Z5730,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨Z2807,(R Z6596 u123 123),Z2807,Z2807⟩⟩,⟨⟨Z478,Z4755,(R (R Z7368 u75 75) u123 123),Z478⟩,⟨(R u89 Z1281 89),Z5164,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2136,Z5879,Z2136,Z2136⟩,⟨(R u116 Z3092 116),(R Z6791 u123 123),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z695,Z4888,Z7538,Z695⟩,⟨Z1486,Z5287,Z1486,Z1486⟩,⟨(R u37 Z2315 37),Z6121,(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨Z3322,(R (R Z6930 u75 75) u123 123),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z152,Z3589,Z7103,Z152⟩,⟨Z997,Z4988,Z997,Z997⟩,⟨(R u96 Z1657 96),Z5568,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2512 113),Z6367,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z320,Z3852,(R Z7258 u74 74),Z320⟩,⟨Z1160,Z5071,Z1160,Z1160⟩,⟨Z2009,Z5764,Z2009,Z2009⟩,⟨Z2839,Z6706,Z2839,Z2839⟩⟩,⟨⟨Z588,Z4779,Z7407,Z588⟩,⟨Z1323,Z5185,Z1323,Z1323⟩,⟨Z2189,Z5980,Z2189,Z2189⟩,⟨Z3147,Z6820,Z3147,Z3147⟩⟩,⟨⟨Z740,Z4912,Z7598,Z740⟩,⟨(R u89 Z1510 89),Z5311,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u48 Z2350 48),Z6168,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3372,Z6962,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z175,Z3652,(R Z7156 u123 123),Z175⟩,⟨Z1036,Z5006,Z1036,Z1036⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5631,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u116 Z2671 116),Z6436,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z345,Z3870,(R Z7294 u75 75),Z345⟩,⟨Z1187,Z5106,Z1187,Z1187⟩,⟨(R u48 Z2041 48),Z5823,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u50 Z2957 50),(R Z6731 u74 74),(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4819,Z7433,(R (R Z644 u5 5) u9 9)⟩,⟨Z1377,Z5208,Z1377,Z1377⟩,⟨(R Z2237 u75 75),(R Z6035 u74 74),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R u118 Z3189 118),(R Z6879 u123 123),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4929,Z7656,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1547 96),Z5380,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2388 112),(R Z6208 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3427,Z7008,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3684,(R (R (R Z7186 u74 74) u75 75) u123 123),(R u65 Z232 65)⟩,⟨(R Z1093 u81 81),Z5031,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u98 Z1845 98),Z5689,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u118 Z2764 118),Z6482,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z378,Z4734,(R Z7320 u75 75),Z378⟩,⟨(R u32 Z1209 32),Z5137,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2083,Z5853,Z2083,Z2083⟩,⟨(R Z2994 u114 114),(R (R Z6762 u74 74) u123 123),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z667,Z4858,Z7489,Z667⟩,⟨(R u32 Z1431 32),Z5251,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2269 112),Z6086,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3260 u123 123),(R Z6903 u74 74),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z920,Z4945,(R Z7780 u123 123),Z920⟩,⟨(R u32 Z1580 32),Z5453,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2430 112),(R Z6258 u75 75),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3454,(R Z7046 u74 74),Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3464,(R Z7053 u75 75),(R u65 Z20 65)⟩,⟨(R (R Z932 u81 81) u114 114),Z4950,(R Z7794 u123 123),(R (R Z932 u81 81) u114 114)⟩,⟨(R u96 Z1601 96),Z5487,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2435 112),(R Z6280 u75 75),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z262,Z3704,(R Z7193 u74 74),Z262⟩,⟨Z1100,Z5036,Z1100,Z1100⟩,⟨(R u116 Z1854 116),Z5695,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u118 Z2776 118),Z6490,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z404,Z4742,(R (R Z7330 u75 75) u123 123),Z404⟩,⟨(R u32 Z1219 32),Z5145,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5861,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3006,(R Z6770 u75 75),Z3006,Z3006⟩⟩,⟨⟨Z676,Z4870,(R Z7499 u123 123),Z676⟩,⟨(R u96 Z1446 96),Z5261,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2280 112),Z6098,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6913 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3525,Z7081,(R u65 Z67 65)⟩,⟨Z981,Z4974,Z981,Z981⟩,⟨(R u96 Z1646 96),Z5540,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2477 112),Z6338,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z293,Z3822,(R Z7220 u74 74),Z293⟩,⟨(R u118 Z1134 118),Z5059,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u118 (R u98 Z1969 98) 118),Z5742,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨Z2819,Z6643,Z2819,Z2819⟩⟩,⟨⟨Z518,Z4762,(R Z7382 u75 75),Z518⟩,⟨(R u89 Z1290 89),Z5171,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨(R Z2158 u34 34),Z5954,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3108,Z6799,Z3108,Z3108⟩⟩,⟨⟨(R Z718 u74 74),Z4899,(R Z7562 u123 123),(R Z718 u74 74)⟩,⟨(R u89 Z1499 89),Z5292,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2334,Z6141,Z2334,Z2334⟩,⟨Z3327,Z6939,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z157,Z3616,Z7111,Z157⟩,⟨(R u116 Z1019 116),Z4993,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5575,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u116 (R u113 Z2604 113) 116),Z6392,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨Z328,Z3858,(R Z7274 u74 74),Z328⟩,⟨Z1166,Z5080,Z1166,Z1166⟩,⟨(R Z2024 u101 101),Z5785,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨(R (R Z2866 u52 52) u54 54),(R Z6715 u75 75),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4793,Z7414,(R (R Z614 u74 74) u75 75)⟩,⟨Z1333,Z5192,Z1333,Z1333⟩,⟨Z2201,Z5996,Z2201,Z2201⟩,⟨Z3155,Z6828,Z3155,Z3155⟩⟩,⟨⟨Z749,Z4917,Z7614,Z749⟩,⟨(R u32 Z1520 32),Z5342,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2361 48),(R Z6176 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3388,Z6970,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z187,Z3660,(R Z7170 u123 123),Z187⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5014,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1808,Z5652,Z1808,Z1808⟩,⟨(R u116 (R Z2676 u114 114) 116),Z6448,(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩⟩,⟨⟨Z350,Z3875,(R Z7304 u75 75),Z350⟩,⟨Z1192,Z5114,Z1192,Z1192⟩,⟨(R u48 Z2050 48),Z5828,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2965,Z6744,Z2965,Z2965⟩⟩,⟨⟨Z650,Z4831,Z7460,Z650⟩,⟨(R u89 Z1388 89),Z5221,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2242,Z6046,Z2242,Z2242⟩,⟨Z3207,(R Z6884 u74 74),Z3207,Z3207⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4934,Z7670,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1558 96),Z5401,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2403 48),(R (R Z6228 u74 74) u123 123),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3436,Z7031,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3498,(R Z7059 u75 75),(R u65 Z28 65)⟩,⟨Z941,Z4957,(R Z7828 u123 123),Z941⟩,⟨(R u96 Z1605 96),Z5502,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2458 48),(R Z6290 u75 75),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R Z268 u5 5),Z3733,(R (R Z7200 u74 74) u123 123),(R Z268 u5 5)⟩,⟨(R Z1119 u54 54),Z5043,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u116 (R u98 Z1860 98) 116),Z5706,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R u118 (R Z2783 u114 114) 118),Z6586,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4746,(R Z7339 u75 75),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u96 Z1235 96),Z5150,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2115,Z5866,Z2115,Z2115⟩,⟨(R (R Z3021 u51 51) u57 57),Z6779,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z680,Z4878,Z7508,Z680⟩,⟨(R u96 Z1456 96),Z5266,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2287 112),(R Z6106 u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6917 u75 75),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3533,Z7088,(R u65 Z117 65)⟩,⟨(R Z985 u81 81),Z4978,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u96 Z1650 96),Z5559,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2481 112),Z6346,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z297,Z3826,(R Z7226 u74 74),Z297⟩,⟨(R u118 Z1140 118),Z5064,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u37 Z1981 37),Z5746,(R u37 Z1981 37),(R u37 Z1981 37)⟩,⟨Z2832,Z6652,Z2832,Z2832⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4767,(R (R Z7395 u75 75) u123 123),(R (R Z533 u3 3) u9 9)⟩,⟨(R u89 Z1299 89),Z5175,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨(R u98 Z2164 98),Z5960,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R (R Z3126 u53 53) u57 57),Z6806,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R Z723 u74 74),Z4904,(R Z7566 u123 123),(R Z723 u74 74)⟩,⟨(R u89 Z1503 89),Z5302,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R Z2343 u101 101),Z6154,(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3335,Z6947,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z161,Z3620,Z7138,Z161⟩,⟨(R u116 Z1025 116),Z4997,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u114 114),Z5583,(R (R u98 (R Z1763 u97 97) 98) u114 114),(R (R u98 (R Z1763 u97 97) 98) u114 114)⟩,⟨(R u113 Z2617 113),Z6402,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z333,Z3862,(R Z7287 u74 74),Z333⟩,⟨Z1175,Z5086,Z1175,Z1175⟩,⟨Z2028,Z5807,Z2028,Z2028⟩,⟨(R u113 Z2924 113),Z6719,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z621,Z4805,(R Z7421 u123 123),Z621⟩,⟨(R u89 Z1340 89),Z5196,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2205,Z6016,Z2205,Z2205⟩,⟨Z3165,(R Z6854 u123 123),Z3165,Z3165⟩⟩,⟨⟨(R Z771 u75 75),Z4922,Z7627,(R Z771 u75 75)⟩,⟨(R u32 Z1530 32),Z5364,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2375 112),(R Z6182 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3399,Z6979,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z191,Z3666,(R (R Z7174 u74 74) u75 75),Z191⟩,⟨Z1076,Z5018,Z1076,Z1076⟩,⟨(R Z1814 u97 97),Z5679,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6460,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z354,Z3879,(R Z7308 u75 75),Z354⟩,⟨Z1197,Z5124,Z1197,Z1197⟩,⟨(R u112 Z2065 112),Z5833,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2978,(R Z6750 u74 74),Z2978,Z2978⟩⟩,⟨⟨Z654,Z4843,Z7473,Z654⟩,⟨(R u32 Z1414 32),Z5228,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2249 48),Z6053,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3224,Z6892,Z3224,Z3224⟩⟩,⟨⟨Z895,Z4938,(R Z7683 u123 123),Z895⟩,⟨Z1572,Z5413,Z1572,Z1572⟩,⟨(R u48 Z2407 48),(R Z6238 u75 75),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3443,Z7035,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3505,(R (R Z7066 u75 75) u123 123),(R u1 Z37 1)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4965,(R Z7832 u123 123),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1624,Z5524,Z1624,Z1624⟩,⟨(R u48 Z2468 48),Z6302,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z273,Z3759,(R Z7206 u74 74),Z273⟩,⟨(R u118 Z1125 118),Z5049,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53),Z5724,(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53)⟩,⟨Z2795,Z6591,Z2795,Z2795⟩⟩,⟨⟨Z475,Z4751,(R Z7363 u75 75),Z475⟩,⟨(R u96 Z1244 96),Z5157,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2133 u97 97),Z5871,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3075,Z6786,Z3075,Z3075⟩⟩,⟨⟨Z692,Z4884,Z7535,Z692⟩,⟨Z1475,Z5280,Z1475,Z1475⟩,⟨(R u37 Z2312 37),Z6114,(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨Z3319,(R Z6923 u75 75),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3566,Z7094,(R u65 Z130 65)⟩,⟨Z991,Z4984,Z991,Z991⟩,⟨(R u96 Z1654 96),Z5563,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2485 112),Z6356,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z308,Z3830,(R Z7235 u74 74),Z308⟩,⟨Z1149,Z5068,Z1149,Z1149⟩,⟨(R u37 Z1993 37),Z5751,(R u37 Z1993 37),(R u37 Z1993 37)⟩,⟨Z2836,Z6700,Z2836,Z2836⟩⟩,⟨⟨Z567,Z4776,Z7399,Z567⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5179,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨(R u98 Z2176 98),(R Z5968 u75 75),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3138,Z6815,Z3138,Z3138⟩⟩,⟨⟨Z737,Z4909,Z7575,Z737⟩,⟨Z1507,Z5306,Z1507,Z1507⟩,⟨(R Z2347 u101 101),(R Z6162 u123 123),(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3351,(R Z6957 u123 123),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3647,Z7144,(R Z165 u3 3)⟩,⟨(R u116 Z1031 116),Z5001,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5597,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u116 Z2662 116),Z6422,(R u116 Z2662 116),(R u116 Z2662 116)⟩⟩,⟨⟨Z341,Z3867,(R Z7291 u74 74),Z341⟩,⟨Z1181,Z5097,Z1181,Z1181⟩,⟨(R u48 Z2035 48),Z5816,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 (R u89 Z2937 89) 113),Z6728,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4812,Z7430,(R (R Z639 u5 5) u9 9)⟩,⟨Z1360,Z5202,Z1360,Z1360⟩,⟨Z2217,Z6026,Z2217,Z2217⟩,⟨Z3181,(R Z6867 u123 123),Z3181,Z3181⟩⟩,⟨⟨(R Z775 u75 75),Z4926,Z7631,(R Z775 u75 75)⟩,⟨(R u32 Z1534 32),Z5376,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2385 112),(R Z6188 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3422,Z7005,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3675,(R (R Z7181 u74 74) u75 75),(R u65 Z225 65)⟩,⟨(R Z1089 u81 81),Z5028,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R (R Z1839 u34 34) u52 52),Z5685,(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨(R u113 Z2720 113),Z6477,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z374,Z3885,(R Z7317 u75 75),Z374⟩,⟨Z1201,Z5132,Z1201,Z1201⟩,⟨(R u112 Z2073 112),Z5848,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2988,(R Z6757 u74 74),Z2988,Z2988⟩⟩,⟨⟨Z664,Z4851,(R Z7486 u123 123),Z664⟩,⟨(R u32 Z1425 32),Z5236,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2259 48),Z6068,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3253,(R Z6899 u123 123),Z3253,Z3253⟩⟩,⟨⟨(R u50 Z902 50),Z4942,(R Z7687 u123 123),(R u50 Z902 50)⟩,⟨(R u32 Z1577 32),Z5423,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2411 48),(R Z6245 u75 75),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3449,(R Z7040 u74 74),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3519,Z7073,(R u1 Z43 1)⟩,⟨Z971,Z4969,(R Z7852 u123 123),Z971⟩,⟨(R u32 Z1642 32),Z5531,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2473 112),Z6322,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z287,Z3763,(R (R Z7213 u74 74) u123 123),Z287⟩,⟨Z1129,Z5055,Z1129,Z1129⟩,⟨(R u118 (R u98 Z1962 98) 118),Z5731,(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨(R (R Z2808 u51 51) u53 53),Z6600,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R Z480 u9 9),Z4757,(R Z7369 u75 75),(R Z480 u9 9)⟩,⟨(R u89 Z1283 89),Z5165,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2140,Z5895,Z2140,Z2140⟩,⟨(R u116 Z3093 116),Z6792,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z697,Z4889,Z7548,Z697⟩,⟨(R Z1488 u25 25),Z5288,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨Z2318,Z6122,Z2318,Z2318⟩,⟨Z3323,(R Z6931 u75 75),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z153,Z3594,Z7104,Z153⟩,⟨(R Z1014 u52 52),Z4989,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u96 Z1658 96),Z5570,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2515 113),Z6368,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3854,(R Z7261 u74 74),(R (R Z322 u3 3) u5 5)⟩,⟨Z1161,Z5072,Z1161,Z1161⟩,⟨Z2010,Z5766,Z2010,Z2010⟩,⟨Z2840,Z6708,Z2840,Z2840⟩⟩,⟨⟨Z590,Z4783,Z7408,Z590⟩,⟨Z1326,Z5186,Z1326,Z1326⟩,⟨Z2191,Z5981,Z2191,Z2191⟩,⟨Z3150,Z6822,Z3150,Z3150⟩⟩,⟨⟨Z741,Z4913,Z7601,Z741⟩,⟨(R u89 Z1511 89),Z5312,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u48 Z2351 48),(R (R Z6170 u74 74) u75 75),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3375,Z6964,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z177,Z3653,Z7157,Z177⟩,⟨Z1042,Z5007,Z1042,Z1042⟩,⟨Z1796,Z5636,Z1796,Z1796⟩,⟨(R u116 Z2672 116),Z6438,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z346,Z3871,(R Z7295 u75 75),Z346⟩,⟨Z1188,Z5107,Z1188,Z1188⟩,⟨(R u48 Z2044 48),Z5824,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2958,Z6734,Z2958,Z2958⟩⟩,⟨⟨Z645,Z4820,Z7454,Z645⟩,⟨Z1379,Z5211,Z1379,Z1379⟩,⟨(R (R Z2238 u75 75) u123 123),(R Z6036 u74 74),(R (R Z2238 u75 75) u123 123),(R (R Z2238 u75 75) u123 123)⟩,⟨Z3190,Z6880,Z3190,Z3190⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4930,Z7657,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1548 96),Z5391,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2389 112),(R Z6218 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3428,Z7018,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3697,(R (R Z7187 u74 74) u75 75),(R u65 Z237 65)⟩,⟨(R Z1094 u81 81),Z5032,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R u98 Z1846 98),Z5691,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u118 Z2768 118),Z6484,(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z379,Z4736,(R Z7323 u75 75),Z379⟩,⟨(R u32 Z1210 32),Z5139,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2084,Z5855,Z2084,Z2084⟩,⟨(R Z2996 u114 114),(R Z6763 u74 74),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z668,Z4861,Z7492,Z668⟩,⟨(R u32 Z1432 32),Z5252,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2273 112),Z6088,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3261,(R Z6904 u74 74),Z3261,Z3261⟩⟩,⟨⟨Z923,Z4946,Z7781,Z923⟩,⟨(R u32 Z1581 32),Z5459,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2431 112),(R Z6260 u75 75),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3455,(R Z7049 u74 74),Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3465,(R Z7054 u75 75),(R u65 Z21 65)⟩,⟨(R (R Z933 u81 81) u114 114),Z4951,Z7795,(R (R Z933 u81 81) u114 114)⟩,⟨(R u96 Z1602 96),Z5494,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2436 112),(R Z6282 u75 75),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z263,Z3706,(R Z7195 u74 74),Z263⟩,⟨Z1101,Z5039,Z1101,Z1101⟩,⟨(R u116 (R u98 Z1856 98) 116),Z5696,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u118 Z2780 118),Z6492,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z405,Z4743,(R Z7331 u75 75),Z405⟩,⟨(R u32 Z1221 32),Z5146,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5862,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3009,(R Z6772 u75 75),Z3009,Z3009⟩⟩,⟨⟨Z677,Z4875,Z7500,Z677⟩,⟨(R u96 Z1450 96),Z5263,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2281 112),Z6100,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6914 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3528,Z7082,(R u98 (R u65 Z68 65) 98)⟩,⟨Z982,Z4975,Z982,Z982⟩,⟨(R u96 Z1647 96),Z5541,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2478 112),Z6340,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z294,Z3823,(R Z7223 u74 74),Z294⟩,⟨(R u118 Z1137 118),Z5060,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u118 Z1970 118),Z5743,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2820,(R Z6646 u123 123),Z2820,Z2820⟩⟩,⟨⟨Z519,Z4763,(R Z7392 u75 75),Z519⟩,⟨(R u89 Z1292 89),Z5172,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2159,Z5956,Z2159,Z2159⟩,⟨Z3109,Z6802,Z3109,Z3109⟩⟩,⟨⟨(R Z719 u74 74),Z4900,Z7563,(R Z719 u74 74)⟩,⟨Z1500,Z5294,Z1500,Z1500⟩,⟨Z2337,Z6142,Z2337,Z2337⟩,⟨Z3328,(R Z6944 u123 123),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z158,Z3617,Z7114,Z158⟩,⟨Z1021,Z4994,Z1021,Z1021⟩,⟨(R u98 (R Z1760 u97 97) 98),Z5576,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z6394 u123 123),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨Z329,Z3859,(R Z7275 u74 74),Z329⟩,⟨Z1167,Z5081,Z1167,Z1167⟩,⟨(R Z2025 u101 101),Z5788,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R u118 (R u116 Z2867 116) 118),Z6716,(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩⟩,⟨⟨(R Z616 u75 75),Z4797,Z7416,(R Z616 u75 75)⟩,⟨(R u89 Z1335 89),Z5193,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2202,Z6002,Z2202,Z2202⟩,⟨Z3156,Z6849,Z3156,Z3156⟩⟩,⟨⟨Z764,Z4919,Z7615,Z764⟩,⟨(R u32 Z1521 32),Z5353,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2362 48),(R Z6178 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3394,Z6973,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z188,Z3661,Z7171,Z188⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5015,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1809,Z5658,Z1809,Z1809⟩,⟨(R u116 (R Z2677 u114 114) 116),Z6457,(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩⟩,⟨⟨Z351,Z3876,(R (R Z7305 u75 75) u123 123),Z351⟩,⟨Z1193,Z5116,Z1193,Z1193⟩,⟨(R u112 Z2058 112),Z5829,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u50 Z2966 50),Z6745,(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨Z651,Z4833,Z7470,Z651⟩,⟨(R u89 Z1397 89),Z5225,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u48 Z2243 48),Z6048,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3211,Z6887,Z3211,Z3211⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4935,(R Z7671 u123 123),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1559 96),Z5404,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2404 48),(R Z6230 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3437,(R Z7032 u123 123),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3500,(R Z7061 u75 75),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z957 u3 3) u17 17),Z4958,Z7829,(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1606 96),Z5505,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2462 48),Z6294,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨(R Z269 u5 5),Z3738,(R Z7201 u74 74),(R Z269 u5 5)⟩,⟨(R Z1121 u54 54),Z5044,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u37 Z1873 37),Z5707,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u118 (R Z2785 u114 114) 118),Z6588,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨Z470,Z4747,(R Z7340 u75 75),Z470⟩,⟨(R u96 Z1238 96),Z5151,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2121,Z5867,Z2121,Z2121⟩,⟨(R (R Z3023 u51 51) u57 57),Z6780,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z681,Z4881,(R Z7510 u123 123),Z681⟩,⟨(R u96 Z1457 96),Z5267,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2295,(R Z6108 u75 75),Z2295,Z2295⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6918 u75 75),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3540,Z7091,(R u65 Z118 65)⟩,⟨(R Z986 u81 81),Z4979,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u96 Z1651 96),Z5560,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2482 112),Z6348,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z298,Z3827,(R Z7229 u74 74),Z298⟩,⟨(R u118 Z1141 118),Z5065,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u37 Z1988 37),Z5748,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨Z2833,Z6690,Z2833,Z2833⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4769,(R Z7396 u75 75),(R (R Z534 u3 3) u9 9)⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5176,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2165,(R Z5962 u74 74),Z2165,Z2165⟩,⟨(R (R Z3130 u53 53) u57 57),Z6809,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z724,Z4905,Z7569,Z724⟩,⟨(R u89 Z1504 89),Z5303,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2344,Z6156,Z2344,Z2344⟩,⟨Z3337,Z6950,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3642,Z7141,(R Z162 u3 3)⟩,⟨(R u116 Z1028 116),Z4998,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1765,Z5585,Z1765,Z1765⟩,⟨(R u116 Z2659 116),Z6404,(R u116 Z2659 116),(R u116 Z2659 116)⟩⟩,⟨⟨Z334,Z3863,(R (R Z7288 u74 74) u123 123),Z334⟩,⟨Z1177,Z5091,Z1177,Z1177⟩,⟨(R Z2029 u101 101),Z5810,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨(R u113 Z2927 113),Z6722,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z622,Z4806,Z7422,Z622⟩,⟨(R u89 Z1342 89),Z5197,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2206,Z6020,Z2206,Z2206⟩,⟨Z3177,Z6855,Z3177,Z3177⟩⟩,⟨⟨(R Z772 u75 75),Z4923,(R Z7628 u123 123),(R Z772 u75 75)⟩,⟨(R u32 Z1531 32),Z5368,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2376 112),(R Z6184 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3412,(R Z6980 u123 123),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z192,Z3668,(R (R Z7175 u74 74) u75 75),Z192⟩,⟨Z1077,Z5019,Z1077,Z1077⟩,⟨(R Z1815 u97 97),Z5681,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u118 (R u113 Z2712 113) 118),Z6465,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z359,Z3880,(R Z7311 u75 75),Z359⟩,⟨Z1198,Z5125,Z1198,Z1198⟩,⟨(R u112 Z2067 112),Z5834,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2982,(R Z6751 u74 74),Z2982,Z2982⟩⟩,⟨⟨Z656,Z4844,Z7483,Z656⟩,⟨(R u32 Z1418 32),Z5230,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2253 48),Z6054,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3234,Z6894,Z3234,Z3234⟩⟩,⟨⟨(R u50 Z896 50),Z4939,Z7684,(R u50 Z896 50)⟩,⟨(R u32 Z1573 32),Z5414,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2408 48),(R Z6240 u75 75),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3445,(R (R Z7037 u74 74) u75 75),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3506,(R Z7067 u75 75),(R u1 Z38 1)⟩,⟨Z967,Z4966,(R Z7849 u123 123),Z967⟩,⟨(R u32 Z1629 32),Z5526,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2469 48),Z6304,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z276,Z3760,(R Z7208 u74 74),Z276⟩,⟨Z1126,Z5050,Z1126,Z1126⟩,⟨(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53),Z5726,(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53)⟩,⟨Z2796,Z6592,Z2796,Z2796⟩⟩,⟨⟨Z476,Z4752,(R Z7366 u75 75),Z476⟩,⟨(R u96 Z1245 96),Z5159,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2134 u97 97),Z5872,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R Z3077 u52 52),Z6789,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z693,Z4885,Z7536,Z693⟩,⟨Z1476,Z5285,Z1476,Z1476⟩,⟨(R u37 Z2313 37),Z6118,(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3320,(R Z6925 u75 75),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3572,Z7098,(R Z139 u75 75)⟩,⟨Z992,Z4985,Z992,Z992⟩,⟨(R u96 Z1655 96),Z5564,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2487 112),Z6365,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z309,Z3831,(R (R Z7236 u74 74) u123 123),Z309⟩,⟨Z1155,Z5069,Z1155,Z1155⟩,⟨Z1996,Z5752,Z1996,Z1996⟩,⟨Z2837,(R Z6702 u123 123),Z2837,Z2837⟩⟩,⟨⟨Z568,Z4777,Z7402,Z568⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5183,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨(R u98 Z2179 98),Z5970,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3141,(R Z6816 u123 123),Z3141,Z3141⟩⟩,⟨⟨Z738,Z4910,(R Z7576 u123 123),Z738⟩,⟨Z1508,Z5308,Z1508,Z1508⟩,⟨Z2348,(R Z6164 u123 123),Z2348,Z2348⟩,⟨Z3352,Z6958,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z173,Z3649,Z7154,Z173⟩,⟨(R u116 Z1034 116),Z5002,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5603,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u116 Z2663 116),Z6424,(R u116 Z2663 116),(R u116 Z2663 116)⟩⟩,⟨⟨Z343,Z3868,(R (R Z7292 u74 74) u123 123),Z343⟩,⟨Z1185,Z5100,Z1185,Z1185⟩,⟨(R u48 Z2038 48),Z5817,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 (R u89 Z2939 89) 113),(R Z6729 u123 123),(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4817,Z7431,(R (R Z640 u5 5) u9 9)⟩,⟨Z1368,Z5203,Z1368,Z1368⟩,⟨Z2226,Z6030,Z2226,Z2226⟩,⟨(R Z3182 u54 54),Z6868,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z777,Z4927,(R Z7632 u123 123),Z777⟩,⟨(R u32 Z1535 32),Z5378,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2386 112),(R Z6198 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3424,Z7006,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3677,(R (R Z7184 u74 74) u75 75),(R u65 Z226 65)⟩,⟨(R Z1090 u81 81),Z5029,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R Z1843 u52 52),Z5686,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2725 113),Z6478,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z375,Z3886,(R (R Z7318 u75 75) u123 123),Z375⟩,⟨(R u32 Z1203 32),Z5134,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2074 112),Z5849,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2991,(R Z6760 u74 74),Z2991,Z2991⟩⟩,⟨⟨Z665,Z4854,Z7487,Z665⟩,⟨(R u32 Z1426 32),Z5242,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2260 48),Z6074,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3258 u123 123),(R (R Z6901 u74 74) u75 75),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R u50 Z903 50),Z4943,Z7778,(R u50 Z903 50)⟩,⟨(R u32 Z1578 32),Z5427,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2428 112),(R Z6246 u75 75),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3451,(R Z7041 u74 74),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3521,Z7075,(R u65 Z62 65)⟩,⟨Z972,Z4971,Z972,Z972⟩,⟨(R u96 Z1643 96),Z5534,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2474 112),Z6324,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z289,Z3764,(R Z7214 u74 74),Z289⟩,⟨(R u118 Z1130 118),Z5056,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R u98 Z1963 98),Z5733,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R (R Z2809 u51 51) u53 53),Z6640,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R Z481 u9 9),Z4758,(R Z7379 u75 75),(R Z481 u9 9)⟩,⟨(R u89 Z1284 89),Z5166,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2143,Z5919,Z2143,Z2143⟩,⟨Z3094,Z6793,Z3094,Z3094⟩⟩,⟨⟨Z705,Z4892,(R Z7550 u123 123),Z705⟩,⟨(R Z1489 u25 25),Z5289,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2327,Z6124,Z2327,Z2327⟩,⟨Z3324,Z6932,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z154,Z3613,(R Z7105 u123 123),Z154⟩,⟨Z1016,Z4990,Z1016,Z1016⟩,⟨(R u98 Z1749 98),Z5572,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),Z6385,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3855,(R Z7262 u74 74),(R (R Z323 u3 3) u5 5)⟩,⟨Z1162,Z5073,Z1162,Z1162⟩,⟨Z2021,Z5770,Z2021,Z2021⟩,⟨(R (R Z2861 u52 52) u54 54),(R Z6712 u123 123),(R (R Z2861 u52 52) u54 54),(R (R Z2861 u52 52) u54 54)⟩⟩,⟨⟨Z591,Z4784,(R Z7409 u123 123),Z591⟩,⟨Z1327,Z5188,Z1327,Z1327⟩,⟨Z2193,Z5982,Z2193,Z2193⟩,⟨Z3151,Z6825,Z3151,Z3151⟩⟩,⟨⟨Z742,Z4914,Z7602,Z742⟩,⟨Z1512,Z5332,Z1512,Z1512⟩,⟨(R u48 Z2352 48),(R (R Z6172 u74 74) u75 75),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3382,Z6967,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z179,Z3654,Z7167,Z179⟩,⟨Z1044,Z5010,Z1044,Z1044⟩,⟨Z1798,Z5638,Z1798,Z1798⟩,⟨(R u116 Z2673 116),Z6440,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z347,Z3872,(R Z7298 u75 75),Z347⟩,⟨Z1189,Z5108,Z1189,Z1189⟩,⟨(R u48 Z2045 48),Z5825,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2959,Z6735,Z2959,Z2959⟩⟩,⟨⟨Z646,Z4821,Z7457,Z646⟩,⟨Z1380,Z5213,Z1380,Z1380⟩,⟨(R (R Z2239 u75 75) u123 123),(R Z6038 u75 75),(R (R Z2239 u75 75) u123 123),(R (R Z2239 u75 75) u123 123)⟩,⟨(R u118 Z3192 118),(R Z6881 u123 123),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4931,(R Z7658 u123 123),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1549 96),Z5393,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2390 112),(R Z6220 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3430,Z7019,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R Z244 u101 101),Z3699,(R Z7188 u74 74),(R Z244 u101 101)⟩,⟨Z1095,Z5033,Z1095,Z1095⟩,⟨(R u116 (R u98 Z1847 98) 116),Z5692,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u118 Z2769 118),(R Z6485 u123 123),(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨Z380,Z4737,(R Z7325 u75 75),Z380⟩,⟨(R u32 Z1215 32),Z5141,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2104 u33 33) u57 57),Z5856,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R Z2997 u114 114),(R Z6764 u75 75),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z669,Z4863,Z7494,Z669⟩,⟨(R u96 Z1440 96),Z5254,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2274 112),Z6090,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3262 u123 123),(R Z6905 u74 74),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z926,Z4947,Z7791,Z926⟩,⟨(R u32 Z1582 32),Z5473,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2432 112),(R Z6266 u75 75),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3456,(R Z7050 u74 74),Z3456,Z3456⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42408 ok42408)
