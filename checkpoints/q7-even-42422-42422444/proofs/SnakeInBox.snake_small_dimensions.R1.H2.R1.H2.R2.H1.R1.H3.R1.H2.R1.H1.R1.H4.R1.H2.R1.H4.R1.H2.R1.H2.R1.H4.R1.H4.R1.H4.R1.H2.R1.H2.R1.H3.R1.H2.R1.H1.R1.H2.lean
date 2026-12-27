import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s18901 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 8043735273822407524396) (lf 1106053) (lf 1106053)) (node (lf 12819292327) (lf 129753781469226) (lf 12819292327) (lf 12819292327)) (lf 16846135515) (lf 3359031)) (node (node (lf 7600770206283894702214) (lf 8043744286519220420662) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 17114325179) (lf 136355079848104) (lf 3457393)) (node (node (lf 100617059377319) (lf 108860778528776) (lf 100617059377319) (lf 100617059377319)) (lf 1486237360290627659) (lf 68727329169461) (lf 8043555118842196099096)) (node (node (lf 846773498580123812) (lf 127554489745446) (lf 846773498580123812) (lf 846773498580123812)) (lf 7583965257) (lf 1139548160517701820) (lf 7822257242551085383708))) (node (node (node (lf 1630343) (lf 9298140893534214635566) (lf 1630343) (lf 1630343)) (node (lf 12416622745) (lf 9224434979833511772202) (lf 12416622745) (lf 12416622745)) (lf 8389369885) (lf 3342661)) (node (node (lf 117658348617862) (lf 7896161336625625464904) (lf 117658348617862) (lf 117658348617862)) (lf 1613893) (lf 13429788193594314407980) (lf 3539325)) (node (node (lf 57727112224777) (lf 107761669537806) (lf 57727112224777) (lf 57727112224777)) (lf 6241755211) (lf 1684415537855774774) (lf 7822320290746845429784)) (node (node (lf 131403519221931) (lf 2048122) (lf 131403519221931) (lf 131403519221931)) (lf 185823505596500) (lf 3482023) (lf 9371927859933582409756))) (node (node (node (lf 92919001391241) (lf 7822338320538517733428) (lf 92919001391241) (lf 92919001391241)) (node (lf 4094124085) (lf 127556905664586) (lf 4094124085) (lf 4094124085)) (lf 6375989279) (lf 3457359)) (node (node (lf 119857371906186) (lf 9372081008709192351820) (lf 119857371906186) (lf 119857371906186)) (lf 118211393167559) (lf 13503584177088541573166) (lf 7822176171160722800656)) (node (node (lf 8560081976655523119240) (lf 93468018163726) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1695823) (lf 1121531563521933528) (lf 8043744270026546003992)) (node (node (lf 8781505959783715618958) (lf 129753378816036) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 135804250415303) (lf 3457297) (lf 8043591156435308150824))) (node (node (node (lf 5167751197) (lf 9371927873127721943092) (lf 5167751197) (lf 5167751197)) (node (lf 16980091061) (lf 8781541999571487998020) (lf 16980091061) (lf 16980091061)) (lf 1810641) (lf 3195235)) (node (node (lf 29140078370853) (lf 7453124191697502322696) (lf 29140078370853) (lf 29140078370853)) (lf 128107132035271) (lf 132507192107241) (lf 7896161305839299887120)) (node (node (lf 1417261) (lf 9224263827654508593166) (lf 1417261) (lf 1417261)) (lf 122609439695047) (lf 16980599003) (lf 9371720694350722990108)) (node (node (lf 16174686377) (lf 130853024677926) (lf 16174686377) (lf 16174686377)) (lf 14564384969) (lf 3309861) (lf 6715425585324827770924)))) (node (node (node (node (lf 11074084997) (lf 9298122878036193493036) (lf 11074084997) (lf 11074084997)) (node (lf 3825655861) (lf 137450362978346) (lf 3825655861) (lf 3825655861)) (lf 16846119115) (lf 3391803)) (node (node (lf 7600842271574514024582) (lf 9372080996614564446262) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 12819226783) (lf 7315742795) (lf 3252619)) (node (node (lf 819750800968704134) (lf 130851011411976) (lf 819750800968704134) (lf 819750800968704134)) (lf 120410416455883) (lf 16712114389) (lf 6862999526919656341528)) (node (node (lf 1062952877965025444) (lf 137450094542886) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 16174948559) (lf 69826975227967) (lf 9371846795140289593372))) (node (node (node (lf 40133852274697) (lf 7600878312461798129716) (lf 40133852274697) (lf 40133852274697)) (node (lf 16711622809) (lf 127556503011396) (lf 16711622809) (lf 16711622809)) (lf 14832853149) (lf 3260743)) (node (node (lf 1253401) (lf 9298122893429356281928) (lf 1253401) (lf 1253401)) (lf 178126521466949) (lf 139104396091565) (lf 3441023)) (node (node (lf 128104447402149) (lf 134149948997646) (lf 128104447402149) (lf 128104447402149)) (lf 114912724082885) (lf 136905775308983) (lf 7822338305145354944536)) (node (node (lf 96218744414351) (lf 129755928952906) (lf 96218744414351) (lf 96218744414351)) (lf 7852433477) (lf 3211529) (lf 7822230222052832739358))) (node (node (node (lf 7379382255801213173892) (lf 9371864822732938641460) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4094074925) (lf 135253487173706) (lf 4094074925) (lf 4094074925)) (lf 17114587355) (lf 3424597)) (node (node (lf 156136825651229) (lf 9298122900026426048596) (lf 156136825651229) (lf 156136825651229)) (lf 117661167575174) (lf 140203907735727) (lf 9371702673355143708688)) (node (node (lf 1400875) (lf 127552879132686) (lf 1400875) (lf 1400875)) (lf 61028197556295) (lf 1121530463204868280) (lf 9371927857734559154200)) (node (node (lf 3288719401) (lf 7305793448880598712356) (lf 3288719401) (lf 3288719401)) (lf 14967038151) (lf 3473689) (lf 7896107275837910876200))) (node (node (node (lf 1171471) (lf 8043618185729653817398) (lf 1171471) (lf 1171471)) (node (lf 1564735) (lf 9224444002425929318470) (lf 1564735) (lf 1564735)) (lf 1908841) (lf 3342691)) (node (node (lf 99517413531813) (lf 9224011622776840503304) (lf 99517413531813) (lf 99517413531813)) (lf 128107132035269) (lf 132507192074417) (lf 6641530511643681980440)) (node (node (lf 59926403964965) (lf 9076842997451894620174) (lf 59926403964965) (lf 59926403964965)) (lf 122609439694991) (lf 2072701) (lf 7527082315773431414812)) (node (node (lf 11363716799950966136868) (lf 8560172046994641551398) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 16711885013) (lf 3227943) (lf 8043591158634331406380)))) (node (node (node (node (lf 9597689991) (lf 7896017207143898185774) (lf 9597689991) (lf 9597689991)) (node (lf 3825639465) (lf 8781541985277836836906) (lf 3825639465) (lf 3825639465)) (lf 6241869901) (lf 3440961)) (node (node (lf 114358941237384) (lf 7896125300132025040954) (lf 114358941237384) (lf 114358941237384)) (lf 1441185969646010416) (lf 7449960491) (lf 3219847)) (node (node (lf 100067236438150) (lf 7453367386077380771848) (lf 100067236438150) (lf 100067236438150)) (lf 113263389532298) (lf 139104933028021) (lf 7379517368183718068248)) (node (node (lf 25841409253391) (lf 1605700) (lf 25841409253391) (lf 25841409253391)) (lf 14027432081) (lf 140204578824383) (lf 9298077833243826683932))) (node (node (node (lf 1188989886728896521) (lf 9371765743541136310324) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 138001394393259) (lf 135253084520516) (lf 138001394393259) (lf 138001394393259)) (lf 16980353229) (lf 3195211)) (node (node (lf 14563877001) (lf 7896161338824648720460) (lf 14563877001) (lf 14563877001)) (lf 116561655931012) (lf 138554573168812) (lf 6346364587667236257808)) (node (node (lf 128105521160359) (lf 7305649321597894688782) (lf 128105521160359) (lf 128105521160359)) (lf 130306960629963) (lf 2039929) (lf 9371864807339775852568)) (node (node (lf 131403384971407) (lf 137454792163436) (lf 131403384971407) (lf 131403384971407)) (lf 120960776315076) (lf 3195149) (lf 9298113863140357341214))) (node (node (node (lf 1171595) (lf 7896161325630509187124) (lf 1171595) (lf 1171595)) (node (lf 8389107757) (lf 135255500439656) (lf 8389107757) (lf 8389107757)) (lf 17114587343) (lf 3375457)) (node (node (lf 157236471513119) (lf 9372081013107238862932) (lf 157236471513119) (lf 157236471513119)) (lf 40136939708425) (lf 139654084812974) (lf 7822230214356251344912)) (node (node (lf 1342130966965370923) (lf 135249460641806) (lf 1342130966965370923) (lf 1342130966965370923)) (lf 61029271330887) (lf 68727732002875) (lf 7895963154052764991516)) (node (node (lf 11879702701) (lf 8560054953404329705510) (lf 11879702701) (lf 11879702701)) (lf 1777753) (lf 3391773) (lf 7896125290236420390952))) (node (node (node (lf 1216014783430656015) (lf 9298059833138968330294) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 4228309023) (lf 1621361843598065704) (lf 3178861)) (node (node (lf 94569275629700) (lf 127552476479496) (lf 94569275629700) (lf 94569275629700)) (lf 7969930299079227113608) (lf 1085498367919390896) (lf 8043483061248158040088)) (node (node (lf 7315234853) (lf 1343524) (lf 7315234853) (lf 7315234853)) (lf 8781650092566125297862) (lf 14020088509751603462204) (lf 9297969746852769595420)) (node (node (lf 1499191) (lf 8781559997477323096102) (lf 1499191) (lf 1499191)) (lf 16711884953) (lf 3162411) (lf 8043600165833586163756)))) (node (node (node (node (lf 1171591) (lf 8043735274921919152174) (lf 1171591) (lf 1171591)) (node (lf 12416639145) (lf 8560199070791429079082) (lf 12416639145) (lf 12416639145)) (lf 8389369941) (lf 3547567)) (node (node (lf 10671562887) (lf 9371900854828492554298) (lf 10671562887) (lf 10671562887)) (lf 1548473) (lf 109412288176133265261412394) (lf 3391869)) (node (node (lf 22542605918217) (lf 8781713103371979554824) (lf 22542605918217) (lf 22542605918217)) (lf 59928820162635) (lf 2023543) (lf 8043600154838469885976)) (node (node (lf 61026049777679) (lf 1933420) (lf 61026049777679) (lf 61026049777679)) (lf 6107619413) (lf 3219847) (lf 9298113862040845713436))) (node (node (node (lf 92918464454789) (lf 7896107282434980642868) (lf 92918464454789) (lf 92918464454789)) (node (lf 16845889723) (lf 130855172161606) (lf 16845889723) (lf 16845889723)) (lf 8523604059) (lf 3375437)) (node (node (lf 14698143901) (lf 9298122895628379537484) (lf 14698143901) (lf 14698143901)) (lf 1468220762757857351) (lf 1957999) (lf 7379409277394614468624)) (node (node (lf 128105521160357) (lf 7231871352502177021966) (lf 128105521160357) (lf 128105521160357)) (lf 1062963875027697860) (lf 136905775456473) (lf 7896161310237346398232)) (node (node (lf 131404458745999) (lf 8781397866791225835556) (lf 131404458745999) (lf 131404458745999)) (lf 1761367) (lf 3211535) (lf 7895981175048344272936))) (node (node (node (lf 1663115) (lf 8043744285419708792884) (lf 1663115) (lf 1663115)) (node (lf 12685107357) (lf 137454792163436) (lf 12685107357) (lf 12685107357)) (lf 1827037) (lf 3490145)) (node (node (lf 12819095695) (lf 78074452492296) (lf 12819095695) (lf 12819095695)) (lf 114912455614661) (lf 62129856946281) (lf 7822320286348798918672)) (node (node (lf 102266259734699) (lf 9076680867865308987406) (lf 102266259734699) (lf 102266259734699)) (lf 114912858300615) (lf 13946306041455445885018) (lf 7527046286976412385308)) (node (node (lf 11879686313) (lf 108862791794726) (lf 11879686313) (lf 11879686313)) (lf 5973385241) (lf 3359007) (lf 9371900844932887904296))) (node (node (node (lf 113811198713999) (lf 9298077847537477845046) (lf 113811198713999) (lf 113811198713999)) (lf 8523341855) (lf 136904835670185) (lf 3285391)) (node (node (lf 30239724216359) (lf 93467615510536) (lf 30239724216359) (lf 30239724216359)) (lf 8560262142083443753096) (lf 2056437) (lf 9297870665461944008728)) (node (node (lf 130303739125925) (lf 134151425392676) (lf 130303739125925) (lf 130303739125925)) (lf 5436465225) (lf 139104664527037) (lf 7527091322972686172188)) (node (node (lf 1396180759832100919) (lf 107763548586026) (lf 1396180759832100919) (lf 1396180759832100919)) (lf 8255135819) (lf 3326251) (lf 7822338316140471222316))))) (node (node (node (node (node (lf 1138821) (lf 9298113870836938735660) (lf 1138821) (lf 1138821)) (node (lf 135802505322663) (lf 130853293113386) (lf 135802505322663) (lf 135802505322663)) (lf 138003676356811) (lf 3424567)) (node (node (lf 7600842263877932630150) (lf 9371909859828724056118) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 12819292335) (lf 1117024664621220008) (lf 3482023)) (node (node (lf 96218610196615) (lf 111059801817096) (lf 96218610196615) (lf 96218610196615)) (lf 1486246156383649867) (lf 1675407239156768852) (lf 7527055291976643887128)) (node (node (lf 1062946280693907620) (lf 129753513033766) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 5436416017) (lf 1139544861982818492) (lf 7822320292945868685340))) (node (node (node (lf 13356032135) (lf 6863008549512073887796) (lf 13356032135) (lf 13356032135)) (node (lf 16711622837) (lf 9224443987032766529578) (lf 16711622837) (lf 16711622837)) (lf 14832853205) (lf 3162439)) (node (node (lf 117659959279768) (lf 8043735289215570313288) (lf 117659959279768) (lf 117659959279768)) (lf 46734412161093) (lf 13429734148749316948012) (lf 3359103)) (node (node (lf 97318121824421) (lf 108861181181966) (lf 97318121824421) (lf 97318121824421)) (lf 7315497035) (lf 17114800375) (lf 7896107267041817853976)) (node (node (lf 97318524477583) (lf 135253084520516) (lf 97318524477583) (lf 97318524477583)) (lf 1744981) (lf 3514795) (lf 9372080982320913285148))) (node (node (node (lf 110512261177481) (lf 7896125296833490157620) (lf 110512261177481) (lf 110512261177481)) (node (lf 4094124077) (lf 129755928952906) (lf 4094124077) (lf 4094124077)) (lf 8523603999) (lf 3277139)) (node (node (lf 119859250970780) (lf 9298122896727891165262) (lf 119859250970780) (lf 119859250970780)) (lf 113812943986823) (lf 13503521126143666798638) (lf 8043537100045640073232)) (node (node (lf 8560118005452542083208) (lf 107761669537806) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 44535523139655) (lf 1121531563521933496) (lf 9298122867041077215256)) (node (node (lf 8781505959233624260750) (lf 130852890460196) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 14564384967) (lf 3375385) (lf 6863008542915004121128))) (node (node (node (lf 147337511141392) (lf 9372080995515052818484) (lf 147337511141392) (lf 147337511141392)) (node (lf 12684992669) (lf 9224281871739832057924) (lf 12684992669) (lf 12684992669)) (lf 1777873) (lf 3228003)) (node (node (lf 160531650773029) (lf 8559928836122088685576) (lf 160531650773029) (lf 160531650773029)) (lf 128107668906183) (lf 132507192107217) (lf 8043735258429244735504)) (node (node (lf 3288703019) (lf 8560199055398266290190) (lf 3288703019) (lf 3288703019)) (lf 131405532717255) (lf 16980598971) (lf 6715425576528734748700)) (node (node (lf 16174686353) (lf 134151559610406) (lf 16174686353) (lf 16174686353)) (lf 16711885015) (lf 3326245) (lf 6862999537914772619308)))) (node (node (node (node (lf 13221568645) (lf 9371909854331165917228) (lf 13221568645) (lf 13221568645)) (node (lf 3825655849) (lf 7453367404769078444074) (lf 3825655849) (lf 3825655849)) (lf 1126021967399051466) (lf 3350935)) (node (node (lf 1140973577) (lf 7822320309438543102010) (lf 1140973577) (lf 1140973577)) (lf 17114325167) (lf 7315742763) (lf 3277175)) (node (node (lf 100067236446375) (lf 134149546344456) (lf 100067236446375) (lf 100067236446375)) (lf 113813212455051) (lf 16712114357) (lf 7527082313574408159256)) (node (node (lf 1433647) (lf 1392682) (lf 1433647) (lf 1433647)) (lf 14027448465) (lf 14093884496544365527102) (lf 7822338307344378200092))) (node (node (node (lf 40134926016521) (lf 7822239241346715402292) (lf 40134926016521) (lf 40134926016521)) (node (lf 1531963) (lf 129755526299716) (lf 1531963) (lf 1531963)) (lf 14832804045) (lf 3293511)) (node (node (lf 153937533927449) (lf 9371909869724328706120) (lf 153937533927449) (lf 153937533927449)) (lf 112713432342661) (lf 132507057627309) (lf 3473791)) (node (node (lf 97318121824393) (lf 6125057700878335901710) (lf 97318121824393) (lf 97318121824393)) (lf 130306155323595) (lf 17114783927) (lf 7896125281440327368728)) (node (node (lf 131403384971431) (lf 137452510462026) (lf 131403384971431) (lf 131403384971431)) (lf 12544308438262711230532) (lf 3293449) (lf 7822338308443889827870))) (node (node (node (lf 7379454317793297612932) (lf 7822347327737772490804) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 4094074909) (lf 137452510462026) (lf 4094074909) (lf 4094074909)) (lf 14967038159) (lf 3539285)) (node (node (lf 14832607389) (lf 9371909876321398472788) (lf 14832607389) (lf 14832607389)) (lf 117661570228358) (lf 132507191861423) (lf 7895981161854204739600)) (node (node (lf 32438747504683) (lf 129751902421006) (lf 32438747504683) (lf 32438747504683)) (lf 43435743043599) (lf 2056315) (lf 9372080980121890029592)) (node (node (lf 3288719377) (lf 93469628776486) (lf 3288719377) (lf 3288719377)) (lf 16577716439) (lf 3490073) (lf 8043681228427855724584))) (node (node (node (lf 43433863553039) (lf 7822320307239519846454) (lf 43433863553039) (lf 43433863553039)) (node (lf 4228341815) (lf 8781695125257353756746) (lf 4228341815) (lf 4228341815)) (lf 62129453998121) (lf 3211625)) (node (node (lf 95119098552453) (lf 90169080578056) (lf 95119098552453) (lf 95119098552453)) (lf 128107668906181) (lf 132507057856721) (lf 7379400274593406222360)) (node (node (lf 4094009387) (lf 9076870019049658892302) (lf 4094009387) (lf 4094009387)) (lf 131405532717199) (lf 68727732084845) (lf 7822230220953321111580)) (node (node (lf 134702591025317) (lf 8781532975879558823974) (lf 134702591025317) (lf 134702591025317)) (lf 14564368537) (lf 3260711) (lf 9371756731943835041836)))) (node (node (node (node (lf 1122439) (lf 8043591159733843034158) (lf 1122439) (lf 1122439)) (node (lf 3825639449) (lf 9002902914162754109482) (lf 3825639449) (lf 3825639449)) (lf 8389369947) (lf 3473729)) (node (node (lf 114361021636750) (lf 7896161328929044070458) (lf 114361021636750) (lf 114361021636750)) (lf 1564861) (lf 8255266891) (lf 3244411)) (node (node (lf 1384489) (lf 8781541966586139164680) (lf 1384489) (lf 1384489)) (lf 119860459298954) (lf 136905641074869) (lf 7527091320773662916632)) (node (node (lf 61026049810471) (lf 1622086) (lf 61026049810471) (lf 61026049810471)) (lf 16174948553) (lf 1148555360443547838) (lf 9371864809538799108124))) (node (node (node (lf 1188989886728962057) (lf 7379535397975390371892) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 16845873339) (lf 111063962566726) (lf 16845873339) (lf 16845873339)) (lf 14832738461) (lf 3244363)) (node (node (lf 14564139161) (lf 8043735291414593568844) (lf 14564139161) (lf 14564139161)) (lf 116561924366468) (lf 131957301805228) (lf 7526956208386795044880)) (node (node (lf 128104447402121) (lf 8560027918612425900046) (lf 128104447402121) (lf 128104447402121)) (lf 130306155323589) (lf 66528440393833) (lf 7896134288639582126104)) (node (node (lf 105015105872015) (lf 137454926381166) (lf 105015105872015) (lf 105015105872015)) (lf 134155184308437) (lf 3293453) (lf 9371900839435329765406))) (node (node (node (lf 11476787339) (lf 8043735278220454035508) (lf 11476787339) (lf 11476787339)) (node (lf 8389107741) (lf 137454523727976) (lf 8389107741) (lf 8389107741)) (lf 14966972575) (lf 3408225)) (node (node (lf 1302671) (lf 9298140915524447191126) (lf 1302671) (lf 1302671)) (lf 57729259986953) (lf 131957436039342) (lf 8043591143241168617488)) (node (node (lf 102816082665643) (lf 137448483930126) (lf 102816082665643) (lf 102816082665643)) (lf 61028197523471) (lf 69827243630651) (lf 8043537106642709839900)) (node (node (lf 11879702697) (lf 8781415882289246978086) (lf 11879702697) (lf 11879702697)) (lf 5973401685) (lf 3440925) (lf 8043699242826365239336))) (node (node (node (lf 1216014783430770703) (lf 7822338321638029361206) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 8523341879) (lf 136905372803273) (lf 3244397)) (node (node (lf 98967322140804) (lf 91268592222216) (lf 98967322140804) (lf 98967322140804)) (lf 8560226109437932765320) (lf 1085498367650955440) (lf 9297861658262689251352)) (node (node (lf 97318390292645) (lf 107763145932836) (lf 97318390292645) (lf 97318390292645)) (lf 8191291231262545068174) (lf 139105067245805) (lf 9371756723147742019612)) (node (node (lf 65424767508519) (lf 9224281855247157641254) (lf 65424767508519) (lf 65424767508519)) (lf 1794139) (lf 3195179) (lf 7822320301741961707564)))) (node (node (node (node (lf 11208351879) (lf 9298113871936450363438) (lf 11208351879) (lf 11208351879)) (node (lf 12416639129) (lf 8781559999676346351658) (lf 12416639129) (lf 12416639129)) (lf 6241820701) (lf 3178821)) (node (node (lf 14429905049) (lf 8043744288718243676218) (lf 14429905049) (lf 14429905049)) (lf 1548465) (lf 1941613) (lf 3416479)) (node (node (lf 57727112241189) (lf 9224434961141814099976) (lf 57727112241189) (lf 57727112241189)) (lf 59928551710789) (lf 69826975031351) (lf 9297978751853001097240)) (node (node (lf 91277957943850287122137102) (lf 1949806) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 712789) (lf 3252619) (lf 9371900838335818137628))) (node (node (node (lf 110510650499205) (lf 8043681235024925491252) (lf 110510650499205) (lf 110510650499205)) (node (lf 16845856939) (lf 134153707094086) (lf 16845856939) (lf 16845856939)) (lf 6376054863) (lf 3490125)) (node (node (lf 12550660235) (lf 9371909871923351961676) (lf 12550660235) (lf 12550660235)) (lf 179225630408775) (lf 62129856929871) (lf 7895918111459421437968)) (node (node (lf 128104447385737) (lf 7305658328797149446158) (lf 128104447385737) (lf 128104447385737)) (lf 1062970472298815690) (lf 136905775456441) (lf 8043735262827291246616)) (node (node (lf 7010555477762724118670) (lf 107763145932836) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 7986683991) (lf 3244303) (lf 7527055300772736909352))) (node (node (node (lf 13624500363) (lf 9298122882434240004148) (lf 13624500363) (lf 13624500363)) (node (lf 16980091067) (lf 134156391448686) (lf 16980091067) (lf 16980091067)) (lf 1827033) (lf 3514795)) (node (node (lf 14966579343) (lf 6051171642093026263048) (lf 14966579343) (lf 14966579343)) (lf 119310502125765) (lf 62129856913489) (lf 9298059812248247402512)) (node (node (lf 95669055742090) (lf 9224254820455253835790) (lf 95669055742090) (lf 95669055742090)) (lf 131405666967755) (lf 13946306040904549089338) (lf 7822194192156302082076)) (node (node (lf 11879686289) (lf 111061815083046) (lf 11879686289) (lf 11879686289)) (lf 5973286937) (lf 3490079) (lf 8043744278822639026216))) (node (node (node (lf 113810124955787) (lf 9298086854736732602422) (lf 113810124955787) (lf 113810124955787)) (lf 12819325111) (lf 136355549880520) (lf 3309935)) (node (node (lf 161631296618535) (lf 8707628889501600137224) (lf 161631296618535) (lf 161631296618535)) (lf 1663051) (lf 2056439) (lf 7822176175558769311768)) (node (node (lf 130304812884139) (lf 1359910) (lf 130304812884139) (lf 130304812884139)) (lf 7583965263) (lf 139104127525053) (lf 7822239228152575868956)) (node (node (lf 11437512784544570728486) (lf 108863060230186) (lf 11437512784544570728486) (lf 11437512784544570728486)) (lf 12765696389844770185290) (lf 3359023) (lf 7896125292435443646508))))) (node (node (node (node (node (lf 1138823) (lf 9371900847131911159852) (lf 1138823) (lf 1138823)) (node (lf 16577388711) (lf 134151828045866) (lf 16577388711) (lf 16577388711)) (lf 14967070923) (lf 3522871)) (node (node (lf 7600842271574581174410) (lf 9298140897932261146678) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 12819292319) (lf 7449976939) (lf 3178869)) (node (node (lf 100616656707719) (lf 127552476479496) (lf 100616656707719) (lf 100616656707719)) (lf 1486246157188956235) (lf 1675405039931916340) (lf 7895990173451506008088)) (node (node (lf 1062952877965025450) (lf 130853024677926) (lf 1062952877965025450) (lf 1062952877965025450)) (lf 14027448525) (lf 2089087) (lf 7896107269240841109532))) (node (node (node (lf 1122313) (lf 7379517383576880857140) (lf 1122313) (lf 1122313)) (node (lf 12416524441) (lf 108864805060676) (lf 12416524441) (lf 12416524441)) (lf 14832853197) (lf 3211591)) (node (node (lf 117659959230598) (lf 9298113886230101524552) (lf 117659959230598) (lf 117659959230598)) (lf 178125984563269) (lf 13429788191944845393964) (lf 3383707)) (node (node (lf 101716168335525) (lf 127552879132686) (lf 101716168335525) (lf 101716168335525)) (lf 7315497029) (lf 16712130775) (lf 9298059816646293913624)) (node (node (lf 131403519221927) (lf 137452107808836) (lf 131403519221927) (lf 131403519221927)) (lf 5973385285) (lf 3547567) (lf 7822203200455068467230))) (node (node (node (lf 110512261243017) (lf 8043699249423435006004) (lf 110512261243017) (lf 110512261243017)) (node (lf 4094124061) (lf 130855440597066) (lf 4094124061) (lf 4094124061)) (lf 14967070935) (lf 3293523)) (node (node (lf 119859250954378) (lf 9372081009808703979598) (lf 119859250954378) (lf 119859250954378)) (lf 117661570236615) (lf 13503584176538449985582) (lf 8855193839290336739344)) (node (node (lf 8560118009301034123400) (lf 108861181181966) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 44535523139599) (lf 1121531563521802424) (lf 9371909843336049639448)) (node (node (lf 1450033) (lf 134151425392676) (lf 1450033) (lf 1450033)) (lf 16577667287) (lf 3408153) (lf 7896026211044618059816))) (node (node (node (lf 147339658756112) (lf 7822257256844736544822) (lf 147339658756112) (lf 147339658756112)) (node (lf 16980091053) (lf 8560199086184591867974) (lf 16980091053) (lf 16980091053)) (lf 122060556402896) (lf 3260771)) (node (node (lf 160532187643941) (lf 8781289765007005958152) (lf 160532187643941) (lf 160532187643941)) (lf 119310502125705) (lf 132507192107185) (lf 9298113855443775946768)) (node (node (lf 59926672416811) (lf 9076707889463073259534) (lf 59926672416811) (lf 59926672416811)) (lf 113813078204559) (lf 17114816699) (lf 6862999529118679597084)) (node (node (lf 1482805) (lf 137450094542886) (lf 1482805) (lf 1482805)) (lf 14564384921) (lf 3162407) (lf 7822230229749414133804)))) (node (node (node (node (lf 13221798021) (lf 9298140892434703007788) (lf 13221798021) (lf 13221798021)) (node (lf 3825655833) (lf 9224254835848416624682) (lf 3825655833) (lf 3825655833)) (lf 1810525) (lf 3375425)) (node (node (lf 10035389090457605750792) (lf 7896107285733515526202) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 17114325151) (lf 8255299691) (lf 3449251)) (node (node (lf 95668787273862) (lf 135249057988616) (lf 95668787273862) (lf 95668787273862)) (lf 119860593524939) (lf 16980549845) (lf 7896017195049270280216)) (node (node (lf 26941189349415) (lf 130853293113386) (lf 26941189349415) (lf 26941189349415)) (lf 14027432137) (lf 14093884494345342271550) (lf 7896125283639350624284))) (node (node (node (lf 40134926082057) (lf 7896026217641687826484) (lf 40134926082057) (lf 40134926082057)) (node (lf 1414197357364871227) (lf 130855037943876) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 16980353237) (lf 3342663)) (node (node (lf 1261056277933662216) (lf 9371927884122838220872) (lf 1261056277933662216) (lf 1261056277933662216)) (lf 116561924391109) (lf 139104127393965) (lf 3506559)) (node (node (lf 128104984289447) (lf 90169483231246) (lf 128104984289447) (lf 128104984289447)) (lf 121509793849541) (lf 16577650871) (lf 8043699234030272217112)) (node (node (lf 105015105904783) (lf 135255500439656) (lf 105015105904783) (lf 105015105904783)) (lf 134704738771141) (lf 3326217) (lf 7896125284738862252062))) (node (node (node (lf 7379454317793767399558) (lf 7896134304032744914996) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8389107765) (lf 129757942218856) (lf 8389107765) (lf 8389107765)) (lf 17114587351) (lf 3359067)) (node (node (lf 14765490333) (lf 9298140914424935563348) (lf 14765490333) (lf 14765490333)) (lf 1646665) (lf 140203773255855) (lf 8855211853688846254096)) (node (node (lf 1342130966160048171) (lf 130851414065166) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 61029271330891) (lf 69827377979483) (lf 7895918118056491204636)) (node (node (lf 3288703017) (lf 7231889380094826070054) (lf 3288703017) (lf 3288703017)) (lf 16577650887) (lf 3522841) (lf 7600977385056530694184))) (node (node (node (lf 1215997190170869775) (lf 7896107283534492270646) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 4228341807) (lf 9224416983027188301898) (lf 4228341807) (lf 4228341807)) (lf 1621361844068098120) (lf 3309929)) (node (node (lf 99517145063557) (lf 91268592222216) (lf 99517145063557) (lf 99517145063557)) (lf 128106595131529) (lf 132507057856689) (lf 7526974227183351070744)) (node (node (lf 59927477723179) (lf 9224480000436622770190) (lf 59927477723179) (lf 59927477723179)) (lf 131406606491847) (lf 14020088513050675216444) (lf 7896017197248293535772)) (node (node (lf 134702859460773) (lf 9224263840848648126502) (lf 134702859460773) (lf 134702859460773)) (lf 16711885001) (lf 3309863) (lf 7822239236948668891180)))) (node (node (node (node (lf 11208302727) (lf 7822338317239982850094) (lf 11208302727) (lf 11208302727)) (node (lf 8120639513) (lf 9076689890457726533674) (lf 8120639513) (lf 8120639513)) (lf 6241869853) (lf 3506497)) (node (node (lf 936845489248256136) (lf 8043735281518988918842) (lf 936845489248256136) (lf 936845489248256136)) (lf 1564857) (lf 8255266859) (lf 3277179)) (node (node (lf 26940786663461) (lf 8707773004689676255240) (lf 26940786663461) (lf 26940786663461)) (lf 119860593516682) (lf 139104664330421) (lf 7600878297068635340824)) (node (node (lf 61027123585067) (lf 1654858) (lf 61027123585067) (lf 61027123585067)) (lf 14027399313) (lf 1148555359906676926) (lf 7896161312436369653788))) (node (node (node (lf 92918464454791) (lf 7896044232040197341236) (lf 92918464454791) (lf 92918464454791)) (node (lf 12819325099) (lf 127556637229126) (lf 12819325099) (lf 12819325099)) (lf 16980353181) (lf 3293515)) (node (node (lf 119309428007049) (lf 9298113888429124780108) (lf 119309428007049) (lf 119309428007049)) (lf 1630279) (lf 138554371571884) (lf 7822104113566684741648)) (node (node (lf 97318121808009) (lf 6272640660667535507470) (lf 97318121808009) (lf 97318121808009)) (lf 130306960629957) (lf 136905775554793) (lf 9298086838244058185752)) (node (node (lf 131404458746023) (lf 91270471270436) (lf 131404458746023) (lf 131404458746023)) (lf 134154915848388) (lf 3326221) (lf 7379472340983537303592))) (node (node (node (lf 13624270987) (lf 9298113875234985246772) (lf 13624270987) (lf 13624270987)) (node (lf 12685107381) (lf 130857722298476) (lf 12685107381) (lf 12685107381)) (lf 17114587295) (lf 3440993)) (node (node (lf 1564831) (lf 9372081014206750490710) (lf 1564831) (lf 1564831)) (lf 44535120437257) (lf 139654017433774) (lf 9371756716550672252944)) (node (node (lf 96218878664843) (lf 7305793436785970806798) (lf 96218878664843) (lf 96218878664843)) (lf 100949364644900102929465414) (lf 69827243499579) (lf 6715389547731715719196)) (node (node (lf 11879702673) (lf 9224137740059081523238) (lf 11879702673) (lf 11879702673)) (lf 5973401625) (lf 3473693) (lf 7896161319033439420456))) (node (node (node (lf 113809185431691) (lf 7896125297933001785398) (lf 113809185431691) (lf 113809185431691)) (lf 4228243487) (lf 136905372803241) (lf 3211631)) (node (node (lf 98967590576260) (lf 7453232278088559411208) (lf 98967590576260) (lf 98967590576260)) (lf 8560262138234951729288) (lf 1085497268139327664) (lf 6641539518842936737816)) (node (node (lf 130304007577771) (lf 129753378816036) (lf 130304007577771) (lf 130304007577771)) (lf 8781650092566125297806) (lf 139105067180253) (lf 6863008536317934354460)) (node (node (lf 65425170161703) (lf 8781713119864653971494) (lf 65425170161703) (lf 65425170161703)) (lf 6241869899) (lf 3244331) (lf 7896107278036934131756)))) (node (node (node (node (lf 13355835527) (lf 9371900848231422787630) (lf 13355835527) (lf 13355835527)) (node (lf 16711622839) (lf 9224281857446180896810) (lf 16711622839) (lf 16711622839)) (lf 8389369933) (lf 3195205)) (node (node (lf 14429905055) (lf 9371909862027747311674) (lf 14429905055) (lf 14429905055)) (lf 1515697) (lf 62129722466349) (lf 3441021)) (node (node (lf 31338833174537) (lf 9224443968341068857352) (lf 31338833174537) (lf 31338833174537)) (lf 5167996997) (lf 1684415537923154006) (lf 7822257240352062128152)) (node (node (lf 97318524510375) (lf 1998964) (lf 97318524510375) (lf 97318524510375)) (lf 745557) (lf 3318163) (lf 9298122869240100470812))) (node (node (node (lf 92919001325701) (lf 9298059832039456702516) (lf 92919001325701) (lf 92919001325701)) (node (lf 1126004373065261226) (lf 135253218738246) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 8523604055) (lf 3539277)) (node (node (lf 14698373279) (lf 9298140910026889052236) (lf 14698373279) (lf 14698373279)) (lf 179226167279687) (lf 69826572574799) (lf 6862945479326081286160)) (node (node (lf 128105521160329) (lf 7453232281387094294542) (lf 128105521160329) (lf 128105521160329)) (lf 1062970472097464516) (lf 136905641238745) (lf 9298113859841822457880)) (node (node (lf 8781442908838841073806) (lf 108862657576996) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 7986733143) (lf 3293455) (lf 7379508369780556333096))) (node (node (node (lf 5167620113) (lf 9371909858729212428340) (lf 5167620113) (lf 5167620113)) (node (lf 12685058221) (lf 135255903092846) (lf 12685058221) (lf 12685058221)) (lf 1827025) (lf 3539297)) (node (node (lf 12819095695) (lf 78074452492296) (lf 12819095695) (lf 12819095695)) (lf 128106595147973) (lf 13577312605488510795824) (lf 7822338300747308433424)) (node (node (lf 102266125508746) (lf 8560181040999756775438) (lf 102266125508746) (lf 102266125508746)) (lf 114912858300559) (lf 17114833147) (lf 7895981168451274506268)) (node (node (lf 16174686381) (lf 127554489745446) (lf 16174686381) (lf 16174686381)) (lf 8120901657) (lf 3178789) (lf 9371909852132142661672))) (node (node (node (lf 113811198828687) (lf 9298113876334496874550) (lf 113811198828687) (lf 113811198828687)) (lf 12819325103) (lf 136355549880488) (lf 3342703)) (node (node (lf 161631833489447) (lf 8781415865796572561416) (lf 161631833489447) (lf 161631833489447)) (lf 50033081294923) (lf 16779231476) (lf 7822194189957278826520)) (node (node (lf 130304007577765) (lf 107763280150566) (lf 130304007577765) (lf 130304007577765)) (lf 5436448841) (lf 1139548161054703804) (lf 7896026204447548293148)) (node (node (lf 12416639143) (lf 111062083518506) (lf 12416639143) (lf 12416639143)) (lf 138003542139083) (lf 3391797) (lf 8043699245025388494892))))) (node (node (node (node (node (lf 9262121092) (lf 8043744281021662281772) (lf 9262121092) (lf 9262121092)) (node (lf 1515577) (lf 135251339690026) (lf 1515577) (lf 1515577)) (lf 16846151899) (lf 3359035)) (node (node (lf 7600842271574581174406) (lf 9371927874227233570870) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 17114325175) (lf 8255283307) (lf 3211639)) (node (node (lf 100617059360903) (lf 129751499767816) (lf 100617059360903) (lf 100617059360903)) (lf 1486246157188972619) (lf 16980582645) (lf 8043564126041450856472)) (node (node (lf 1062952877763674276) (lf 134151559610406) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 14027448521) (lf 69827243729007) (lf 9298059818845317169180))) (node (node (node (lf 22541666230281) (lf 7527091336166825705524) (lf 22541666230281) (lf 22541666230281)) (node (lf 16711622825) (lf 111063828348996) (lf 16711622825) (lf 16711622825)) (lf 16980353243) (lf 3227975)) (node (node (lf 117659959279750) (lf 9371900862525073948744) (lf 117659959279750) (lf 117659959279750)) (lf 178126521434181) (lf 139104396091597) (lf 3408255)) (node (node (lf 92919941079177) (lf 129751902421006) (lf 92919941079177) (lf 92919941079177)) (lf 100344827939109294114947140) (lf 16712130743) (lf 9371846792941266337816)) (node (node (lf 105015105904807) (lf 135253218738246) (lf 105015105904807) (lf 105015105904807)) (lf 6241820741) (lf 3178761) (lf 7527082316872943042590))) (node (node (node (lf 6198790635083801870468) (lf 9298077846437966217268) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8389107771) (lf 134153975529546) (lf 8389107771) (lf 8389107771)) (lf 14967070927) (lf 3391829)) (node (node (lf 119859250970762) (lf 8043744303011894837332) (lf 119859250970762) (lf 119859250970762)) (lf 113263121064070) (lf 140203907735759) (lf 9297915697060171284496)) (node (node (lf 8560118009301034107016) (lf 111060204470286) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 61028331806791) (lf 1121531562716496056) (lf 9298140881439586730008)) (node (node (lf 3288719405) (lf 137449960325156) (lf 3288719405) (lf 3288719405)) (lf 135804653068487) (lf 3424537) (lf 7822320299542938452008))) (node (node (node (lf 147339658756124) (lf 7896044233139708969014) (lf 147339658756124) (lf 147339658756124)) (node (lf 16980091037) (lf 8781695123058330501190) (lf 16980091037) (lf 16980091037)) (lf 2900074) (lf 3309923)) (node (node (lf 160532187676709) (lf 9076437670186895654920) (lf 160532187676709) (lf 160532187676709)) (lf 128106595147913) (lf 132507192074449) (lf 9371900831738748370960)) (node (node (lf 3020251173) (lf 8781695092272004923406) (lf 3020251173) (lf 3020251173)) (lf 131406606491851) (lf 1144052860663316666) (lf 7379508363183486566428)) (node (node (lf 1387141674337476644) (lf 7305793449980110340134) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 14564368585) (lf 3211559) (lf 7896017206044386557996)))) (node (node (node (node (lf 107763146489989) (lf 9371927868729675431980) (lf 107763146489989) (lf 107763146489989)) (node (lf 8120639543) (lf 8560181056392919564330) (lf 8120639543) (lf 8120639543)) (lf 6241869909) (lf 3408193)) (node (node (lf 96766755192968) (lf 7822338323837052616762) (lf 96766755192968) (lf 96766755192968)) (lf 499769) (lf 7449960523) (lf 3187075)) (node (node (lf 100066833784966) (lf 137448081276936) (lf 100066833784966) (lf 100066833784966)) (lf 981897982156300426) (lf 16980549813) (lf 9371756720948718764056)) (node (node (lf 34637770743847) (lf 134151828045866) (lf 34637770743847) (lf 34637770743847)) (lf 16174948557) (lf 140204578824415) (lf 8043699236229295472668))) (node (node (node (lf 1188972293469110281) (lf 9297978767246163886132) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 12685107371) (lf 134153572876356) (lf 12685107371) (lf 12685107371)) (lf 14832803997) (lf 3162443)) (node (node (lf 1261056277933662216) (lf 9372081006510169096264) (lf 1261056277933662216) (lf 1261056277933662216)) (lf 112163609419908) (lf 138554573168844) (lf 3539327)) (node (node (lf 101716168335497) (lf 7231862345302922264590) (lf 101716168335497) (lf 101716168335497)) (lf 130305886871749) (lf 1144050661371592886) (lf 9298077831044803428376)) (node (node (lf 131404458746027) (lf 137454523727976) (lf 131404458746027) (lf 131404458746027)) (lf 134705007206597) (lf 3178765) (lf 9298077834343338311710))) (node (node (node (lf 7379454317793767399556) (lf 9371873829932193398836) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 4094009373) (lf 130857453863016) (lf 4094009373) (lf 4094009373)) (lf 14967038111) (lf 3318163)) (node (node (lf 1302559) (lf 9371927890719907987540) (lf 1302559) (lf 1302559)) (lf 57729259987013) (lf 139654084813006) (lf 7379508356586416799760)) (node (node (lf 1342130966965354539) (lf 134149948997646) (lf 1342130966965354539) (lf 1342130966965354539)) (lf 61028197556239) (lf 69827377979451) (lf 7822176177757792567324)) (node (node (lf 7583703081) (lf 7305676356389798494246) (lf 7583703081) (lf 7583703081)) (lf 1108007568621101254) (lf 3375389) (lf 7822338313941447966760))) (node (node (node (lf 1216014782356914191) (lf 8043681236124437119030) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 8523341883) (lf 9224444004624952574026) (lf 8523341883) (lf 8523341883)) (lf 1621357445551554600) (lf 3359083)) (node (node (lf 98967590600869) (lf 1114120) (lf 98967590600869) (lf 98967590600869)) (lf 128107668906121) (lf 1085498367919587504) (lf 7822122132363240767512)) (node (node (lf 7315234859) (lf 93469494558756) (lf 7315234859) (lf 7315234859)) (lf 131405532684431) (lf 14020088513050138345532) (lf 8043591149838238384156)) (node (node (lf 134153036562613) (lf 8707773021182350671910) (lf 134153036562613) (lf 134153036562613)) (lf 14564270233) (lf 3326247) (lf 7896026213243641315372)))) (node (node (node (node (lf 13355786375) (lf 7896161322331974303790) (lf 13355786375) (lf 13355786375)) (node (lf 12416639157) (lf 9224263843047671382058) (lf 12416639157) (lf 12416639157)) (lf 6241820749) (lf 3522881)) (node (node (lf 114361021636744) (lf 9298113878533520130106) (lf 114361021636744) (lf 114361021636744)) (lf 1564849) (lf 7181262891) (lf 3375485)) (node (node (lf 31338833174565) (lf 8781559980984648679432) (lf 31338833174565) (lf 31338833174565)) (lf 1679437) (lf 1135043461982617780) (lf 7822239225953552613400)) (node (node (lf 61026049810447) (lf 1900648) (lf 61026049810447) (lf 61026049810447)) (lf 16174948497) (lf 1148553160883421374) (lf 8043735265026314502172))) (node (node (node (lf 84122371432581) (lf 7822320306140008218676) (lf 84122371432581) (lf 84122371432581)) (node (lf 138001528610987) (lf 129755660517446) (lf 138001528610987) (lf 138001528610987)) (lf 6376087639) (lf 3342667)) (node (node (lf 118759605084296) (lf 9371900864724097204300) (lf 118759605084296) (lf 118759605084296)) (lf 47834058006599) (lf 1135039063399170220) (lf 7379400270195359711248)) (node (node (lf 101716168319113) (lf 91268994875406) (lf 101716168319113) (lf 101716168319113)) (lf 990906280989769924) (lf 136905775554777) (lf 9371873814539030609944)) (node (node (lf 131403384938639) (lf 7231871364596804927524) (lf 131403384938639) (lf 131403384938639)) (lf 134155184283844) (lf 3162383) (lf 7822194198753371848744))) (node (node (node (lf 1400971) (lf 9371900851529957670964) (lf 1400971) (lf 1400971)) (node (lf 12685107373) (lf 135255768875116) (lf 12685107373) (lf 12685107373)) (lf 1585318752055656528) (lf 3473761)) (node (node (lf 1826975) (lf 9372081016405773746266) (lf 1826975) (lf 1826975)) (lf 57729259970569) (lf 1974385) (lf 7379517363785671557136)) (node (node (lf 837765199746654346) (lf 8781532962685419290638) (lf 837765199746654346) (lf 837765199746654346)) (lf 100949364644900102929432590) (lf 67627146502203) (lf 7379472334386467536924)) (node (node (lf 16174686383) (lf 107763280150566) (lf 16174686383) (lf 16174686383)) (lf 5973385289) (lf 3490077) (lf 8043735271623384268840))) (node (node (node (lf 113810124972175) (lf 8043699250522946633782) (lf 113810124972175) (lf 113810124972175)) (lf 8523341871) (lf 132506789159081) (lf 3244399)) (node (node (lf 1368103) (lf 8781397851398063046664) (lf 1368103) (lf 1368103)) (lf 8560262142083443769480) (lf 2023669) (lf 7822131139562495524888)) (node (node (lf 103915460059301) (lf 130852890460196) (lf 103915460059301) (lf 103915460059301)) (lf 8781650092566125265038) (lf 139105067180221) (lf 7379517370382741323804)) (node (node (lf 11437512784544570728486) (lf 9224443984833743274022) (lf 11437512784544570728486) (lf 11437512784544570728486)) (lf 6376087627) (lf 3309867) (lf 8043681230626878980140)))) (node (node (node (node (lf 1368199) (lf 9298122879135705120814) (lf 1368199) (lf 1368199)) (node (lf 12416622761) (lf 9224416965435002257450) (lf 12416622761) (lf 12416622761)) (lf 6241755165) (lf 3293509)) (node (node (lf 100066162573446) (lf 9371927876426256826426) (lf 100066162573446) (lf 100066162573446)) (lf 104466222612656) (lf 13429788193594314408012) (lf 3506557)) (node (node (lf 57727112241161) (lf 1163278) (lf 57727112241161) (lf 57727112241161)) (lf 59929625469003) (lf 1684412239320891446) (lf 8043618169236979400728)) (node (node (lf 97318524510351) (lf 2015350) (lf 97318524510351) (lf 97318524510351)) (lf 745559) (lf 3350935) (lf 9371909845535072895004))) (node (node (node (lf 110512261111941) (lf 9371846808334429126708) (lf 110512261111941) (lf 110512261111941)) (node (lf 1548349) (lf 137452242026566) (lf 1548349) (lf 1548349)) (lf 8523604047) (lf 3359055)) (node (node (lf 102265185861770) (lf 9371927886321861476428) (lf 102265185861770) (lf 102265185861770)) (lf 179226167328839) (lf 62129856700463) (lf 7379454313390888255504)) (node (node (lf 8560118009301034123428) (lf 9224119712466432475150) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1062970472298815684) (lf 136905641238713) (lf 9371900836136794882072)) (node (node (lf 8781505959783715651726) (lf 127554355527716) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 7986667591) (lf 3326223) (lf 7527082322370501181480))) (node (node (node (lf 5167751185) (lf 9298140896832749518900) (lf 5167751185) (lf 5167751185)) (node (lf 12685058205) (lf 137454926381166) (lf 12685058205) (lf 12685058205)) (lf 1810649) (lf 3162467)) (node (node (lf 1351717) (lf 7231763262812585050120) (lf 1351717) (lf 1351717)) (lf 110514274869385) (lf 13577312605488242360368) (lf 8043699229632225706000)) (node (node (lf 102266259726474) (lf 8781541969884674048014) (lf 102266259726474) (lf 102266259726474)) (lf 131405666967751) (lf 140204713140443) (lf 8043555121041219354652)) (node (node (lf 11879653521) (lf 129753513033766) (lf 11879653521) (lf 11879653521)) (lf 14564384981) (lf 3195173) (lf 9371927866530652176424))) (node (node (node (lf 6420178585566483398790) (lf 9371900852629469298742) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 12819325087) (lf 131957033337000) (lf 3375473)) (node (node (lf 161631833538599) (lf 107761266884616) (lf 161631833538599) (lf 161631833538599)) (lf 58829979623499) (lf 2007157) (lf 7895981166252251250712)) (node (node (lf 130304812884133) (lf 111061815083046) (lf 130304812884133) (lf 130304812884133)) (lf 5436448785) (lf 1139548161054572732) (lf 9297978754052024352796)) (node (node (lf 135802102669479) (lf 127554758180906) (lf 135802102669479) (lf 135802102669479)) (lf 14832853195) (lf 3424565) (lf 7896161321232462676012))))))
set_option maxRecDepth 524288 in
private def p18901 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a4600682b28d1f0c0c1a082ca8d1b0efc233863513b20ee401082cb0d130d04337468586820c0a341c00d01e919ce18182cd062e0aba337c3230605128625084d50cd70fcc59b465b86960afa32ac6810ca9193e1398aca8c17014456a45db8cb6176a2dac60b0b6916b630585ac8b67193c2d945ab8c9e16aa320c6830c81192634686488c071a3430146098d36182224cc6a509311936352864c8ccf1a24339465d8d2219aa2d4c6910b51195e3478684893319bc24c44678cce119a22bc65d08ad195632b84568ca7195422b46518ca6115a30ac65108ad0a4630a8290898b161c24684c48d0f12345104663888e2b62330c00d05610f7612683dc8cbf00245864659892e0c12312c05b0629185e26b85f58682134a2f3c29108ae196430b4117822e295452689c102362a7c23386610d22179c3128191129603f40f88a8f06820dbc5a18b31146d045e08b84670cc61a242fa814d02a205940b685dd966a147e0fa81f30c19045e28f816908ce1984331865f0d221a2434785e70bea17740a7811701f303e4071411782d2063c0c680fd022e039c120860d852208b4303860c8a3f06440c589bf138624b45b8851f03e200640698b3f14ea027c1f2844b06de0f3a28fc4670cc21a44343851f0a6613e44e24b75868229d25b9c60d05212dc61dc83bf16da26f230cc2910c32185a5b7c0d301012db61b7801d059512862b385690942135c2684b3b86de29d2547ca9f0316064453a894a944312442428a2094eb014459d467789260efc1fc8a8e8387119c53a8676837b06f414b81c296d70c6c1524b69891e0c0a2fdc6a50bf52d9e15d8a810bbd2bd657a80e296cb197c2334b1d80a62c725b1c05b02bd2d861f98a9696bf007c0534b5d8352006c0884aff95fe0aea5adcafd05492bce0698af296b30b3c345c3a9054d16fe30585be8b7b193c2de46798cf21a2a34ac6790d292d5e00a800696ab02f40534b5382262a7a5a8ca810be52bd62338af50bb92d3e3138b4d8d1219da5a5c68f0bba038a542c3bf1509166e24685870b352d262c3855a968f186c1544693862e12ba2cdc55b0b361a4a5a2c48d15092d0e00c8b3e968318ac15f4b3f81a6029a332c66508cd2cf60058aa495432a8407e4b3b8032034c0444b3982c212c233ac6910ce92cde1a08306966b2a8407f46698cd2119a599c66108cd2cc61dc82be9527125c5494a83859e0a92027c46715060aea026c04f00020132597c26301992cb622f825f019919ee0ed809285eb123c26183030c6a19ea179c2f308c60bd256cc38515b12cae1c6842508c92ca61ca80928a2b1454593c42d0afd2c96129856e9617002c5854b2387c2112c590c38708c92c7e00c807e8b830f5405543dd883214042b84215842a0f7422b85c101552c760d4815e9637002c16f82ae96331084129857101921a7c2ebc65b0bad2c5e0578b158b8a0322589c055000d184614880ad0c22171e34685c68c0b184414845a58b4a1812300c6a50c01172e32d85ca8ba301542e845c18b8e1a3432a45a18b4217022ecc6a50bb101d603a80069623016c0034b0f8d221a1a586c12701e52c2e17682ae96132a0c2334a9988ce2a6418145d18036001a2e2c5d10d361712340c5a10d012c1e09d80f0960b00840034b0380b2001a580c2bd15ff0a9c57eca890c451a6634d869895f717e407e461f8c9e187a2e6c5a50b992be60288a8695ef0a9430dc4670c362bd6347865e95e701440634af181a6030254ac31d15292bbe07d80310bca169e34785a695db00841654aeb80a2001a574c4750a91191e22b864707552b9e22b858d0bfa1942351c6a30d4a1a5a572c25915c709ec14f4ae187ce0eca569c387088e2b6c569846506122b7e1f382b295bb0e4c27a4adb884610941594ad986120dca307c60f052129de2338a7702992b5e26c84c295a70e1c569846495ab001402c82c906e52b26564829095a70b6c1b94ad18586001a567c5fd0b9d19662d2865c83cf09ac0f346478ca61a6c32345a38b46196422b4acd88b60dca31dc65b0c752b2e104851b05221634564c60d0bfb1a9435141e78482082414881e70bfa1a6c3074ac787da151a562c4790a912b0e0f485d30bff1a342ff4ac1836a164426a4abf8046001a549c3031526053a2dcc5b90d2218c254fc467153e03ea55ec0731577189c2ddc6890b752ae621e858c8c0f1a943034ab78d361742309c4df05221a043418612956b1a24349463f8d4a18fa559c5f10ce31a3c338462b8c9e18aa558c19102a1039607d80e50bf32a6c2f2459f8b3e17e2557c5f9054a167c3104a8b95160aea2f7c59f0bdd2ab62f782bf0b3e18b2555c6910b712aa60058006952f2a5c23346338d1218ca2f1c59f0bc52a9e54d85f0954b004c00346458c9e1912321c6790c852a8e16e847a9543119c54fc5e70d22198254ec32f095d2a6e34785dc8b5f1a3c2d7459d8b3a0c1254cca750c652a5e3338635060d2a56182862f8c5e0a92549c5f70c6b193c31a459d8c6a119c2ce8666952300740034a8f860e2a3615f8a8b950218c2317c62f15131a3c30d45998be616642f380fa950f00640034a8588ce0afc541c66115031a443124a7f88ce29dc0a84a7d8d1217d22cdc59b14f7198c2334a7988ce29de2fa8a758d12198a539c6910bcd073e1c081cf08d6137a538c101027d) (ReplayFast.packedGroup 6 0x119c53d8675161e18d453e8667060a0c0c0a6815107e605940b6822b041612f428f8520831f0ee423384c10c6a0084347414f831a152c07c8117031e25da08bc18d02d22ccc2338a7b16ca2c3c31a8a7d0cce2a6c0a6814f04560c8c18284a507e615a42b3858514420634233863506460c0c53d866702d2128c1bd830507ea0d0453e814f045605340c981910c3e045c07c83b9077e2c3430a82cb14c1063608b80f9031a26e44db831b08ce29ec31a8a7d063d063608b80f902d206342338a7b0c6a29f4333814d03e60c6c4eb418d82d2126c34689eb08d20c6c0e48195029a06345b24195863617dc2f8861f0c6a2a6c33882a9054a065418141c9863605a40a78a930bee17c430f8635153619c415482a5032b0c1407184a3074a0e9c1bc81cf07ee19520c6c26d15362a2433880e701c60a942518241042207241c08612822f03e42a5897b022e06340ca818f0983064c233863506060d242338a7b0c6a29f4181830502a20d3c1f9822b15e624c2250c59f0299127e16c82c6832b064c2a58b3308ce29ec33a863514fa199c0a8822b031e0c0c1828341069e0fcc10584d90042065424ec2dd058d082e24f84c10ad216142b3419595e624ca0c7c19314f629f40a6816d02ca0544599867514e612740ca8a9f01fe08b41058b9c831b25dc08bc54b02d22ccc2338a7b16ca2a0431a8a7d0cce2a6c0a6814f031606440c9818f031a128425f85dd022e11a42c482bd057e0de419184a3094a137c123867f0c0e08b22c4c58912bd17760b48b65153612fc2508a7b14fa05340c981910316119c31a83bf12be045c2c4c91316160c5c5ba8302897f046407144a18042119c31a811705ba1a24163411782d229ec53e814d0326045a1ddcb0906310d5e0cb814c868b002c158431f86060c141a0834f07e61a944954195832a1624260431986920afa17ec349057107ce18184bf094503e62a5835709420bf407c8b3308ce0c64539816502da07cc5998a81063e008400c8013126224bc5b888da863f29ec53e81910bba2ac20f9c635077e0eec1de80211392006418d8ba512620c141a2819107ea07cc07f431981f2119c53d863514fa199c0a6861703220c6c00c892e81f312e40b48b3308ce29ec5b2863514fa199c54d814f029a185c115818b03220c7c18d83190c2a008433580f9167d18561df83bb077a008430a44a186ae2e542a582fd13ce12844de816d02ca008449649bd93ce12840008b8f08ce29ec16e863514fa199c15783170c2d12861df802113790bf61ab89b50942008417e44a1877e00844ec435789420d5c53c4b3b8bb60a4253cc16f13ce29e453b819103160efc5998a81170d29e64f38a770316064453c89c912622dd45d24a798322062c2338a7b0c6a29f4333861706362cec4974357972a12845cf816d02ca29e41ab89e70a9624b64de8b3314f62a045398a7d057e0d041a5892d031603fc28f8150973f2e542508a7906ae279c5c74b3f95022c3c59f82be971f2ccc53d8a8114fa05340c58191137a2e1e15f8341125b29d44964a7985ba2e1a1abc9e707720efc1dd83bd14f205bc1ab4955832203fa1abc62f08ce29ec31a866706ad07ce0fa81f30bcd0d5e25c814f029a185c1158191063e0c641ab89308cd72554579866b14e9279e0b484670c6a29ec53e866713cd288607c85208c2b25541abc6150c7e0d5c18383f315e5279e19186168c5f0b7416444a1894218bc17e89b48c1b2c2415e42fd82d20bf45998a7b16ca2a045878a7d1536053c0a6818b13ce0d0430684d493cf2e9415f89e685fb2e8c0b4846714f6191453e8667173e0d04510831705fa2e3c1564ba3859a2ccc54082bd13b112863178b9509422e8a5d2c31b15312e8e5d18b87858e0d045c34ba3859a0b744db8b6b8c362daa250c1691666119c53d8b65161e18d453e86671536053c0a6822b03161284306c5850a421474107826d0a96039c0718241039218325d0c3e30a892e7e31a866e973b1824307462f972a0efc1dd83bd13b20ee416482cb059a0b741a0846714f62d94317863514fa2a6c0b483070606053c0a680e701c60fd418c824104da072410885e68c5f18bc4db4b958972126c5ca868c9737047c54f4b9994f6064453e814c972f046454f4b958972045e24d85190a96045a5c9c2a9073a0c125c8c19102991a6e34d858a971f0e8c1d04b8d85a60af2282c5330a092a361a58a8d06052e2e0698b1e970b08cc5c24b8983d604940794b8786462a625c2c239053d2e0e21a826701992e062c784ce96ff06945bec12302192dee1918b79811601925bbc16916692dc616882bc966f0e2459b4b3f868214842c284d495b32b644b846858d0a0b1a59bc1e109e92cd609080e295b305a453d8a7d029a062c5b28a9b003e2b62586c31b05520e641824ad9821a044c07149c194fa2a6c4e04ad58b6617da565c1b70219185e0a683030946062c30b4a8f84ca160a526c111021e062c089814d154e038a510c14d0946062c26b84d293c706dc53a462f863618bc18149c58b3e27060718981829a044c0c5810c8d1b260c4c0868d13c11a6e2d186ac8d1b1a3453d8a7d08ce18d45998b0f0cba1a6c4ec83230cb20c0c1f98341069624dc352ca7515e6062c11581508d37008427c832306060d0416382cd0d3614cc4f1469b8a3a11b42c284d7099d)) (q (ReplayFast.packedGroup 6 0x181c2794add95ba181c27a4c9d8046313c16583e105f1326e0eb8c071896313a565c01b159532661b58310992f0f8c2a045a78b4e00c264ac01f04020442649c0150012049c3428ad916fe03cc0da80470d112ca60938009002a17dc07986850097043c14182170d11011e00a8009008e08840794047808e2ca40254c9185f20b22643cc8719220d3c1a98a32992329141a58a38991f0e2c04b4c8d800203b40864c8382e6320a631c155033a054c6314c8b82ba057c0bb81731913069c14f4c87929a25141a4894682ab04a4001800501e205542fb4c858252088c10e8c3b987603ca641c1770252054c2fb810b000209ec0798217053d318e094815b02ba30f407781a7042e318a640c389180e056c0b9817909e931fe145828116c531f61f683e90cc131ee14589e68b07160c2b34c79801a016c62a80f501e2057412a8c5a98ef0a1c2c94c7580b631bc61b4c73899e13540eb84f498e3111423283e107be1982591cb23089619841ef846498df00341598313137a0f9c2238423164131b661b862518d70b1c1658b2b888a2caa634c391012d319e18e82a498cb05e425a4c6384aa0a7a2b6cb9d0ad931860c5815a98bf0014000815d02b603c462cc0f518aa095462c4c5d8476031262dcbc702b6316613e81d3053d315e21980cc885f10bc0664c5581ea087c0784c53801204dc0784c5185ae0a92627c023058d3136045803098970e4c2794c498012049c6204c47803606dc0884c45946a0b445144c4388561192620c0f104ba03ca61fc3cd014930f609480f1187700040874c3980460b2a601c17705360a4c0ac815d0006014c07a80f1038209840948c02986f016c188433d870a0dd219cc33d08c20ce261ac4510b2930ce2d686208b6f169c2db4c3185a20a924f3c45113cd30be112809e982f014c0d4801b182e2c72616c265053d30ae0af825702b530a6086800502b5309e0d5815a984b04cc5584b2b87c22caa611c34f060d308602b823b018d307e0d58b86982b008c60a49c98a4e272260ec425066d30560868c1502bd306e19682db08c9306602d802316c6305e0868c1582b609ec609c219181d30460af8c0f02b502ee0d58c1104fe02ec0ad801f022204340fe8c0e982306ac02b815e981f076412b829e981b04a424041f383e6179228ac00d04c2129c28a82b2981712c42598261181310c42bf4c078712132c0eb84f2980b0b3c23782bb0cdb18ac3364c03896a30062588bff871e13ca5fec44b08c92cde26884d5166e04322d8c065006216a42d84bd7812e02440ea8bd68a5314a41fb4bfb87c6151a562c2271589183e13582090c1d2fe6245814c97ef0cbc1884bf584ca12b42c04bf383c6025a5adc3e107de02922c1c4f90b052b560108b5a8b8b171405544df82de137c56a814c97e30fc42a44bef85d612025f6c4e117d60a2c2674beb89c2134a5f4c4e109652f9e0ba815a97cb086414f4b5196a20aea5f1c31706820c4213cc2790b152f862fe858a8bab08ec0ae45a18b4217525efc3f90b392f7608f80fa97b700340784b6f80a22dba0e1c1c315ad2f660b784a097af014c0ad4bd5838613125e9c023021d2e4e5c984a497a311ac0714bcf8226062c5584bcd8316053a5e5c01115d52f262de85e0978f016c0ae4bc586962a2a5e1c46f0cba2cca5e0c3410a392efe01182c8938301e44e0404b802a0024093804a8d0b002434245d9803a0b1a2e7c5cf0bb2034228ec021058d12962c3851c8417082c2524bbd8cae2d925dccbb909612eee08d80fa9773058418b84a0976f0ea45ca44a1892e12825dac11b01c617e62fc80fa89431284181404f859e013a5d9c5330a392ec62468466975f12440a64bad8c560aea5d5c3a907412ea600b82c8974f0c7454c4ba381a601fa5cfc03b012d2e7634c8650972b186c1534b938cf219925c7c00d000d2e1e02b823b02bd2dd6184840a96b70f341654b53892e2a6257dcafb01c52cfe599865d08e12c3e04e8086961b0d242478a8b95160c0a53bc19314ed05960b3816495b3049c5584ac9862e2a62558c01502192a4e0b38af494430b3c5104a7995fa0aea510cb5b057527ae1678af693cf13342cb49c9843a151a4e0c1d5012526f600682ae936f098c0c2498783ae13c24bbc023022106f60de81bf0046074c087495f808a089405b42c587ce0f7c162493389b2082c2514931859a11fa497c089010224b60ea809692570efc15f4913877e0c6246dc00901e91a961a483028b6b16d431b468f87ca02da339c1910ce51a3614d829d03dd1a2612e81d1053d1a1609380f08cff14cc238467396a619ca33ec38f09e919ce078816114ed19c61d489868cd70774278465584ba06121c0ca7b08ce18cc31583808bd719e42f54617813e0f941e7461586960c0a309c3bf0579181e1c482c68bef04a408645dd9592162a2c4c21f0289147e09c81eb01e5137e0b780648943128431b44c18b3e19f21a2c2ed068911a61af849e87ef08742a243f586be0b841634381869619cc15d437b85ba0aba18fc2cd0d0909b61138544841719c45b241f3953612fa0e7ca7b08ce18cc30f8b9283930b3416341958262063e0fe810e831b0e2427840f995b203e2096c1a5025a04320b6c5bd0bed059653d89c116c9053e00f810c822f008c31740f9829e063408b854b01f225dc0c9818f1666) (ReplayFast.packedGroup 6 0x14c6af4d8985ae04846264d8780be00c2694c1331a51361609d800901e50b2e02a8365003a0b2a6abc01d1aad130e2618930963b138423d45738ae612c2498ca8114e60aec49880fa950706a458e814302b608dc0988c0e942f0b3c50b862b0c3e2a0a679cc49024e1a140b98cf29b0705e42ea4d818252043a278c38f09e133ce679829e96db1204278c1e109e12b3e34c857094d32b3c2c64a178bc217b45b64a11942229a42488a16942312542468a10938f17bc5b649c3938612344e349e593ca12344f045878ae612ba2acc5870ab1297e247849314bd35fe0bd8d7d845e05722f5c5eb0a41140e29985029af7125c2478a029af3138423f4931822624c22cbc28d0b2d35de2bc85169ad312346b444c389ae130a021c04309c235826bac18b17d5275609480f093a7275424689d29ae705e46134a1d884e12ba50dca1d091a286a6b8c35906c2119419883ff062535be19883ff1a0935b64c4849312fd35ae0b0818b17693286171853d08f50b2e1638ca105950e9e2e686ae874b0e9c1d285e69ad3199433c852099ff06ac60a4ca186ca33fc650430f87fe0c3a56ccc4915b2049c342810f01e60744141821f053d012e2fb812901e6012c0784d67871a32726b2c21f0d11358e218833e9ac30dbc0db84d29abf06a460a4d278516133461a4ab383fa349a333c32502e2199a237c65d08dd128e55984a295af121456b4d5d82d205326a9c4891aa50c7e30f8635063e0a926adc3c71ab30db41654d3f891e119a5ddc40906252db608d8bba961f122c4fe404396da0dbc0db8c471596010c69f8b0e80872db41b781b7188e2b2c5878043058d0f061e082e50591355e1b28c6c96570c541888309189e2cac61c4d5587820b226a9c48513e135462d985e09357121c4d54d4f86822cc26a6c205133d352e1028a4c9a93098c0ae4d4783ba13d2326c5cd0d410fee34b864d07f5263e1d4898e9a8b2af415d4d4388120c5253cc2d114f13186167862d0c422a0e15d8be315052eee0718c61177535060888219021934fe0ef89be9a7b049c5654d3b9a7629542488a009a7712142458a0294f329e461849bf821a044410c8146936b26fc08f89b49a7312144c14bd185a20aea333c46714f62d9430f866715362f44152437188b211841b84bd197a2128a69bc3df076134d61dc8c389a670b341a08c4e9a63000405243bb891e0eea684c61b1a11238e16788e29a5f06940854d2d892219a2695c27b04fa25da5b5c48905a22daa5fec315198e2ff2617c01f03fa30bc0874d29802a043a693c12f021d349624284669a470d7c27184d29a4308140874d1f83aa02522cac28b0b29238e16888e29a3b251c24b89409a3706ac0864c6b86c60c5463583109a33008417183c30591345e24b8306815302a40194d15854e2bf43094d13823212fc07d8c6182c23182688c3411959343e00b82e7059116761e683b780420b221dac3b708be0ed218dc31b1a1e0e742ce4d0f89120c6c5a34cff96560c52339c4970ce5070e24281c2972712345c94933890a24ca5d2c4891749011e09380468c1f09043074c5b80b6316a60dc2d91835305660a897698df31bc18840f9891203e267dc38519fd339e1388ce6995708646554cbd865e32f22e0c2130b8133ce0d3810c97af33545eb4c19983225da288c51119f5335e1138cf28287006c66b414182860a740a04c5f82f2317a60bcc17188d2fe60b78bf89a1b06ac26a4303892e0c0a592c42116492ba61138ae899fb007c67e4d0b84c6315a667c053199d330e1468cc2958b0fb45624bf184522fc2294c3e30a512fce1cb8bf28bab015c2ea4bf588622fd24afc3ef12bd065600f81949a130b5c1534c89821e044409281231911341e078800302b9341602d83129a07138423e4d0183da03ba67fc387055d33f6102811094e30a6414d8a7099f709841118cf98afe117c2a44cf7884e15fa67ac1d1037533ce1f48ae892cf096c2b1857e92bb25744b3834912c533c621085708c9319241d54cef82f205624f3c9e70acd29de2488a7699db1384675855d095d2f562468bd499d713842684ce986d60c52673c20d03f514862c3852099cb14d423d420b890e082a671c4f70b25279e27d89e684f3110c13c4ce18b2e13ec2ca4cdf803e043a4bccca708c906260e8818892e725e41d4897299bb059c0714c9199963242306c2cf0c19336e1108cd987d602da66bc1a9021933560ed809699a70eb41d7846499a30cbc1894ccf8362057a666c205188d332e16483870595332613281d10301331e1898385062933161c484f28a2b12cc28a84b497530b7c5d44af180062bc2661c4550b2506b62488466833f06b40cf829e99830b6c1584cbf890a2d9265ecbf7088e0c4a2c1c293046e31fc2c14cbb85ba11fa65cc12908fd32de0b880e28df7062c26246c18d8200a437d45f98356134a2b5c1190bf212fa105c56b0415173e2e780c8996b02ac2e386049383086c087425d8716270205ac12f016a013210fc21f042e043a043c25d04c212d2042c085000a021a659c05101a632c65798caf817e10a40664cad85ce005c163418788fa088c28581ee8307060c14d81869957085c07946a5891e1a92654c013014d329e1f383df0591329622c846106e9328e0bf817d053d328602a836506212c8e1608b23137a10ac3304c9f9896))) (q (q (ReplayFast.packedGroup 6 0x25403c81df029d31ae1ac8c6a9bd337a402a8cd306ba2fda727c3a916012ef66e18111043e3812282cbbd0a09376e0068dda9c9b0ac4672838f19a5392e692835316810ba616482c705d22c6a724c5ab08cd09665788af304b203326f8c4931be10d7e1b6835e80f30e2c03c4e4798820612722c497091223ea721c10f01e6043408380f0966f06d459b82870221353e09281ff0215308e04f83c5016d2d3e53a8d4f16852b365a782be95930d2c56482b28c1f118c5664609891e308a116c2410c1e182411643ef87de0fac231845f05620cda720c20d015538fe13e8c0e95c709545714b1584962c542e04e3d888e0e142324e3b82e60a7c140828b02bd304e1f685449637112c6ca43df8016343c1a28b1b195a0f7c215844b05d2119213dc27b01ea304c0794e3985260a6c0dd4e3786960aea68fc0c70182096462b4b5186ae0d4c5a84c31864a30c203cc0791a3d2cfe2998b3e9bf7059c6eb4d6586c631b25d7c193175d041e0838d6498b3015c0bc8ddf02ba31640ad44718a3a2bb416d8dfa842b36345c340338066085423845838b0636fa71acc551b1a056a5b3c2d316ce2cd26b5c5d51ad62e1a719c08b0646137a591cc4f177e0e145914e31810e03d25f2c4b3096a15e45f24e2f96b632422adcb1f0ab60222716cc9504020a246d84afd96e22bf46184e2b864a2d1a69fc05702ba056c5f1c235045e38a25d2c34b17492eb61a48bad1a7d1a06315861f05762f8c152406b8b522a04169806b0575172634085c89c53067414f4e2781f601ae035803097cb07845f245c588361712712c0131605155612085550bb9388e014820d07b602b2710c02105ba12743178d1908960d646698465065a0ab270fc28b0b2533262578cc909652e866ed8aa3197600041138ba10c5d387613d8c0e9c37096c14f4e19844e0a7a678c25319e1385e21f8e1586f2168a592c421173a2c92709c1e108ee312a1ebc3d70546191a239c473158d384617582b09c1f0a8c4d2469b88721a6a55bc5cd015514f629e84648b8b171406448b3956e03223c7c8b31c1e1e2c207878e9c1f104420b87969167106c20f84151165335610680ac97e7118c22f8cd5067e2fcc2584af195e22be2706c38d08c9382e1c88cd48adb104c21c854d0ad919261ee84190a02192434e4e09842602ba703c4130ae1381612a827d053d380e0068023021a2f4c6d780f11acb0a0c6b24e0180ae33fa6ffc4e1099d37f65fb8cd115a637726dfcd43170e102411d89e685870b0c1c382f68b0b2c24309455b871636fa0a8c55b02a216140c584d496430fb459049dd81a6027a4dac9b5023204844ee4dfb879211926fcc8ff059e2402476c11b11d9311662285cf85a60b5c5124245848a173a3f1c245049e092c3f147d58faa105c3e8435f86be11924bac16f12e937de2e380ac8baf0a442eb80c89beb034c05f4de787aa19426a4c213162d02ee0d580bb02be056c0868c95185e303a693c01901a602822cac0191bcd00fe10283cd007d04be1178d48807f30e45df802302222f4c003803f025e324423c84fb1a4e14ba097c45b07da13ec29784cd0b2904ae095812f053d0ba61c282e9055d37ce1ef83ce9be30fe454b42ff8cb6188c3148a811512190c59982a905fe2eaa6f7caad01f531ae1948c6b1bdb000c1884c6b85b20ca41574ad1865e00140008bf715a20aba213c32f05660ab4001800105ba0b6c16c8cbd18d633442328427095e12d40ee8c4a99d30154674460584e6181244ac8cd119e153c44a4deb801a03c44de84ab08fd37a602a8cbc81b7014406d892e951b0efc5464de781a62d0c10dc0a1043602da6a8cd5116f137961978bf700060aba008c00b002101260028048960f00245834c9980aa32626f1c22b0b35378626584b29bbf05e4078466f891219ba6eec32f055d376e16e82b097b30c8c0c88bd89bb304a40854dd7892e05321abc49106ad2ed60c88bb49bab08141e74dd3805a1ad26e8c19101f512860c98349094130fe0108c3e962707640a2401180222c4a6e7c42b076530b60068daf01ea048c6164dcd98fa151a6e5cdc302220a2414f4dc9859e2c026e3c00d1b5e303c07a43f787da0fda6e2c111002a051a6e1c10f03a604426e0c12b03462ac26dfc1df012d36f6130857e9b77004c04f4339870a0cdc19c8431096136e62dd8a7a9b6f07640c04397886a03320f1c39703c504d60b9813501e126de0ec89b695c7085c5714b7d83462df261dc129187536d60da8c948947128c0a64db3840a337a072c11901c936360d78d8c92f325e41bb4db1803e027a6d7c00d01e536b602d8c8a930f0e2426589869b57000c0ad4da980b6056a6d3c02118d5352602b8d49017d19c6338897c9853048c6144211848208425b9c01b021116962d286ae842308445b941e383c6024a614c173033a30a26d2c28303ae0a7a6d1c3ed0a812e061b68b809b4300841e180b7013d367e25984af1b3b09945934d9b88460f7c6ccc44508c90c1618e83049b2f112c1ba4d9585620abc1ef8c428c0f0b84303847a9b270d946a14d91998e10cc19f464f887a193a679c01519e535c602c8d7089bf122c26f4a8380a62a0a56cc01515b1011e14e80469567004c5594bbb80b22eea6a1c0591a8535fe02b8d7e9b1f00745894c81990213426c6c1a1053d362e0f08adc9abf) (ReplayFast.packedGroup 6 0x5140e58039006a19ec62383d9194606e403a84d4839712ac3c781e1028a009425c81cb095607840a280250972126c1bf4049800601220a2c145028e2efc6238ca3036a1354088860f000a0c4a1bfc45706fe092c2aa80c9087a29a21bfc37f094e12a4385437f8a0e152c02e86d4812b078427a84ab055a13cc25c849b08160bec64c80590622301c04a83d9028a05fc65180250cf609a4066842103960dfc22b85250a8215f42aac501049635243a545418a9601741be85070a021b6a292c541094d141e1be857e88af115c42d882d0e1a094c1068b1688af14041258d490e850dfe104837f081b1db43c6879d03ee1e121bfc43d0a961634353869906fe129c1ee876886ff0df41bf86b684131e4c3c487730f4607de1518648839710840e5878b0f2a1e6c292854a839710840e588c910a21ce41298d48839710341258d490e7e1ad439083830a95025624d80f7022200540a3809502fe328c06682690842115c05e81cb03ee10d428388c883ef07dc10485550afb15f42bfc83f0d9e0dfc2a5457d85460df4193854b0c7a1c3c41885cd1c81155642e88351072153c70742098a0e21420fbc55503ee1e5402e86e083ef0f7434b86010a021df410481f68a03140458c45558a0e140458c81f88a0f1494283854b887a2b9a0e5c421094e152c44788b711621b744398841102a091c0e5454b8a821da40fc878c8a83094c25487310e561c4c38186b30e16072e0e5864e8953094c58c80c90a02174c2a08826894f211c39788b9162a1e42210c4a70842106420d87908843129c3c584211169129e20b841d083e1e6222bc457094e163435386a90d5a1a6430185db0b4612a42a5855506fa0dfc36b8ce70d71155606887af07ba1e9a2a5c5250f56339c439452586fa0dfc36c44a981a212a2288c72f06fa1c92254c6f90dea0f7437b44a7887a110c3d686bb00ba1d3222bc4a9094e141c1be84568a0f1e6c02e86e6894f1c9c4558789162a20fa22bc4a70c7a115c2e688891c821d2a254c7311176212458a8792894f0a8c19344578c7a18ec2e6869f07ba1c3c4188e230da910fe1b38c7287b3078409f43d7887e115a133c3d91c11090e47888ed11d508a61be841707ad08461f882290a8d079e113814511b604fa013c0271ba61b62013c02b004e1c82070c68d01dd02e605c80a280c3079c27d81e70a32144427b85250a46149c5f88211094e12a412184f301c20a6412d82670a920f441f483ed055a018421ac99d049f0ea44c841f983f210b43c986ed049e1de20fcc78903f21dda216c2a31321104621e8ae704de09cc3ba406189720184206885080c312e4030877b0f2a1e6c0fcc209072e09cc354860303f1018625c842d086a018420844358e421cfc394871d06fa10f420f826f15cd018625c8061116e093c439442d8ffe0184458440d90821dac4158857106e107c13983d5887a0f4e1be8ae681c3090c27984b9042212a45f885110a3215fc67b840d08be10b421a8ae90a92081c07083d30dfe1bf41cc870087a70f4c405875d0fce201c3f78273049610e42c688b30d4d0f4e1ea83d30fd6093c3f043d387a61d6c1cc875e87a70f5412583d308231fb41278804874f0e9c1cb43d387aa1712127c397074e3902070c211094e12a467b857f081a10b421a824f01c201843a9875107321d3a1cbc2731571038610884a7095233dc2bf840d085a10d412780ef072e0f4c03080e10492073425c841112e61dec3278794882334c415943d380c21dbc3b683990ed50e5e03087a10f360e643cf424f849e22ec45f8399116d093e10384b9049e1fe43fe83990ff5093e2088397049e141c421882710821c2c30283d30a83171c7204507849e141c43a82730bad141e3278877073221ca208c1cd0fa21f4c1cc87ce872f1da43c687790492193a121c29b053a33e2108c4f5053615f20f3c1e70a0e150a0f3c29d0532081c1148223044e087427a84f3094e12a425c85071b46150422f83d107c60fa42bf89670a9615742b0839703ce08444308857045b0e6442e4211845a0844443887f0732220a116c7df0fb20e643ee4211839a084444c889f07322272108c26b0459079e32981e70486092421e8411039a193c108886907322192108c26f17c20842208c5550b161ab43578619038e1a6c3848411082e1f5a384c7d3081e1f3a34dc5a31c2e0df43e68c070f75155613782730f85090e21e869b0b161ab412187c10f7e10441be85a28487073421e869b0b161abc30c82430e1200b42aa469b84de09cc4114555887a162c6fb86a883cf15540e681e710b2210c41a843908220df413782430bcd15563e287d10faa1f6c139837d0d35079e12481cd01c2079c433888104de10e42aa41e784e6079c44d8891087210441be85e68ca7194c4368839111a1f240e680e103cd194e21e8653104a20cc3de8273048607342ee46538ca61f1c1cc87ca8ca709240e686530732193c43546538c9e21ba1cbc7f1072e1e3c3aa87610fc6194c37f87b9005a2c5a329c43d0eae0df43ac86530dfa1edc2e3802d015d1fc6407880b073220123b0c7f30fea0e643fb475986fa105c3ac83990fe11d6621e82731ca51d5e3fc83990ff91d563aa87590eae1d843c7875d04e60df421e8e538a362b9a728c00d00950c663188a810631053e1948464810f15e4043851680f3)) (q (ReplayFast.packedGroup 6 0x102c20c857108760adc1bc82fb0d2e18fc1aa40938a360e5a02ec4b501ee12e426a805d00f60e6404940af907e02b43934093812602bc128824d0fd102be406824910bd024e1e8809310421d1c46b880d10be09dc0e382131969024e1e8849b083215c434b86990bfa17ec057883b102621843f48277038e10f4328819b070601a404986d2815f02b4383874904ee10f42c5854f0e3e2b9428086f080530784279845b09ea13e403a8bbf096a13fc25c849b015e040408284d500f6033409f802910021cec4668853119e2064109843d04ee071c30c85dd0d4222546788ae50f2d04fe09f88030492215209fc251049a1f92014c0290e7e04fc39e402983c213d427f849b028a20144688857103a381c10981c70d42186413a80290f65051609f880310aa206c1098277038e0a442e585c0827f10dc0f084f509fe13cc25c849b0a9a381c34b85fd04f2162c13b80290f49033646487ff10a2232c39c8817118e09441098277038e10e42a685dc80f7116c22f8b7480530784142829f047e13d427984d5096a13fc1e8845f093601ec0a3868317e60cdc17d8309019a06e421e814503d204fc39d88a300521b8a0f4c8a50e7a00a4372407b88be07a41b5807b15520cda0f4c02507a2198c30782fb03c603340a281b991a2233c37384370826381c34c88a7070619420a2c43d037204fc400873b028a20620dcc8030e7a206c0a2c21304ee071c308413f882615341fd8e06819b215441b885710a61b441c1856c815f078402e80a38206029204ac2b706f20d5203ac1e1099231dc02ec0cd0222000407a4049844e017201ac227009200d41e8805d95d213dc2a34049844e11cc27b8ac4806b078427a84ab093613cc1138061006a13fc024850909f213dc2a38bfb08be116c1088b2f00ea108402e8855108220dc428876b04a615c41be869f0b4610f421d8857098e212a02ec1e109ea12ac279849b133e025402e873f0e7a1c8437787390e521c742a7843d06fa2c9202ec1e109ea12ac21082ad09e6126c05180af116a23443cc88c904de146c21e887d048a01740fc87b10dca135403b8092815f090410985710d3a171c2e088cb1142153c4d789a505ae02ba051c4210f0222644478893112e222c125843d0ae20df434c8de6812b131c661822d0816030a03ac509044e387471f80cd01be303c134827f050213dc2a3845f17f613fc25c80a3027e2cbc2108075012a1cfc390873907aa1ca209fc85510821ea441b8857083a110c1e940a3844e387460782811c7e13fc28c854717f6117c1f48b2f0842033406f80a3027e025442888570a3620aa09fc73f0e72146c38b40a38ef61e5428d879a812b084c125813e809300d427f81e109ea12ac24d822700c20e8c15684f909ee08442a38bfb08be116c0248b2f012a303c13f8e1d014504fe56180c8819b371409f4095874607842108095019a05140dc85010e5d06e606683a30842051405684a6828b05140568b15085a22a20a2c5010a221c943a182a3077a191a066c0cd1632218c6618c770145033658c8847107a216c21e8228812b0e8c21081e1081a025463b8209087a03343b487710ece1ba43b2837d048e2b3c6f340cd819a02b43c882290f0d02b610983dd049a02b434e80250bfe051c06f81e8819b0e8c21086ed0dd61bcc1be8b9d07b9025620680950a36082466180a2812b1de43bb877f03ee1d8a024c227006a078427a84f70a8e116c22f8bfb042213e425584f3012a09a4651829f181e04fc0a38263002a03346238111028a301c024822d08160312066c3a303c209a427a8ca3027e2efc22d859309560ab4279811309ae07e426a834103710256113803509ee151c22d845f17f613e4066809483f336940bf8a70819b38740f084f509560e8c15684f30226135c0fc80cd19860a14651829f04c629c426a860b0189033659780c2812b089c01a806103c213d427b854708b6117c5fd821109f212ac27980950b26131c6618281052608b420580cd018508b602c8310812b116c22f81e109ea12ac1d182ad09e6044c26b809503f3102c02c831106820d8c0dcc9a3134e30144d6414583c2024a04ac4b909360514012837f012a0a3c11681f9037108b6116826b08720f74351858c845b0e9c056822c874f0e643a2428f86fe02541d3828f10c207dc456428f84d60f7434b869d0bfa171c2c68267051d0e9e1bf81f911ad00d6113806117e2150c2a48cd70a32117c1f184fb0a46149c597803486ff103c20c841711790a3e21e874084d709ac1be8839073220ea135c54b15ce10e442c41f98396163435485c703f2099c573837d107907e63a183990e8d072e21c843d11a506e61cc88d4812b02544248731015a230204ac095108e22e43978879074e099a04ac095108a1cb4056c2670c9a0f7204ac4390a9a163435386a90d32171c2b783dd051e02b4385403583c213d427984ab08be116c04a8145004a0ab425c849b0f1e00d40dc8c0f04d201d4104840d087a152c2c686a90b8e072c1be877919aa1bb20e5c6eb04ce1d9a0dcc1b9041210340fc84110ed20df43b341b9837201d63c587950f360f543c1403583c213d427984ab08be116c04a8145006a09a4651813f188e024c03a41b9837209ac137887e83732264139886480eb09a46078049018900d60f084f50956117c22d809509e6) (q (ReplayFast.packedGroup 6 0x19da16fc00b002e0b7a2e5c5cb058d0c7e18e831e8b970d046f845b1862e16c22e3c1191541171616985848b832c8c4de40a9814a044c05445b182c22fa22d2c0b917a6062c0f88bd51ad20d0469a45a3877e2dc21fbcd7907ee340a2ccc2dd0b3916362c686128b2f0efc1698b8d0b1b19b433f423f877e08fa2c5c431066d160616884368aff044c6d9457d95022e322b8c2051a5115be2458b988adb0c4c6638d628ab30e146214555978e02f4312407780ee02422a7c95d0a9e29ac1a58a668a9f0d4c1a78a648a9b351c268454b84aa08f22a4caad01f912a622884a88a8f09dc5538b768a2b14541bd45438b6e01c21eac35b07a915061c483931bc9099654e8cd104ca12ca1ebc35d07ad14f64de869104e639441f382f68a6f12cc257826584ca33da277ccc51bca13ba297c45908b60eca10dc21b014d14ae0068c588a5300645b7452580162f2a01cc1df072200e404b452397ea160413086828a3b1a3432a451b98fe338a28cc00b16ad051631783970002051228ac0010c5d127e0ee848287c7118423183b305b20ac41568001070a127a1cbc2dd072d0f1e63583e308ca111422583c717fa325c002849c829f0cb40a741f7986e07dc682451180b207e4284c0591ae20c420fcc331065607e45fe4507884e0cbc6358d9b19a20c3400182c11bb9140615682b3070e37b2278caf900a229d404081d5173d13a60bc868286330c6435244c9970e04bc71444c180b20ffc18a44ad80b2369a254c52b18ed11de23b8d8a88eb0c9423a410588920412253c33106561192251cc731c3e164c26982970cf900d601a88ee88f30cc42394475955e2fe2239c51d15da0f247064457891619a222ac53b027a340a226c123024a0a7a223c1670bc62712164c055065e072c66882b315b637a41d9421d8a52087460982c88887022c2d844418562373c15741d983b2386221fc36b14e910f61df865a8877112c04044398792111c576411b8236064454f443787523452216cbe7053d108e5c180c488430d2c33b441d82d2122c57a441b99ba2f3c6fd4419831637ea20bc5e10bda344a209c27d1c3510461f1839103f10f6e00c808881570f6c055440f808236ea068c44101a1062613284ad0311103601d8395012d0ff61c8809087f70c940b88d51196d0fc60958ab087d70b5c62643e982de0ba21eec57709610f666638313066211921ebc36908c90f561b3846482db05b403843d385b635521e8c22513810f0624a849714c50ef6559829e87570d040c581c280bb0d3c02e43a78bc6271a1ccc48109e211ea1cbcb6d08f50e0e0108da1014d0dfe274847c86df08145af436382522f4a1aac02300160b7e5d482df06aa2c6c163435599f6127a17fc0190ab50bc61d482fe85d3122c25142d582ee38ea151c49317bd0a462e78df881b7117406d428f8a2a1a0a13cc48d0ab109de2458d5c8087006c02142759a7a324a014c475005109ce0058ad884df006c5be4135801204d2135c00915b109a61b785d884cf109471e425388aa165a128c017078109360ce8be6849334b42cf8356848b326c05c4243855e3934672853508ba2db2120c44b089a135211fc3a91b9108de1f580a4845b059c4ba4229880e1192108c27d0d1108364da82428413117c231833683ff077427941fb8a7a13ca0fcc4251b3107de22383fd06b211920f4c3531689028e2ce8ad5079a00841028cfd1a42029c23c82890a5e133405141e7840607fc14f41cb865e2b7c6ee41c7890a12344d841b99aae016c5688c6b19a232f45fb84271aca108c4bc419b846e0a7a0a2c3e91c2104fe0d8805302b6382c041410588ba10fa066c1910b322e4205cc023021902be00f804a815b04ec1768dea81472b541e684fb186a14ba04ac2dd08f6328429c83e91741024e56684c480f70e341f682f080eb05742b38431151d018616e82e880bb065c1ab84c115ad01260b88b7a806b04844cb4029806a01241f183f10052017403081010145018602e822719fa150a02ec1e103cd00a60f084f509e601241f683f107d20f8c1e8845b006a12e424d822700c213fc29b84f903ce12d403a802900ba024c056870d0e461d0c1ee84190d2e1a7c2fe80af180e01ec38280950e8102be70b8732815b078424d84ff012612d41e884b9015a202442d88a9015e13544618101019a103c20d88d301721e72066c37904262adc1eb40af842609241e88c0700f6207c46981cb04ee071c20786190522179c32585cb07560b5413340ad87a2078420c80ad0fce20e4128813f0d2e1a7c2fe8e17109a301c03d881110b2025613b84390a9a162a049c8d510ba02b43a2405d80c2089c01a81e109ea13cc02483e307d20fc41f6853703ce00a422d84f900ea03dc27f83d108be12e424d805d180e04040da829f047e0e640668093020a02bc45788d7118a102c21d82fb012a3902057c419027e02b4057869f109e10ec70a4105906202b44444093853e08fc21e8093020a0514417887b110a084c20580ab05f602562e1863f0129051620c813f015a1a7c70b8828820b21c405688248127146c139820d012616940fd40cd819a0414388872501261a8c09f4105887a041434b813f0e361d1c049840b0d560bec32080950e6904fe20c8570820b10f42fe863f01261c5438c82b706f2102c17d8354819b1d243a580af0e6e) (ReplayFast.packedGroup 6 0xef64c583bd1c0225ea1dec97b1322015c2e9824d1afe30540d383bc8ba7079c2e941c9863a125c2338b530c3e0d040e48c668d430c7415144198cd22a4c2cf8113083101162ce8db3040a011461f469f853e069c64a43e989b20fa220cc4190171079e247848914a904ae0f3812b17a51a7606580c48d3727bc24789f48d330e4419f44f189e227c424689f28d2f2fac70f8dfe8d2705bc53b4689892e125452546418c82286233fc4851c55162e2c584b08abf008c2af8c388ccf199c50d849114dd0b861ac82e1189d19f660c8c6d031619ee1a08bd48cef00845814675892a0592336cc1308f9199e24a8a1a8abf332c2af8c908cc703cc58980f48c9f05e46d58dde8c9303cc4db80f48c8f125c2498a0c8c83124c50f463d892e123c2498a228c63124c52c43f1853e06941f8405d82de01722fec34f1335174e18e8b6515122a6469982a48b63125c5004151868205422b6c497092628222afc45b06e9148e15084348a030cbc6cf4265865e099203cc38b00f113be19485008863312c27743978862148a0c6c32f096901de1c5807680fb037c03e4151892a054204ac095072e063414e854489e3124c24789f6886701f44b8437f89c60cda03ec37f1ad601f44cb40f9891e122448c407d86fe03e40a7807d132a01442fe8b87031608ec667899b0c8e23ba03ec07d06fe03e411d814f132a333c4cd8407891e0f7e1a4839e80fb0dfc2ea8161170e062c07c805100fa0f7c00e800f000d0f7e2b5890080fb0dfc07c823b170e264c0288cad00fa04bc658437f86fe262c326849701f201442fe88ef02322a4a1d8c0d309e10dfe1bf864c873f2ccc54b8a81073e0afa1c3c42b07610dfe4c8831d1316125c0e7431b94e62a6c689430388ce18ac5e842f5922e121448a424397d6174c5f4422785da002c12140f981f2247a0c0c4d705e9046e1a08ad5190d03e632680f9132e046c6b5898a8237125c08d40f98c9a060407c8057170e17540c58227123e058427d899909122e942b5857314622cf44864227970e062c4cc848913262a7c0dd811907be23ba0ddc9910373122418d40f9830219340dd80f9044e12242b981b905e313ec50342279402089c0e8c4970ae506ee0c0864d037603e64a0894b01f213ec4a841bb830219340dd82f1131618f40b480f90be22a6c25f81d1060313ec48642f18c822802113c4fb14ad06ee27d81ba83a332b41a08bd8837728dc4fd80f914790606326814f03a2060427d82b5044e015c11d8b870baa35fc0c581af02c2076416684f9037637fc1788951129e0efc727856b12860bb446e42f189c20d2c6a28649019e18c406383f30abe1a4c180422785e2254468e84f90b0a2ccc1668a73044d0bc61a584f90c9217cc31882f10322125c0a685b106050bc61a582b5140e281421e83bf0c5a0bc42f789f9044e0bb432788f9031615b20c0c14f0c9a07442708181128a13e45c084fb129e02544a183a9004234641fa8465080215d4257831708662d1c68e805718b9060627d864d03a213840c0805704762e1c2ea8d7f035e07644c98b8105c20b8c23284010aea031468584ae83770e1c1b9840708a630820c0c14f0c9a074427080f70cc613e404a898b032206042698bed037506061a086671c720dfc0c084e106722fa2333c4e119d633b42ae8bb88cc719044fd41d183a2247a32dc57314b9074632080f71316015c11d8b870baa35fc0e881c10ca70a24328ccaf018d15ce584843c8377138467a81bb0ae60dfe0e9829d06fe304c6bc464f99d62fac676858f070a0dca326c14f1329192e27d899e8c1f0d3c5b44227856a35e458e8113044e151430780fa8c930d2c5408649059a38da324c2b51af22c7427082270a8a24c4307c60f1ae909b61a9819904d9191e2478b968c8b0b3401841d99af2076458e4641892e18fe0b38b988c0b002c581414f829e25c22d3c11915f504fe00c813e880710242018bba829f2eec0a78409080701540698d1e83e7059c08c81f31ba1053e0c4814f1316247c27d8bbb081201646a183410322100a2b6c1191bdd100e68f899f019e2af449543b78b4e188a0c4c409177608ec5c385d5031236fc1458566828b07dc27c8144829f100c5dd8d43068201642b68b3d0c0a0d840a78c1b07860eda302c9fb1202251408c808b032233745e480708adb10245dd823b170e1754063818901aa36fa201c059080615b40b38a771326369c4cd456d9776102468f856d01aa36fc4c5440388062eec2048d1f06620cac06b84651326247c68c8605132d100e5dd84091a3e03544c58b870baa06246df413f86d604fc64c41f7880607da2b7c11f07d50f1e168868083ef053c0fb41b982d215ba0a2c46308be12b40dc8397078e051231ec19104ed18ee24286688c5f13846648cec8c33002c6fe4611890a199a201c36108061892305c49103262e5a302c1671769180e02981b102b518061698bac8bff125c0908a928bfb002c54345fb833213122f3c16714ed050e0a18b5d0352014c0fe820118210e260118095022e018424e83890006112c67f83748bbb104c2edc4e10961176600f8d4a8baf0b445db4477869e37c2134c02304d2358423b8aca8ba705840c58dd68b9f0d246f844c3803a018215bc3f908ce187c322868b152e0adc5d5426d8cea130a04accbb1546025413645cd8692))))) (q (q (q (ReplayFast.packedGroup 6 0x27fc500818302e20bd219fc4ad00463064636818b0682265c4cc81c313350ba6256802311f2241c48282e912110b9e01a89a0845f3624045854283c7346411786b2809b343c0998d2905ce026c02681e308fd08be23280cb045e0ffc06243099b7201c217ac4d90d990bbe1978427153a14346cf42e998320eac636421b890e121448e403592e200d44c94165840a25420a3c325028d00d60b2821b00690b7e1af84708437125c20c416582ca12b44ca4165806a008c0b2899a83ef04cc1fb8d28828f065c1f44145865e2eea07cc409177601646c880c480e7008c08b849d07c6365a01ac993006a262c0c4807301f238044a640f99286251c011848f01f2251a039c189002e008c0fd807309f2008c02b8b87034e06740ca8d190d6613242a280c101ae181c232409d948e1a2c51340738312005c5c385d51c02062c0b0855f013a07f46178bd3019e044c03980e312e101ce2ef8aab00e617f44ca409d970e06740d384c9028e02745e94035931625c470081f7002e05142ea8161006a2a6c5b28995091e266a0fbc59903ed0256256809483f7028c1de41df89a212a426941b782ce260454941438c36314207cc31f08cd00460088d5f131600444b880f91abe010c6bd841881f300441658994818310045c2869c8023050c008408981f20bd2008c21b05be33340088a33011227ea008c011036e07ec06089f9140a281c21b8581059e23e461289fe818306dc1748089892e006c0db8d411596311c02880d300fe02240ef834116c20302174ca271492291c21b8581059e240c6128a4085bf264c16f899b1af60f7a16fc9710436006c4fe8a4502cb12440b2401189f20042155c167149900d601a80e283ff06340ff8a9c84bb13e4291423d91f6121447e4081940e0204502421b88060042040c2d30242163202ac56d0d1227f2020c48d0922282201dc63d0ccd00460a18011008601445488055002200ec02880431336267c4ca89a107f2378c174403b80220d946278d8f0a5200ec1b282ab087500464c98081199a020410d81b7184a0044020421b8102333410d4081802208f4028801b01a615641028db306de103c1e5808106e2102c12c421b81a6004400d821b079e096211ec011133e266c4d085cd1329010600d81b71a822b2c623823d1b82014406980c1163e11140208d26847b2b2c0db8051003626fc0ef8ba283f72b2c0db80510a4a0b7a01cc66d08fd00462e880390021015601e8558802300444cd403980aa0dac0db80391931036e1b589e2802300444c940b189820cfc1884083875a0ab201bc46108c60eca009c3bf0949004625c80550ba2034c189840507fe020c01e801303fa080411e829b006e004421480b106aa349c6f98bfb1aee13f204bc48d1411004600883ff0d0e025c1a083d7166602c45408b311a4d00de1ff8055184a04cc06d85290622103401b8d270822120206dc3d704ba0bbc368409780aa14a434c831081070154069831307fe101425c85d1001e156430b81fd0402020c06d823d06820d74184829b012e2c7c08081fb180e3324343854b96662a04175c2bf077e267a0fdc2eb08fe2fbc0fd84fc8107156421c846301b500e600d80830072043222dcca309650c4e68f83128183031c57280c0847b08f4658445980aa11741b4892e879f1114205845b0b290d56596854b017d086e22c845f079e086a122c5eb01fd05160a2835483c3008c12281e1193d156600d80d3040a0dbc6178c2285cb329c2ac40b59afe015c60c8b2b049a069c12e8d71053e0b9405a43d180460f441e181fd0149166616d83c3177d0c3e6b88b2a812b008c24e8c6b022e38842cc8d190a0e0252155c02300b2001c6358c39189e0f0c1e482ab061e119221cc43914e91b4e2468b488da302c402646cf85a20c7458646bb98f601d235cc3a91c551ade22d844b08a6086a35ac0cf06dd1ace0ca869e80eb13e403a451980ae1462357c0b1078a349a356cbf7197a09942a083768d57016c149829b038230aa222c4450816117c1e746a9863a27aa21dc00f15f105ae0b58b3a8027034c0098dbb195202c401b843b079d00f6009820519fa36cc3548dc3007a38b406981be8d5308146d9803d1b751a9e02c8bbb0812347a054c01f040a02a46d946a59a862eec1a0831714f1185e00c80d30c2e2d0a351c68f1685099e1c882670a5114e600d8aea8a432aec03840db81a6007c05b821b01b60da41e740db803e034c2ca80db1baa36c21ccc3bf0a41089e00582ed1616089c1cc8539088117ee1a981990125174e1a985fa8b73015c59e442d9b1a10b209fc011027d162e02a8a86823f0b4c08f8e27057511ae02d8aa4887324b4294442980aa0f5c161c4a70621072e000800517ee072c1618ddc879b081461f43bd8b3a0f341028e2e85d32bcc069843905d10e2609082d7166a361c6284061804633fc001806086ab2a0c27d84f907110bfe270858b17d10ba62058429017d0b7e06982fe82af08bc0ab42698b7201c2021c04304d1033619280cc802f265416f83bd06aa0ba400b8497039d005e0048017000e0144339894285d30ef40048017000e015c4c540cd832205bc23a82e908d603320e7c31d039d0ef61aa8991063a0a8c21989a086ab0ef41aa897a877b174c1de86a3002e0722351c26b13ad174e1de897b002e072424b84191375) (ReplayFast.packedGroup 6 0x7fa00ac01512e100f627a85f8802b005448f40358b9e251a015c9a1092a262a00ac03d0056005404080b5006a026c03989910122265c05d812d09f2021c4ca4091859e02443118a8115122ccc153805509f2027424b898e81230b3c71b899480e700540408059131626446da8ab307e201cc3168c61132e04cc6bc8571059a184c4cf4073802a178c2238cdd092a044c4d08ab11a861024119857713cd00f601a803d056a321c4ca8095133500f605a802b002a00d45818073007a02444c581698922266a039c0591afe0934039412d826614d468140bb826634a40fb85271a0502d601580b5133205a44c540b5813600d40158015056a02ec0408049190e02d4027899507be15cc52e8571149d02d605a8a268177005405d89911332266c19284851c960e6c5a340bb80b602ea04dc12d006a00ac04d801502da251c0b88081128234745b28a7b153629f420d417182da251c15a894d190e02520b6c00b00d504b604d894b006a00ac00a812d010225040b4c457083a167c0898ab103162fe2096c015056a253469286350c0a251c643866e813700ac005809b00d600d428c8015025a04c64ca84971315026e015800b002a00d404d8519015204b61c08a7b14fa06dc4fe409b813600aa095c995022f124c4d040a9815212242d840a9961e290a026ca5f009901260f3804881370054302406b80b237f2020ca810b5202a2015c91f006a01041a5802b0136045c477806b0605045e015809b006a01041a5812b183e0d2c47c8497073d00ae0158990813700d401580410136045c0968a5f06960c0a096c34b02570b4412e8afe822f0d2c05ac0951459026e203890880832654015801f008101265218485148900ae01a8049005613dc27c8087934210844cf408180ae02ea035c0b50ad900ae01a8049005613e4035899500b20cbc65e8cd117ee37f41ff835b0002334c23282ad07da021c6da8b5b03fa0a7c0d284e503bd01ae4ca82b500b232f45fb837709de15042868a9c809b29142468a4a8057012427b802a805b028c090402b809a00d402480810256045c4778999006a007c035899f1316265c155812d0b0a0efc1168183011e1074016802b0d96026c358412b809a028c08b81219412121c5004117809a00d402480b5010313dc04080918a960d4c4cd4081838e266a026c4f90093012401a809106960bec026805509fa045c67e818b01020bec02a8a0907f2022c1348306822f0bec02a88f90103059c2ec404d80ae01e41a58a5f073d012602484fb006a02441a58095022e04840958081026215cc5288a070c5e0c5c0b3804d0c2904c627d8035092e281c4ff843d09c218bc00f8db5032a188c18b812d053e16bc2bb8b3916f104ae47c81d1121904866bd865a822f015c2ea8b87183e09346bf8161034e045c14f8b67032a293a08bc909012b123c1cf4049806a02441a58095022e13ec09084970ae6012452b41219402281c2448572810317fc0404117806a39141cf40958696307c0f3839e812300d415a8095022e265402c8090822f05144ca40959332045c04a80b51316028c0b4812080d701ac4c541218bb213f208bc03511de025408b8a5914aa07a4246835307720efc53d808b14ae16ec35a806e822f02544cd863b0bc613f42bf8cb6812b00d404a8c1f022e04844cc8457083a167c0898bcd04ed048650089fd1a862eec27d8341062e281c495808b02e2188c2d78064822f240c48388f91a8613ec2458341150a243204ac035056a04840958149012a291452a8d43177605a419483fd09f6060c1bb8a5d0116112c1df86ca812b025408b84fb077e295a095c12b1402280c72583bf05e104ae0c48a43148a392c1df84fb1491048648189071212062431d88f90b3e059c1ab40a9857a0ee4054411786a62d040d640b580ae01e2048c0910d59028e24a848b14b101ae0908b770a8e01ac2ef409582d20d5c5a880950be200ac5a5409586a6065c0b68356812337f45fb82650002139427084cb137d00d64b88035132501e600f80ba809319bc2da804880e72acc34f406180b61862026c5b516f101060078b02807f005c4774035806a0b9c0118674806b247c4c58041007e0b9c0268017006a01840398e01148a0fe4249807880e700d403084b9091a01cc051801714920fe403cc08b063a2a541668bbf189e0f24652833d00f2102c36f4073891a16945b2811302622a6c07181611a7d018600b802312060244249831f176101361738041007e01345138e0108ee28b2026c023022e127403080730772112c1ba84f70c0e14c44cd8b93133d0106173803f009a12b402088f9140602544fc80590146346450385a502260fec1878a008083008c63683611832067402d82e103c500fe01a82e7007e262c0208e011335024600b8e011211010623b8994807f024401f898b095a266c4cb8611016a266201fc4ad007e280c4ff88f9008239246c4403f807e008c63683411832062c15084ad045e293c33e81fb14a100fe02d82a1095a008c484867d007e2432048c4ad03c2008c04882e913f228b45148c1918da19f40c581a7033a0d041ac83611462070c128812b145611940bd84a70af612da174c02300162c444c54091895a008c04889f911fe28b460c8c6d011612340c583410611024625681e118d60bbc04882e9095a0784045833f1406)) (q (ReplayFast.packedGroup 6 0x3428f829f18ea0cb4194813f033e06ec5b18e0b04fe02141b483d70277334c70840ad81260024583813b1b0a0b7c0ee8c41030d01564ca8055002e05ac07f80930a5613e44c886a1134101560b580ff132601540bc852b132213e418e89a1092602b45108a8b132e0b4458388ee815b0d2c1a4891f0c06266a02ac9931316024c0dc80ad160e26440b0831d0942266c1118054837304c44c9899704f20c1a0b5c16b132905c600e85ca82d705ac4c881b9133105ae006816b1326005c132809282d70adc4cf89990646003424480ff02d60efc1768a8d0632265c48f817113350bb624485b90b8a23ba0b5c00d133205ac4c542c583d604e407742b789ee03fa138c1ed0d0506ee583813b1b0a0d14176866b037503665c280d8849f124c4a941718a3e180c0bb81708377144c241416b8606064a07fc0f7039203fc0b58271133206ec07f816b095a26744c8824f0cfe266a138c4ad067906ee07f812d83920ad4096416b81fe072407b899502d626640bc81bb06aa2644001815d063a0a8c1ae41bb82f2005c00682c509d20adc5ed416b81fe265415a81c909120d1c096c00d04c903fe4c9899d02d60c240dd812d0392016c12788ef13222664168817918be1a047278aff1b522f1c2f683b90682062c31280ff03e22d52096c1bb049e23bc4c8812d0b02192c4d0420b801211aa09ac135001236a45e38c531c0a03d20ddc99d0392016c0b48999039231d418b8c7902c2082c02d8169065a2a3c18789a082d726740b5800904e226540e481bb06a90d1e0e7899084e305ac2dc81c882d705ac4c98347132a266c247835082d7264c1ac899503922644138816b199e0d7611d89a086b326540e48351001a12241aacc5913310d460068381032509c6477899104e2247a1a3c995133623bc3678990867f12244d5433d82f2355c19dcda9178e09f40e081d301c10c7e11280ee862312345cd407580b62eec6a1840904762e1c2668074861f10242c1426584ca264a0e4c1c901260c260048e24856f162414e868d0cc507264c582b703910c1e354899086070d2c5ec42f5853e139422d42f199b602dc1f782b285df1a3c0534073865e01cc1598d9d051d036606a865080ff036403f42e9866a0a3a162c3e3001a130c16e8ddb06f61104297842b18fa0b1419d8b1d06790b9e0068af885c30034324825f057b10bc62b82b284d30af415f854f059e2e3446f8269122107260e484971329015604980091c4a0adc02a81c98392264216fc0090276391c58340ad815a04ec5838d8505da0d1428e86550a26127a111c4f9001204ec5838d85188214740f782231a05024e04988ee84f326544c5800d04f10ade006827913290aae006806a84f319cc0c9415186d6326467481510871065619a83af0565024e0ca8093131600340c981910ce6265400681930116266402c84df062e31ba123c18b087d0656049800d1316064c034867300d626520c9caf9123d024e049899082d30cbc637409391de262c0498993032a12b40b48192832b024c4c981951329091610483868393073c4ca4195804207220c9c4ad1336064c5cd89971a321a4c0ca8998848734640ca420f892a12444d941f585c616520cac5091ae211e2049c8ef1316024c0ca84970d4a26520cac2d101261a944ca82ab063a2dac4f58b0d178a2a2c4cc89971336247c1a084e10a5210e41c8858682c7016416f831081a3016415b40938056262c4d088ef05a20aac0498995063a2dac0ca89eb178a2c3454589990c6e265c48f899b0682167c1218439072214a2049c8ef1342034402c891f0032034c22c81631c5634244cc899709ee0b844cf899b077e064c122809303e20d045a1809f06220f940fc416393420e741cd860d16e2265c31186270c5213dc5448a7d156a19e44cf8c3113320b844cd8193073209e43698013175e024c10781f5048e058c1a8834707490b861b5869685bf0cac21c42b7862a101434b42ab854210d45ca40d185a2034431686210b461a2c4cf84f713390a9e24a890e8437086c48d848d123109de32383c1141509c61a5831d14f109a61a5834f14c1099e02b8d8d02d9099602b8b0481bb067c14f80dd0459097602b81771af9094628d84ce849b302c117c4f317fe11846de8c6480a7014c0cf816c845b014c1ed8b1f07162f5a0b6c15f02da056a0ffc2d707d630cc63341fb831611d20fbc017120507a66bc8c131a0502d61a980b481f308ec07c41e388de18720efc0d30032027a0e8c5910aba328c25841cd8156172426e41a585a606920e3cd8d09a9070e6c6854d1b5106de1e98d5b08d211920d6cbeb08a233aa0d2c08b076e38da0cec18b169d06561fc86588307008423482df194e33020b8cd8d00ae38d40af816d82e608d414f416b89260ada060c299018105462318266808b01140fd4047808e0052021c04300290046008801482670fe424a86690cca37c42cf869502a104761348d1681a3022c0c885ad0b7e17bc2cf803100e201b44aa8b91039a0474138816b01a104b62438e2a820b12b42138507065e140428a843100e60a6c593409d813a02ee1b384e11a0635e41f68b21094e28741ec40b597a2022c290409d8c4a1a5c2248dfe81372fac675836718fe164a04ac4ad05fd024627184cb1939021e18a8311020a0ca4251408196b60bda039ca9d0a82) (ReplayFast.packedGroup 6 0x14c0e08077139605e46d44077892212544fb403d805a014c01e807902d201244e58491092a26240168009004a10246a18bbb0d4e331c19880d700ee119405989e1004f00b40048025095a02ec27c82f3076a19c401386c10f8d01e6029803d009201d64bf84971395019e49a84971279018653a8c8f1715012600f818e807b0a6414e802d18be05e432785d501de07ac10b82211816277404f803d009235cc359822e8093014c6b6403d805a05e407c855509960cea016c03d005a016c0248061002205ac0928b87047610246a18bbb1b661aea030c049007a00b403a803d00ce01264d08487133100b601680490916260c024803d00a6053c051402d9a7600f406d8015003e018401680790092122c01e80090d4a28aa03ccd3b007a012424584ad146d012669d803d009212b44fd40498242002401e80490d4a27e2024c049003e004401e8061801a2c0a024c03d0112272a01ec0a900f2026c024803d00c2276c03c809b013a079c01ec1ab016a00f42b2815e816b06ac614800502aa350459b8191053e05dc0ac409d891201844ef409b80c200440a5801113b6018606680788013018408b8009132900f60088c270356057c6418c811a190026004809b12f5002609a805b00c2004461480f90012027461381ab016a2d8c22e8367190600f2004c12719e600240798047042e06a45b940f99852016c6b981791b522f1c63180f90826049407781eb049903e60bc8c0118c902d602d8187184e06ac5b18c83026e31fc16a8d4f0b250276030821a8137059c243899911de04d40058991026a016c02989710136285c03080f911de021c4cb409b81f212b44c9408780b6026c22a808716c630ac05a409b80b6026c043813d0139021e0d7805b085a05ec0438bc6832b0f5461b416780c2268205acceb050210b409e8d030a7602d207cc99b00c212344d04079867e18c44d4406180c2004409a8d8300c2007c09a807902ce03e20b5cc29032236b20b3c05b171d018603c806102ce019e044806682cf01e40308075026904de02d8c8109a90226029814e80c304d403c80890311002e00580608113360c09a4079811201e40b58053026a059c00481371bbe052c0b9c05313b5059e03c816b00a623ca044c16b026a022412e8214811305ac09a808900f2014c0b3817302f2300c00480f509f207ba044c23b026901e60b581351852065403c8191191501e60ca813500f205ac092813504d6022462f81790337087c0774195826a05ac1358003000a06540928ddf1a3602220cac13502d60554002826b185206440ca815919de05dc0448b37053d065609a8c29034e06ac14f8c0301110646118819a82d70644219816b0022276a0b5c48f002205ac4dc4191886604d44bd8187982e00520b9c8f5091e23da0b5c07d13c1059e6a9869a829712244c14135826a014c015807d0296125c4b7414b826a014c326802a812f025c4c64135826a052c47c848b120d04d64bd813504d6005209ac14b026a25ec06d8167002200242e84167847a12442458918829725ec008813512f6052c06d82ab12f6052c13a8167054e23e20b3c135029612b44bd8275022a13e447f83011216240411f8904829725ec1358909092223e209ac97b026a125c09988f8822b13ec08a413f995604ee1008ca2826b25ec481813384d60042096cdb5001a380c0c18125066a15d465184b4822b04a427c8d03190a07a2082c9cb01ff12444f040f7801a06545c485c1004611a416d8b7f08ca356412081b5194609c414f40e7825236bc6f58d03190a142c60940cd80fa0212064c5db18122fa205ac1ad0b2633aa056c36700b2101418a400b80160b22049c641092e190424a8a6c811b058c06983410df608b2033cd39130901566358105197a334c213403f807e01542568093010900fe04286690bc601f402a803f0232182c25f8a9f029626544d08133133501564c98055010a019c0b38b99123d019e0338a7b14fa059c2f3814d048e266a033c995011a019a049c5e71335023653d8a7d032237ea033cb651536119c31a85b302ce2a4c5d3831d00ca019c18284bf01ce04541a1808d082a092c2d080c880ab0154029863f12e1015648f80851322264c292805511dd0216029897080ab046459985c7153e2a040f8819c80a703fc02a8085039203dc27c81791b52062c09a8053095a024c47789a113360c444cb4093895a05e46d48bc704fa317c16582c518da1aac0e08c5b1ae213b4171847e80a703fc02a8085039205e46d4818b026a31e402d8993132223bc15b899f0b4618b42f78bdd132e35fc02982c51b1a247c05a899a810f06842ee408580aa021425680ff133204b44cd8991090a0c9427b899f197e29ec5448b4d054a0b2c27c82cd123e26840cc8bc1098902160428087012502160568055010a024c4cc898b091600244cb858b019a247a049c2b7010a26644c988ef133e0c941df8afc810f082c02a4085810a00247128054810b0adc4c8899900aa024c07f84f918ea31e4043831702c2266c49980ff00aa021c4cd8993132e26844cf8085077e17ec48f405381a604bc116865100a6054c162408798f205dc63a832d0652016c00680870a3e0b5409d408798ea0e5c63c8177065a0ca402d808706ce0f54669851b18fa145c0f581c28277071c1b3813b07a9021663c817702e6))) (q (q (ReplayFast.packedGroup 6 0x13402c802d147201545164031805e12344cd800900760584033807501c617840268059078e00c401580630bbe29cc07d818b16c608d403881f10b522a040168d7f0032017c08f808b012628a2018c02f091a0134031803b02c2019c03881f1003200b44a6805f124100be03a8019005e01ac010402f805a00ec01581751afe013403a806302c2019c07185df14e603ec0c58b63046a0a7c10385a902920bec24d81990932170c004808b005e02ac018406380760584004806700ea038c2f085b30bbe16a4016802b0292013402c82fb000e004424d89e5097212b4032806b093227b40458b7900c618e41e3803106fa107c1934065809a001c01d81610022019c00c802d00ea038c2f089e5095a16cc02c8077062e0cbc03c806480ef002401d816100ce01d407185e1009a01640128007002200b401585df13ca12b44ec83c71ade02b403b8d7f01062d8c11a842d01662a0461b8d05068202f45b382bf05760ee416680a103b2072c4f44083800e004400c804d00760584033802b005a01d407185e10bbe27942568d6f015a01dc5408059011a01e45fb832f19a20d04265853701060b3415d89d8811b00ac0d7803b02a600b46bf804d015a0584004806700ea038c2ef85a9003200940ba808f000e00440468141012719140ec408d8d7a155c2a885530d861b1c364851b19ed01e60048079078e022c49d4079811624e203bc4a7032901d60048067009a001c008811913ca044c02c8009004a02b4106802d09c235e423e80bb07da0b0a035c03b02c2002403380e30bbe29cc2f0804d095a006402c8007002200b44b0893f078e03f44ad81f100bf01645fb832f19a201ac1ad83ff00020f545ad82ad1b3608da00cc067009a001c008803b02c200b402f801900ee01c40f881df168601d41f28511142101d600480670076058425f85df150201c40f8819d0ad50066026805f01a60024012803b005a35fc0ba80dd045a062c00c40718b4e0022030c05100c2076c5c5404d809a019c03e812a80cf001c4b8404d800e0126008897a807700ec0038049009a019c107800700760124026809700cf001c024805f12e200ec02680110152262c004849503e6254a02fc009004a0542026c02d001202240a2801113ae272c35280ff095a2762024c1310077001c016800900ae35fc00885d502b6057411a803b053a01244b8804d09c203245f4853f08fa11ec18b8113059a13dc02f8d6d082e16ac30f8031054a01e202fc02d17d20c5c004805702b6062c2ea84ad01a20d0402f807500f22bba02fc009054a29e430f841713b101360ad81b112e2062c0088009004a05044da804d054201c403384ad05e631143da805f082e022c49b405f8c3e017c1524067801235b420b80fb0b56187c2f28a9b0712019a038c2a1001201c46b684170b5600c416b806680e3002401284ad011e0bcc62286be809b056c03a8071025612b40268a2480f3056c0d8807880e3056c0d8818b001201c4577807980f202341278946811b022c004407982b606c4004804d0116250a03acd6d009a275a038c2b500123114169804d00cf294c2498a40809b00b41978de117ed012614e818b000e00440e0801981a600640038011005a0024012804d13ca270c6b7816302320f5c1a0836501f602cc2f480a103be2d341dc83c503e2152451e8a3f011a28e201dc05702ba08d40ad818b0baa001c008802d1afe00246c6819f053e25c40e281d303ae07544f280e5082e04642de80210076022c03884bb0d8900ee2de85ab001200b424d808b00e200bc362803106f2084c0e64021929a12344a94007805a0084033800702f234fa003c049004200b401d807500ce00840048025000e01e409184f901c101e600f829f040203541778db0800f01e4033801f009200b414d80c10aee12c425a838f000e003419b403b80ce007c024800700ce01e401d8db50042007c5bf829f005a328c004800d04ee026c12a825b01de12c425a85db0226135c18b809305ae078c628409b80f200ec016802100ce36d4651801f16fe0a7c04d8049017e031406b809d08b61094205409d809201e401d802d0042019c6da8ca3003e2dfc14f809b017e035c062800d09c6307425a857b0815026e006802d1706032c258837f096901e6033802d00f203e401540798092019c00f802d004210246a180750d4e331c06980d701aa01e41bb824303c212c45c18563018901e60168b7f170a0a7c2bb84b1098e159a033c02100a601e44e5804900ce026c04e805301450276256802d00a605a44eb809d0011026e010807900a6041203bc07713a501e601680531afe05e413385d513c9019e0108053005a019c6bf817904ce1754278407582fa05fc06c8ca28093015c02c81308043008409280488043008402b805900cf014c03a403d84420894079402180a6002401e8113024a086409c822503be01e404d806702e6125c4e881ff139a00340038021034a273a04dc02d00a605e42ea8d6c80f301e45dd83171a860d040168169007a0864112812500a602d400080a503f20f0c04d40b5824a014c004867713ae027635289d880f300f409280530432089403c809d0153272c051c49513110276256802d02d2014c62f8179013e05742aa80bd0682341418b809b92fa002453c89d880f300b401e8219044a077c092829d052a) (ReplayFast.packedGroup 6 0x442018c31d00a900ae01080b30ace12d4258802b018a163c104838f053e032c232402b852e12d425880b317fe16442b3402180560084219402b80920086010802980a625ea010c031025a00841d1803109f613e4073800d028a00dc29782e706e62b0401581e5005228ec51e8093146900a601882e7028a00340148047813a2652010c03109f613e4073800d028a2be4004802100523104089899505620b340468a3b147a023c51a4031801a02bc00f8145001a390c0928123170a00c4199833517fe011c149807f057a030c0548c7107de0282018c00d006213e415a82b3017b00dc29e40bb83c20192018c00d0062008c0138e0305b60b647098125024602a40238b85052601fc15e80c280ff0a4c1428dca809701440d9807e80630514519852b001a28e4018804b13aa006c0b0891f049227ea018c00d0a5613ec51c826b09f201cc03a80710cae167c31985390062183c18b82b3137a0e8c1f382f7072612cc25781610ad20d5c5098a0f0a06285205ac0511be902ce25a84b1071e3072055c005018d02a656d822880ef0d3c0cb811c807f0ea403b4007800e00fa051c0070285027e00386b8813b001c1c0409b800e09b204cc007039d025e0038b948127001c2824091800e1852027c007009d023e0038b3e811b001c5644089800e29fa041c0070b0901e600389ea80ef001c5a34075800e19a2039c00716c901c60038a7a8077001c0a64039800e2a7a00bc4ad002d00d6011812906c600e42fb403397f62b1c5df402f82f2017c69f4013807600bc15a802900620054009800d015e13fc006807312a600d44a64013802a09ac01780290066004c4904045800e119a01ccda50071004e003802f056a00a4018866508ce19e430f80150d160b3447182d1181a04a447485311b66004c4734033800e23942eb8956805f248c011802f006613fc022402d802a04a4016803d807a2f4a019c0331245019600a8e03024a170416c82db04d6008c4af8e2d194612cc19a84730d6e1192019c0151c06044c2e082cd005e00a400680231ca213fc039826b124a001c59f803312a6251c08d8df08067001c4b5896d11ce2594032846716660a8c6f884db0b561974190834d0065019e6e58382805f00a427f801509f600bc0f0826b00ce2f4c4bb8125008e01ae144838280cf005427f802900ce360c01e4067805213fc00a84fb005e07841008047824a113465183dc807b005405c8283037e05f4070402f80460054094802d06c617dc10e8283005d00a60238923005233f40038029002a00f4094811304d6019c4b488e705a62ccc0328a8109ae17d415d4067802a09ac46c8015007a019c09489290226165c4924067802a019c006819280cf005401e8129008e248c4928921000e00a401e8015003e00246da811113d605fc18b8be48053005401e812504d6040c0da8101089a328c033868300d615e425a84b109c600a46bb8cd9085634dc052406b802a00f409281b51946019c09480470d0624a44928945000e2d945448b591241019e00a803d01da064a01ecdb3002a00f4033817f1a0213f2033c009002901960038bc2808f00540108046808b011427e4055800e2bda023c015008e008c256803d04d6015405c89771a4632741b6806700ca082417289c9192214b400484fd03da35da033c0eb027d019602a803d12ee02e425a8065177e14b427e8db517c9019602a8d23002a011c01e826b05f2117c03280f50a1e36f2032c4ad007a0054023826b00aa348c64e836d05f2117c20580031706002412d80c480ab0054023826b00aa019404884b280cb12b403184cb0671018e6b38c4e80bf04940cd4055802a05fc0044047895a008c0948e5107ea17dc68182ff036a32146514021801a060c19a8020807b005401e812d008d01360038b32808f005408a826b000e250c4a488dd009a342201ec007128a0054018826b022a13ec4a889490b8a2372018c92309f62534023803d00aa0b4416788e7006225a202ac007009a2e5201ec04d007a001c1df866516662d94580864315022a2416883a112260aa415f83f3062e0d04186854f00622382026c3a9007500f61df82cf007a00ea023c94d009a256401d801509fe01544b4805f11ce197c624804703dd017e300814512c9015602a8014809b0054026892100ab0034057404d9242253401d8015001a0efc026803d059a37741dd8946809b00541df800d009a0b346ee82af12c60c5c18c404d809a05144b1404d800e0efc58482fc807b001c23385330cca2ccc31586790cba0ae45d984bd08d900ee27c892880632ca400a402f837e13b423e402d825230a40bc8d07187a2b8c077402b81e603d40bf844c804f17040084025807a02da010c00902fe38c200cc09f014e1a3c110831e8013007c5bf8db5053e07f4004400f83fa04ea004cdb5089a043a003c03b0012009402680191776382c016833100b2102466380070312350c0a28089002209640078d0b1a3e2c0c33b80c501ae02641bb82331b6e009a00cc03b009a019c00c802b00ea018c018802f00aa00240b080e30bbe29cc07d85a9005a00840cc8a390ade090c52740558012058407185df14e603ec0c58b63046a16a40168d7f095a25142b7808b012628d2017c03100760584033806300e207c40168019009a00bc256805f144900be017848d0062)) (q (ReplayFast.packedGroup 6 0xfd404a4015801600244d084ad00b2266c59581970cf5001600284ad002a002c4cb8999028e266a00ac02300aa17dc166818b001611d44cc40058016008c13580050bee062c47789951c662662002c26b132e002c47782d7000a044c05c81fb133100160ff89948003000c4c88971002e09ac0008cdf02260494094800512ee0e0c0c580cf002a265c47782d7009d005600580750b3e00ec0b78926800b264c13588ef05a2020c0268041133d00060008299024a2f4c0028035004900160098125053a0a546428dd91a0606fa000c00100362f4c00a80251b0230f46ec8c3b000a05fc65182110ca500964c98025123d005608581b500e2005200dc013000209ac094801b132625dc014806b037900a64bb84ad09ee06d400a8033194607b42bc8d77048a12d200dc129123e006c012c99b0096265a00dc129000236d401a8ca30af212d418b8079132d000648f826b0002328c00f80190222062c06780450b7a01b404588ee8003337c1358293003600040758dcb0031006e1358e2d00120354012836f09f9000e00b8971000600a413586a303bd000e0148003003607b40248069191a064a00dc003005207bc12a825f0169000e015826b01a6006c07780f50202000c2ad402b8056095c13180b4805700a4135804900c100a60fe801b024a0a64084818b001602241158cb2802f00a44b840138292002e00589911316015c0158b3d007a23ba005c0391316002c009805312e202644ca8013002e264c02d8a17132e004c03e802d0086242c01f809f062e241c68284e10a6d010e0438999013e2672016c013002e264c03e82a1008a18ac27b8043121a02b4495851b068237fc016404389ee021c016834105d500b6312802d080a139c1284017802e23ba01cc099131600ac009811900e600e454d818b01c605846d489948057010c4c5401d9c06009c4af812505b2008c02f8e2d1b9a11340f68683185a00ac669801d07920282017ce03024a048c011800d1a5600bc5de8dc680e3328c6804063994613ec174405f8b3a36cc4af83cc80ab004409480b9189e261c65c4015836a0052028c2730021013e0458c4d0b6e01b200acc47002a1134697829e80970d4c027402587ca0092024c1a303660a7a021c085002500f6009807306360132005c049132a00f4009805312e2016c025899b132e01cc0268a9b14e6344c477800b09ee2674009807d00b6264421a803f012e0c5c1668d050b3a10141ff8993013e266404d8043123e1abc232400b8016089a025c01300a625c4025899b002601f402d8073009a2a6c5398d1300e22d344cf89a111de004c028891f0332174c5ea8d1113250146069805b025e1944115859b07e60c4a025c03d132d012601e801300a625c44cd809900920fe403886330c12012c4c88997123e0b740b8404b8026266c02989710092173c4c94049802601f44d0403d8026014c4b8807500ae0e9a017cae304f500ae0158516802701244bd8057007a00bc5f1801280870cac2758537198d00f614c801f03fa3222009c01302d900c607b8042805f322c008401380ae004a016c059016100ae074810f020e0432010c29d0532061462a401d88a6113c61c401382ee055a004c01d056a0024010802b0022004c135811509f213ec016802f13220ea404b82d1063a240a017c03f146228b451383bf063100b652d8a4712161b3c517402b819a25ea00ec0cd12f6002401080111b0604a408a84fb09f200746a1801306ca00f200ec26b025200ac512802306c600f410e801d181a0b040fa402b932a0c74094803f1476296c0118363017200f410e818b003a11f41a081808027002427c804b02522ca401084091a862eec185807b095603c40778001043e3234702808c801303344bd8009002213e402584fb1776350c185840900c6108c015400989f200bc008826b0022004c0bf8009005a18ac0224013802213e40258012805b0044025802d0027018c009402d802200b4025801102fe360c010801f00c6014400782690772029c06a844d037e0422016c0210061004e009802d006a015452d8407148d015627d8013005a0084008868500e62a240268a8100aa28a404c8a4080ab0ad41488b590c2628c201ac009002100b60088685004200b4259803103c2008c6da805f05e900c651a8a2514660a44018402d80420c5c0168a35144a0a4402a40138aee12d4016899300220a640258577096a00d4009831700e218cc04889948057159c063825300120a640bf81d10056131c6a1405180422bcc02880d3081237d43288b8302fe02ca031c01f170a07f4092810e809705f409180e0806b1a1463480210036012c14f857701662bca00ec01d0a520b1c1ca83b0805f01fc016c01109f613e40118021005e04a408a8363005a08740288d9304de11f430383370956030402f8034805f0044099802100c60e14017829b02fe15dc11984b117fe131c2568c1d0acd00be0108011004604cc031802f09f2315c049805908120b2c2568d71018a00f41e881231709024e03183850022008c1048c1d192200245788d9680ff004427d84f90046019c02f84b5096615dc5c185630ac200d406181e100fe0bd2033c01102fe04cc011800f17a60494033407b825232e403d847c811b347c0628453170612c40468567098e3382046c2390ace0a1c146828b0156) (q (ReplayFast.packedGroup 4 0x14033800906660cd400780810cc1003e00f8003002200342978ae10766365411b40098022007c05e8690800b0044006868318aa001413081ee800b00440068c55003e000c00c8683031a0bc4052844f00120a3c19a833308ca0f846ca400380220b9c00880031c06044c01382cd004639440028949001e24a40478164801f00440118e51003900160018005132a002c00a8003001e065c0088e030226009c166834f0116150c62640158022000c002800f0972008c728826b03ee241400a80bb120d005602e800a801f00540078003000a00447018113004e0b34135801714aa242452283230885005e0098003004600447288e0302462b7400681010226009c166802f04d6134c1a08ad305c2030c067801d040a005c0458c4d0b6e01ba00bc9051216023c48640158022000c70181250246008c7288009002a327c01884fd036e080c031400f8022000c70181010246009c16c82db004639440b0800f00120a3c19a8465002a2ffc1208d58802b0194001400f801605bc4cc40058022003402c8abe8007264c008800d0326007c5818046800325c400b89910002000c1358993000a0b4447740059326020c6a6400392e2005c4c880030002247c002800b0046002413588ef1342022c102800f133e00544ca831d07f201dc051899b132e) (ReplayFast.packedGroup 3 0x4003800a800325ec00880df000225c4029897b0022000c5ed80050d0607b42268685001a2e240048e2c800700140088003001e264c1b1801c801f003c0b0800b00a2004400680051712000c00f80af021e0444004818b014a00ec1dc85f30afa265a007c05111dd00264af8cd90cc10016008826b0026000c008800d003e02bc0028021001e26f434882cd16b600dc66c8008801f004400a8661006e10ac00740158026004400680af000a008400f8003059a2d6c1c680b700130bdc6d88bd312ee033c089818b0326013c477400580220034057801f0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18901 : (runProg 6 (evenMask 217) (s18901,get4 s18901 0) p18901).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  intro h9 h41 h50 h51 h70 h74 h75 h89 h105 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u41 (R u9 (R u1 Z415 1) 9) 41)
  have u11 := (R u41 (R u9 (R u1 Z421 1) 9) 41)
  have u13 := (R u41 (R u9 (R u1 Z424 1) 9) 41)
  have u25 := (R u41 (R u9 (R u1 Z426 1) 9) 41)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u57 := (R u121 Z2893 121)
  have u16 := (R (R (R (R Z6189 u10 10) u25 25) u74 74) u89 89)
  have u80 := (R (R (R (R Z6190 u10 10) u25 25) u74 74) u89 89)
  have u64 := (R (R (R (R Z6191 u10 10) u25 25) u74 74) u89 89)
  have u128 := (R (R (R (R Z6192 u10 10) u25 25) u74 74) u89 89)
  have u6 := (R (R (R (R (R Z6906 u10 10) u25 25) u70 70) u74 74) u89 89)
  have u77 := (R (R (R (R (R Z7191 u10 10) u13 13) u25 25) u74 74) u89 89)
  have good : Claims4 f s18901 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z5489,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u75 Z1403 75),(R (R Z7638 u25 25) u89 89),(R u75 Z1403 75),(R u75 Z1403 75)⟩,(R u77 Z2331 77),Z3572⟩,⟨⟨Z348,Z5693,Z348,Z348⟩,(R u96 Z1602 96),(R (R Z2678 u114 114) u115 115),Z3829⟩,⟨⟨Z967,(R (R Z6830 u25 25) u89 89),Z967,Z967⟩,(R (R Z1893 u5 5) u33 33),Z2965,Z4961⟩,⟨⟨(R Z1142 u70 70),(R (R Z7221 u10 10) u74 74),(R Z1142 u70 70),(R Z1142 u70 70)⟩,(R u48 Z2047 48),(R Z3208 u128 128),Z5141⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z5579,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u96 Z1451 96),Z7681,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2364 48),Z3641⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z5768,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,Z1712,(R Z2756 u50 50),Z3879⟩,⟨⟨Z1005,(R (R Z7043 u10 10) u74 74),Z1005,Z1005⟩,(R u6 Z1933 6),(R (R Z3025 u51 51) u57 57),Z5014⟩,⟨⟨Z1178,(R (R (R (R Z7247 u10 10) u25 25) u74 74) u89 89),Z1178,Z1178⟩,(R (R u41 (R Z2104 u33 33) 41) u57 57),Z3335,Z5186⟩⟩,⟨⟨⟨Z184,Z5618,Z184,Z184⟩,⟨(R u32 Z1520 32),(R (R Z7706 u25 25) u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u48 Z2410 48),Z3684⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z5816,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,Z1796,(R Z2809 u51 51),Z4792⟩,⟨⟨Z1038,(R (R Z7107 u25 25) u89 89),Z1038,Z1038⟩,Z1977,(R Z3099 u128 128),Z5042⟩,⟨⟨Z1199,(R (R Z7517 u25 25) u89 89),Z1199,Z1199⟩,Z2223,Z3395,Z5347⟩⟩,⟨⟨⟨(R u6 Z267 6),Z5646,(R u6 Z267 6),(R u6 Z267 6)⟩,⟨(R u96 Z1558 96),Z7737,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2478 112),Z3767⟩,⟨⟨Z894,Z6740,Z894,Z894⟩,Z1850,Z2867,Z4883⟩,⟨⟨Z1095,Z7144,Z1095,Z1095⟩,Z2014,(R u121 Z3137 121),Z5101⟩,⟨⟨(R u96 Z1245 96),(R (R Z7584 u25 25) u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 Z2273 112),Z3495,Z5431⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5497,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u32 Z1414 32),(R (R Z7642 u25 25) u89 89),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u77 Z2341 77),Z3591⟩,⟨⟨Z352,Z5707,Z352,Z352⟩,(R u96 Z1606 96),(R u49 Z2687 49),Z3854⟩,⟨⟨(R Z983 u81 81),(R (R Z6835 u25 25) u89 89),(R Z983 u81 81),(R Z983 u81 81)⟩,Z1899,(R u121 Z2975 121),Z4980⟩,⟨⟨(R Z1147 u70 70),(R (R Z7226 u10 10) u74 74),(R Z1147 u70 70),(R Z1147 u70 70)⟩,(R u112 Z2064 112),Z3229,Z5156⟩⟩,⟨⟨⟨Z159,Z5590,Z159,Z159⟩,⟨(R u96 Z1458 96),(R (R Z7691 u25 25) u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2378 112),Z3647⟩,⟨⟨Z565,Z5777,Z565,Z565⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),Z2775,Z3883⟩,⟨⟨Z1019,(R (R Z7050 u10 10) u74 74),Z1019,Z1019⟩,Z1951,Z3035,Z5022⟩,⟨⟨Z1186,(R (R Z7267 u10 10) u74 74),Z1186,Z1186⟩,(R u41 Z2144 41),Z3352,Z5240⟩⟩,⟨⟨⟨Z189,Z5624,Z189,Z189⟩,⟨(R u32 Z1530 32),(R (R Z7710 u25 25) u89 89),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2430 112),Z3710⟩,⟨⟨(R (R (R Z694 u10 10) u13 13) u16 16),Z5841,(R (R (R Z694 u10 10) u13 13) u16 16),(R (R (R Z694 u10 10) u13 13) u16 16)⟩,(R (R Z1815 u97 97) u115 115),Z2822,Z4798⟩,⟨⟨Z1042,(R (R Z7122 u25 25) u89 89),Z1042,Z1042⟩,Z1989,(R Z3104 u128 128),Z5050⟩,⟨⟨(R u32 Z1206 32),Z7522,(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u75 Z2233 75),Z3436,Z5376⟩⟩,⟨⟨⟨Z300,Z5658,Z300,Z300⟩,⟨Z1572,Z7793,Z1572,Z1572⟩,Z2628,Z3774⟩,⟨⟨Z920,Z6747,Z920,Z920⟩,Z1856,Z2873,Z4908⟩,⟨⟨Z1102,Z7161,Z1102,Z1102⟩,Z2018,Z3158,Z5118⟩,⟨⟨(R Z1333 u10 10),Z7591,(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R u112 Z2280 112),Z3501,Z5438⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5515,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u32 Z1424 32),Z7656,(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u48 Z2350 48),Z3616⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z5719,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,(R (R u32 (R Z1642 u16 16) 32) u64 64),(R u49 Z2694 49),Z3868⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z6840,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,(R (R Z1920 u97 97) u117 117),Z2985,Z4992⟩,⟨⟨Z1160,(R (R (R (R Z7238 u10 10) u25 25) u74 74) u89 89),Z1160,Z1160⟩,(R u112 Z2071 112),Z3252,Z5163⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5597,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1501,(R (R Z7695 u25 25) u89 89),Z1501,Z1501⟩,(R u112 Z2388 112),Z3663⟩,⟨⟨(R u75 Z600 75),Z5796,(R u75 Z600 75),(R u75 Z600 75)⟩,(R (R Z1762 u97 97) u114 114),(R (R Z2782 u114 114) u117 117),Z4736⟩,⟨⟨Z1024,Z7086,Z1024,Z1024⟩,Z1958,Z3052,Z5028⟩,⟨⟨Z1190,(R (R Z7286 u10 10) u74 74),Z1190,Z1190⟩,(R (R Z2184 u74 74) u105 105),Z3373,Z5296⟩⟩,⟨⟨⟨(R u77 (R u65 Z231 65) 77),Z5632,(R u77 (R u65 Z231 65) 77),(R u77 (R u65 Z231 65) 77)⟩,⟨(R u32 Z1534 32),(R (R Z7721 u25 25) u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2435 112),Z3758⟩,⟨⟨(R (R (R Z747 u11 11) u13 13) u16 16),Z5852,(R (R (R Z747 u11 11) u13 13) u16 16),(R (R (R Z747 u11 11) u13 13) u16 16)⟩,Z1822,(R (R Z2835 u115 115) u117 117),Z4831⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R (R Z7126 u25 25) u89 89),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,Z1994,Z3114,Z5082⟩,⟨⟨(R u96 Z1229 96),Z7572,(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2242,Z3452,Z5384⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5670,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,(R u32 Z1578 32),(R (R Z2652 u50 50) u51 51),Z3810⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R (R Z6758 u10 10) u74 74),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,Z1866,(R Z2890 u128 128),Z4916⟩,⟨⟨(R u6 Z1114 6),(R (R (R (R Z7204 u10 10) u25 25) u74 74) u89 89),(R u6 Z1114 6),(R u6 Z1114 6)⟩,Z2024,(R Z3184 u64 64),Z5125⟩,⟨⟨Z1360,Z7608,Z1360,Z1360⟩,(R u112 Z2287 112),Z3517,Z5449⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z5567,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R u96 Z1444 96),Z7661,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2360 48),Z3620⟩,⟨⟨(R u75 Z543 75),Z5737,(R u75 Z543 75),(R u75 Z543 75)⟩,(R u96 Z1648 96),Z2705,Z3874⟩,⟨⟨Z992,Z6874,Z992,Z992⟩,Z1927,Z2999,Z4997⟩,⟨⟨Z1167,(R (R (R (R Z7243 u10 10) u25 25) u74 74) u89 89),Z1167,Z1167⟩,(R u41 Z2084 41),Z3320,Z5176⟩⟩,⟨⟨⟨Z179,Z5611,Z179,Z179⟩,⟨(R u77 Z1508 77),(R (R Z7701 u25 25) u89 89),(R u77 Z1508 77),(R u77 Z1508 77)⟩,(R u48 Z2404 48),Z3671⟩,⟨⟨(R u77 Z648 77),Z5805,(R u77 Z648 77),(R u77 Z648 77)⟩,(R (R Z1786 u33 33) u51 51),Z2787,Z4774⟩,⟨⟨Z1030,Z7097,Z1030,Z1030⟩,(R Z1973 u70 70),Z3086,Z5036⟩,⟨⟨Z1194,Z7497,Z1194,Z1194⟩,Z2189,Z3384,Z5321⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z5638,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨(R u96 Z1548 96),(R (R Z7726 u25 25) u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2472 112),Z3762⟩,⟨⟨(R u77 Z764 77),(R (R Z6731 u10 10) u74 74),(R u77 Z764 77),(R u77 Z764 77)⟩,Z1845,Z2841,Z4861⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z7135,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,Z2004,(R Z3126 u57 57),Z5093⟩,⟨⟨(R u96 Z1238 96),(R (R Z7579 u25 25) u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2255 48),Z3460,Z5402⟩⟩,⟨⟨⟨Z336,Z5678,Z336,Z336⟩,(R u32 Z1582 32),Z2674,Z3823⟩,⟨⟨Z941,(R (R Z6818 u25 25) u89 89),Z941,Z941⟩,Z1870,(R u121 (R u113 Z2924 113) 121),Z4935⟩,⟨⟨Z1128,(R (R Z7212 u10 10) u74 74),Z1128,Z1128⟩,(R u48 Z2035 48),Z3202,Z5129⟩,⟨⟨(R (R Z1383 u11 11) u25 25),(R (R Z7633 u25 25) u89 89),(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,(R u41 Z2312 41),Z3525,Z5474⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5492,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1404,(R (R Z7639 u25 25) u89 89),Z1404,Z1404⟩,Z2335,Z3575⟩,⟨⟨Z349,Z5697,Z349,Z349⟩,(R u96 Z1603 96),(R Z2680 u114 114),Z3830⟩,⟨⟨Z968,(R (R Z6831 u25 25) u89 89),Z968,Z968⟩,(R (R Z1894 u5 5) u33 33),(R (R Z2967 u50 50) u57 57),Z4970⟩,⟨⟨(R Z1144 u70 70),(R (R Z7222 u10 10) u74 74),(R Z1144 u70 70),(R Z1144 u70 70)⟩,(R u48 Z2048 48),(R Z3210 u128 128),Z5150⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5587,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u96 Z1452 96),Z7684,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2375 112),Z3642⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5769,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,Z1723,(R Z2757 u50 50),Z3880⟩,⟨⟨Z1016,(R (R Z7044 u10 10) u74 74),Z1016,Z1016⟩,(R u6 Z1934 6),(R u121 Z3026 121),Z5015⟩,⟨⟨Z1180,(R (R Z7255 u10 10) u74 74),Z1180,Z1180⟩,Z2136,Z3337,Z5192⟩⟩,⟨⟨⟨Z186,Z5619,Z186,Z186⟩,⟨(R u32 Z1521 32),(R (R Z7707 u25 25) u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u48 Z2411 48),Z3703⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z5826,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,Z1798,(R Z2810 u51 51),Z4794⟩,⟨⟨Z1039,(R (R Z7118 u25 25) u89 89),Z1039,Z1039⟩,Z1978,(R Z3100 u128 128),Z5045⟩,⟨⟨Z1200,(R (R Z7518 u25 25) u89 89),Z1200,Z1200⟩,(R u75 Z2224 75),Z3432,Z5352⟩⟩,⟨⟨⟨(R u6 (R (R Z268 u2 2) u5 5) 6),Z5652,(R u6 (R (R Z268 u2 2) u5 5) 6),(R u6 (R (R Z268 u2 2) u5 5) 6)⟩,⟨(R u96 Z1559 96),Z7747,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2481 112),Z3769⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6742,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,Z1852,Z2869,Z4884⟩,⟨⟨(R u6 Z1098 6),Z7146,(R u6 Z1098 6),(R u6 Z1098 6)⟩,Z2015,(R u121 Z3138 121),Z5115⟩,⟨⟨(R u96 Z1247 96),(R (R Z7585 u25 25) u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u112 Z2274 112),Z3496,Z5432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5498,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u32 Z1418 32),Z7644,(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R Z2342 u105 105),Z3613⟩,⟨⟨(R u6 Z354 6),Z5710,(R u6 Z354 6),(R u6 Z354 6)⟩,(R u96 Z1607 96),(R u49 Z2688 49),Z3855⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R (R Z6836 u25 25) u89 89),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,Z1901,(R u121 Z2976 121),Z4982⟩,⟨⟨Z1148,(R (R (R (R Z7227 u10 10) u25 25) u74 74) u89 89),Z1148,Z1148⟩,(R u112 Z2065 112),(R Z3235 u64 64),Z5158⟩⟩,⟨⟨⟨Z160,Z5591,Z160,Z160⟩,⟨Z1466,(R (R Z7692 u25 25) u89 89),Z1466,Z1466⟩,(R u112 Z2385 112),Z3649⟩,⟨⟨(R (R (R Z588 u10 10) u11 11) u16 16),Z5778,(R (R (R Z588 u10 10) u11 11) u16 16),(R (R (R Z588 u10 10) u11 11) u16 16)⟩,Z1751,Z2776,Z3884⟩,⟨⟨Z1021,Z7082,Z1021,Z1021⟩,Z1953,(R u121 Z3038 121),Z5023⟩,⟨⟨Z1187,(R (R Z7271 u10 10) u74 74),Z1187,Z1187⟩,(R Z2162 u10 10),Z3357,Z5278⟩⟩,⟨⟨⟨Z191,Z5625,Z191,Z191⟩,⟨(R u32 Z1531 32),(R (R Z7711 u25 25) u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2432 112),Z3715⟩,⟨⟨(R u77 Z707 77),Z5842,(R u77 Z707 77),(R u77 Z707 77)⟩,(R (R Z1817 u97 97) u115 115),Z2823,Z4807⟩,⟨⟨Z1044,(R (R Z7123 u25 25) u89 89),Z1044,Z1044⟩,Z1990,Z3105,Z5056⟩,⟨⟨(R u32 Z1209 32),(R (R Z7567 u25 25) u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u75 Z2234 75),Z3437,Z5377⟩⟩,⟨⟨⟨Z310,Z5665,Z310,Z310⟩,⟨(R u32 Z1573 32),Z7804,(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2647,Z3794⟩,⟨⟨Z921,(R (R Z6750 u10 10) u74 74),Z921,Z921⟩,Z1858,Z2878,Z4911⟩,⟨⟨(R u6 Z1103 6),Z7168,(R u6 Z1103 6),(R u6 Z1103 6)⟩,Z2019,Z3163,Z5120⟩,⟨⟨Z1348,Z7593,Z1348,Z1348⟩,(R u112 Z2281 112),Z3503,Z5442⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z5516,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨(R u32 Z1425 32),Z7657,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2351 48),Z3617⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z5732,(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,(R u96 Z1643 96),(R u49 Z2698 49),Z3869⟩,⟨⟨Z989,Z6852,Z989,Z989⟩,(R (R Z1922 u97 97) u117 117),Z2988,Z4993⟩,⟨⟨Z1161,(R (R (R (R Z7239 u10 10) u25 25) u74 74) u89 89),Z1161,Z1161⟩,(R u112 Z2073 112),(R Z3260 u128 128),Z5164⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5598,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u77 Z1502 77),(R (R Z7697 u25 25) u89 89),(R u77 Z1502 77),(R u77 Z1502 77)⟩,(R u112 Z2389 112),Z3665⟩,⟨⟨(R u75 Z601 75),Z5797,(R u75 Z601 75),(R u75 Z601 75)⟩,(R (R Z1763 u97 97) u114 114),(R (R Z2783 u114 114) u117 117),Z4742⟩,⟨⟨Z1025,Z7089,Z1025,Z1025⟩,Z1962,Z3054,Z5030⟩,⟨⟨Z1191,(R (R Z7289 u10 10) u74 74),Z1191,Z1191⟩,(R (R Z2185 u74 74) u105 105),Z3378,Z5297⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5633,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u32 Z1535 32),(R (R Z7722 u25 25) u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2436 112),Z3759⟩,⟨⟨(R u77 (R u75 Z761 75) 77),Z5855,(R u77 (R u75 Z761 75) 77),(R u77 (R u75 Z761 75) 77)⟩,Z1828,(R (R Z2836 u115 115) u117 117),Z4833⟩,⟨⟨Z1070,(R (R Z7127 u25 25) u89 89),Z1070,Z1070⟩,Z1996,Z3120,Z5083⟩,⟨⟨(R u96 Z1232 96),Z7574,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u48 Z2243 48),Z3454,Z5385⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5673,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,(R u32 Z1579 32),Z2671,Z3813⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R (R Z6807 u25 25) u89 89),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,Z1867,(R Z2891 u128 128),Z4919⟩,⟨⟨Z1122,(R (R Z7205 u10 10) u74 74),Z1122,Z1122⟩,Z2025,Z3189,Z5126⟩,⟨⟨Z1369,Z7611,Z1369,Z1369⟩,Z2295,Z3519,Z5466⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z5570,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u96 Z1445 96),Z7663,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2361 48),Z3632⟩,⟨⟨(R u75 Z548 75),Z5738,(R u75 Z548 75),(R u75 Z548 75)⟩,(R u96 Z1649 96),Z2734,Z3875⟩,⟨⟨Z993,Z6877,Z993,Z993⟩,Z1930,Z3018,Z5000⟩,⟨⟨Z1173,(R (R (R (R Z7244 u10 10) u25 25) u74 74) u89 89),Z1173,Z1173⟩,(R u41 (R u9 Z2087 9) 41),Z3322,Z5177⟩⟩,⟨⟨⟨Z180,Z5612,Z180,Z180⟩,⟨(R u77 Z1512 77),(R (R Z7702 u25 25) u89 89),(R u77 Z1512 77),(R u77 Z1512 77)⟩,(R u48 Z2406 48),Z3677⟩,⟨⟨(R u77 Z658 77),Z5806,(R u77 Z658 77),(R u77 Z658 77)⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),Z2790,Z4778⟩,⟨⟨Z1031,Z7098,Z1031,Z1031⟩,(R Z1974 u70 70),Z3087,Z5037⟩,⟨⟨Z1195,(R (R Z7512 u25 25) u89 89),Z1195,Z1195⟩,(R u41 Z2192 41),Z3385,Z5331⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5641,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u96 Z1549 96),(R (R Z7727 u25 25) u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2473 112),Z3763⟩,⟨⟨(R u77 Z765 77),Z6734,(R u77 Z765 77),(R u77 Z765 77)⟩,Z1846,Z2846,Z4866⟩,⟨⟨(R (R Z1091 u81 81) u117 117),Z7136,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,Z2006,(R Z3131 u57 57),Z5095⟩,⟨⟨(R u96 Z1241 96),(R (R Z7580 u25 25) u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u48 Z2260 48),Z3465,Z5403⟩⟩,⟨⟨⟨Z341,Z5685,Z341,Z341⟩,(R u96 Z1599 96),(R (R Z2675 u114 114) u115 115),Z3824⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6824,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,Z1871,(R u121 (R u113 Z2930 113) 121),Z4945⟩,⟨⟨Z1130,(R (R (R (R Z7216 u10 10) u25 25) u74 74) u89 89),Z1130,Z1130⟩,(R u48 Z2038 48),Z3204,Z5131⟩,⟨⟨(R Z1385 u11 11),(R (R Z7634 u25 25) u89 89),(R Z1385 u11 11),(R Z1385 u11 11)⟩,(R Z2319 u13 13),Z3536,Z5475⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z5493,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u75 Z1406 75),(R (R Z7640 u25 25) u89 89),(R u75 Z1406 75),(R u75 Z1406 75)⟩,(R u77 Z2336 77),Z3579⟩,⟨⟨Z350,Z5700,Z350,Z350⟩,(R u96 Z1604 96),(R u49 Z2682 49),Z3842⟩,⟨⟨Z970,(R (R Z6833 u25 25) u89 89),Z970,Z970⟩,(R (R Z1896 u5 5) u33 33),(R (R Z2970 u50 50) u57 57),Z4973⟩,⟨⟨(R Z1145 u70 70),(R (R Z7223 u10 10) u74 74),(R Z1145 u70 70),(R Z1145 u70 70)⟩,(R u112 Z2058 112),Z3211,Z5151⟩⟩,⟨⟨⟨Z141,Z5588,Z141,Z141⟩,⟨(R u96 Z1456 96),(R (R Z7688 u25 25) u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2376 112),Z3644⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z5772,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z2759 u50 50),Z3881⟩,⟨⟨Z1017,(R (R Z7047 u10 10) u74 74),Z1017,Z1017⟩,(R u6 Z1943 6),(R u121 Z3028 121),Z5019⟩,⟨⟨Z1181,(R (R Z7256 u10 10) u74 74),Z1181,Z1181⟩,(R u41 Z2138 41),Z3339,Z5228⟩⟩,⟨⟨⟨Z187,Z5620,Z187,Z187⟩,⟨(R u32 Z1522 32),(R (R Z7708 u25 25) u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2428 112),Z3704⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z5837,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,(R (R Z1812 u97 97) u115 115),(R Z2813 u51 51),Z4795⟩,⟨⟨Z1040,(R (R Z7119 u25 25) u89 89),Z1040,Z1040⟩,Z1981,(R Z3101 u128 128),Z5046⟩,⟨⟨Z1201,(R (R Z7519 u25 25) u89 89),Z1201,Z1201⟩,(R u75 Z2225 75),Z3433,Z5357⟩⟩,⟨⟨⟨(R u6 (R (R Z270 u2 2) u5 5) 6),Z5656,(R u6 (R (R Z270 u2 2) u5 5) 6),(R u6 (R (R Z270 u2 2) u5 5) 6)⟩,⟨(R u96 Z1560 96),Z7770,(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3771⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z6744,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,Z1853,Z2870,Z4887⟩,⟨⟨Z1099,Z7150,Z1099,Z1099⟩,Z2016,(R u121 Z3144 121),Z5116⟩,⟨⟨Z1307,(R (R Z7587 u25 25) u89 89),Z1307,Z1307⟩,(R u112 Z2275 112),Z3498,Z5436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5501,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u32 Z1419 32),Z7651,(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2348,Z3614⟩,⟨⟨(R Z378 u16 16),Z5711,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u96 Z1608 96),(R u49 Z2692 49),Z3861⟩,⟨⟨(R (R Z985 u81 81) u115 115),(R (R Z6837 u25 25) u89 89),(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,(R (R Z1918 u97 97) u117 117),(R u121 Z2978 121),Z4985⟩,⟨⟨Z1149,(R (R Z7234 u10 10) u74 74),Z1149,Z1149⟩,(R u112 Z2067 112),(R Z3236 u64 64),Z5159⟩⟩,⟨⟨⟨Z161,Z5592,Z161,Z161⟩,⟨(R (R Z1489 u13 13) u25 25),(R (R Z7693 u25 25) u89 89),(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,(R u112 Z2386 112),Z3651⟩,⟨⟨(R (R Z590 u11 11) u16 16),Z5782,(R (R Z590 u11 11) u16 16),(R (R Z590 u11 11) u16 16)⟩,(R (R Z1759 u97 97) u114 114),Z2780,Z3885⟩,⟨⟨Z1022,(R (R Z7084 u25 25) u89 89),Z1022,Z1022⟩,Z1955,(R u121 Z3041 121),Z5024⟩,⟨⟨Z1188,(R (R Z7281 u10 10) u74 74),Z1188,Z1188⟩,Z2176,Z3359,Z5279⟩⟩,⟨⟨⟨Z192,Z5626,Z192,Z192⟩,⟨(R u32 Z1532 32),(R (R Z7718 u25 25) u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2433 112),Z3733⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u80 80),Z5845,(R (R (R Z723 u70 70) u74 74) u80 80),(R (R (R Z723 u70 70) u74 74) u80 80)⟩,Z1818,Z2833,Z4809⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R (R Z7124 u25 25) u89 89),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,Z1991,Z3108,Z5067⟩,⟨⟨(R u32 Z1212 32),Z7568,(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u75 Z2235 75),Z3439,Z5382⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5666,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1574 32),Z7807,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R (R Z2649 u50 50) u51 51),Z3799⟩,⟨⟨Z923,(R (R Z6751 u10 10) u74 74),Z923,Z923⟩,Z1860,Z2879,Z4912⟩,⟨⟨Z1104,Z7172,Z1104,Z1104⟩,Z2020,(R Z3181 u64 64),Z5121⟩,⟨⟨Z1351,Z7604,Z1351,Z1351⟩,(R u112 Z2285 112),Z3505,Z5447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z5552,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u32 Z1432 32),Z7658,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2352 48),Z3618⟩,⟨⟨(R Z404 u80 80),Z5733,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u96 Z1644 96),(R u49 Z2699 49),Z3870⟩,⟨⟨Z990,Z6858,Z990,Z990⟩,(R (R Z1923 u97 97) u117 117),Z2991,Z4994⟩,⟨⟨Z1163,(R (R (R (R Z7240 u10 10) u25 25) u74 74) u89 89),Z1163,Z1163⟩,(R u112 Z2074 112),(R Z3261 u128 128),Z5172⟩⟩,⟨⟨⟨Z173,Z5602,Z173,Z173⟩,⟨(R u77 Z1506 77),(R (R Z7699 u25 25) u89 89),(R u77 Z1506 77),(R u77 Z1506 77)⟩,(R u112 Z2390 112),Z3668⟩,⟨⟨Z611,Z5800,Z611,Z611⟩,Z1765,(R (R Z2785 u114 114) u117 117),Z4744⟩,⟨⟨Z1027,Z7095,Z1027,Z1027⟩,Z1967,Z3080,Z5034⟩,⟨⟨Z1192,(R (R Z7490 u25 25) u89 89),Z1192,Z1192⟩,(R (R Z2186 u74 74) u105 105),Z3380,Z5317⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5636,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u96 Z1546 96),(R (R Z7723 u25 25) u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2437 112),Z3760⟩,⟨⟨(R u77 (R u75 Z762 75) 77),Z5862,(R u77 (R u75 Z762 75) 77),(R u77 (R u75 Z762 75) 77)⟩,Z1831,(R (R Z2839 u115 115) u117 117),Z4837⟩,⟨⟨Z1071,Z7128,Z1071,Z1071⟩,Z1998,Z3121,Z5090⟩,⟨⟨(R u96 Z1235 96),Z7577,(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u48 Z2249 48),Z3455,Z5397⟩⟩,⟨⟨⟨Z330,Z5674,Z330,Z330⟩,(R u32 Z1580 32),Z2672,Z3820⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z6810,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,Z1868,(R Z2892 u128 128),Z4924⟩,⟨⟨Z1125,(R (R Z7210 u10 10) u74 74),Z1125,Z1125⟩,Z2027,Z3192,Z5127⟩,⟨⟨Z1378,Z7623,Z1378,Z1378⟩,(R u41 Z2300 41),Z3521,Z5467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z5571,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u96 Z1446 96),Z7666,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2362 48),Z3633⟩,⟨⟨(R u75 Z557 75),Z5742,(R u75 Z557 75),(R u75 Z557 75)⟩,(R u96 Z1652 96),Z2750,Z3876⟩,⟨⟨Z997,Z6880,Z997,Z997⟩,(R u6 Z1931 6),(R (R Z3020 u51 51) u57 57),Z5005⟩,⟨⟨Z1175,(R (R (R (R Z7245 u10 10) u25 25) u74 74) u89 89),Z1175,Z1175⟩,(R u41 (R u9 Z2090 9) 41),Z3326,Z5181⟩⟩,⟨⟨⟨Z181,Z5615,Z181,Z181⟩,⟨(R Z1514 u89 89),(R (R Z7703 u25 25) u89 89),(R Z1514 u89 89),(R Z1514 u89 89)⟩,(R u48 Z2407 48),Z3679⟩,⟨⟨(R u77 Z660 77),Z5809,(R u77 Z660 77),(R u77 Z660 77)⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),Z2795,Z4788⟩,⟨⟨Z1035,Z7099,Z1035,Z1035⟩,(R Z1975 u70 70),Z3092,Z5040⟩,⟨⟨Z1197,(R (R Z7513 u25 25) u89 89),Z1197,Z1197⟩,(R u41 Z2201 41),Z3388,Z5342⟩⟩,⟨⟨⟨(R u6 Z262 6),Z5642,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u96 Z1556 96),(R (R Z7728 u25 25) u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2474 112),Z3764⟩,⟨⟨(R u75 Z767 75),(R (R Z6737 u25 25) u89 89),(R u75 Z767 75),(R u75 Z767 75)⟩,Z1847,(R Z2864 u64 64),Z4869⟩,⟨⟨(R (R Z1093 u81 81) u117 117),Z7139,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,Z2007,(R u121 Z3132 121),Z5096⟩,⟨⟨(R u96 Z1242 96),(R (R Z7582 u25 25) u89 89),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u48 Z2261 48),Z3488,Z5407⟩⟩,⟨⟨⟨Z346,Z5691,Z346,Z346⟩,(R u96 Z1600 96),(R (R Z2676 u114 114) u115 115),Z3825⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6825,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,Z1873,(R u121 (R (R Z2942 u89 89) u105 105) 121),Z4959⟩,⟨⟨Z1134,(R (R Z7217 u10 10) u74 74),Z1134,Z1134⟩,(R u48 Z2041 48),(R Z3206 u128 128),Z5132⟩,⟨⟨(R u75 Z1394 75),(R (R Z7635 u25 25) u89 89),(R u75 Z1394 75),(R u75 Z1394 75)⟩,Z2329,Z3564,Z5476⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z5494,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z1413,(R (R Z7641 u25 25) u89 89),Z1413,Z1413⟩,(R u77 Z2337 77),Z3589⟩,⟨⟨Z351,Z5701,Z351,Z351⟩,(R u96 Z1605 96),(R u49 Z2686 49),Z3852⟩,⟨⟨Z979,(R (R Z6834 u25 25) u89 89),Z979,Z979⟩,(R (R Z1897 u5 5) u33 33),(R u121 Z2973 121),Z4974⟩,⟨⟨(R Z1146 u70 70),(R (R Z7224 u10 10) u74 74),(R Z1146 u70 70),(R Z1146 u70 70)⟩,(R u112 Z2061 112),Z3222,Z5155⟩⟩,⟨⟨⟨Z158,Z5589,Z158,Z158⟩,⟨(R u96 Z1457 96),(R (R Z7689 u25 25) u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2377 112),Z3645⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z5773,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),Z2774,Z3882⟩,⟨⟨Z1018,(R (R Z7048 u10 10) u74 74),Z1018,Z1018⟩,Z1945,(R u121 Z3029 121),Z5020⟩,⟨⟨Z1185,(R (R Z7263 u10 10) u74 74),Z1185,Z1185⟩,(R u41 Z2141 41),Z3351,Z5238⟩⟩,⟨⟨⟨Z188,Z5623,Z188,Z188⟩,⟨(R u32 Z1523 32),(R (R Z7709 u25 25) u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2429 112),Z3708⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z5838,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,(R (R Z1814 u97 97) u115 115),Z2821,Z4797⟩,⟨⟨Z1041,(R (R Z7120 u25 25) u89 89),Z1041,Z1041⟩,Z1983,(R Z3103 u128 128),Z5049⟩,⟨⟨(R u32 Z1203 32),(R (R Z7521 u25 25) u89 89),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2232,Z3434,Z5375⟩⟩,⟨⟨⟨(R u6 (R (R Z272 u2 2) u5 5) 6),Z5657,(R u6 (R (R Z272 u2 2) u5 5) 6),(R u6 (R (R Z272 u2 2) u5 5) 6)⟩,⟨(R u96 Z1561 96),Z7783,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z3773⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z6746,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z1854,Z2872,Z4888⟩,⟨⟨(R u6 Z1101 6),Z7159,(R u6 Z1101 6),(R u6 Z1101 6)⟩,Z2017,(R Z3155 u117 117),Z5117⟩,⟨⟨(R (R Z1328 u10 10) u25 25),Z7588,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,(R u112 Z2279 112),Z3500,Z5437⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u70 70) u74 74),Z5502,(R (R Z87 u70 70) u74 74),(R (R Z87 u70 70) u74 74)⟩,⟨(R u32 Z1420 32),Z7654,(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2349 48),Z3615⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z5718,(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,(R u32 Z1632 32),(R u49 Z2693 49),Z3866⟩,⟨⟨(R (R Z986 u81 81) u115 115),(R (R Z6838 u25 25) u89 89),(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,(R Z1919 u97 97),(R u121 Z2979 121),Z4990⟩,⟨⟨Z1159,(R (R Z7235 u10 10) u74 74),Z1159,Z1159⟩,(R u112 Z2070 112),Z3251,Z5160⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z5596,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u77 Z1500 77),(R (R Z7694 u25 25) u89 89),(R u77 Z1500 77),(R u77 Z1500 77)⟩,(R u112 Z2387 112),Z3661⟩,⟨⟨(R (R Z591 u10 10) u16 16),Z5788,(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,(R (R Z1761 u97 97) u114 114),(R (R Z2781 u114 114) u117 117),Z3886⟩,⟨⟨Z1023,Z7085,Z1023,Z1023⟩,Z1956,(R Z3050 u115 115),Z5027⟩,⟨⟨Z1189,(R (R Z7282 u10 10) u74 74),Z1189,Z1189⟩,Z2179,Z3372,Z5283⟩⟩,⟨⟨⟨Z193,Z5631,Z193,Z193⟩,⟨(R u32 Z1533 32),(R (R Z7719 u25 25) u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2434 112),Z3756⟩,⟨⟨Z724,Z5846,Z724,Z724⟩,Z1821,(R (R Z2834 u115 115) u117 117),Z4828⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R (R Z7125 u25 25) u89 89),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,Z1993,Z3109,Z5081⟩,⟨⟨(R u32 Z1219 32),Z7569,(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R Z2236 u105 105),Z3451,Z5383⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z5667,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1576 32),Z7814,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R (R Z2651 u50 50) u51 51),Z3801⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R (R (R (R Z6753 u10 10) u25 25) u74 74) u89 89),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,Z1864,(R Z2888 u128 128),Z4914⟩,⟨⟨(R u6 Z1105 6),(R (R Z7203 u10 10) u74 74),(R u6 Z1105 6),(R u6 Z1105 6)⟩,Z2022,(R Z3182 u64 64),Z5122⟩,⟨⟨(R (R Z1356 u74 74) u89 89),Z7607,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,(R u112 Z2286 112),Z3506,Z5448⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z5566,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u96 Z1440 96),Z7659,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2359 48),Z3619⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z5736,(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,(R u96 Z1645 96),(R u49 Z2700 49),Z3873⟩,⟨⟨Z991,Z6859,Z991,Z991⟩,Z1924,(R Z2998 u114 114),Z4995⟩,⟨⟨Z1164,(R (R (R (R Z7242 u10 10) u25 25) u74 74) u89 89),Z1164,Z1164⟩,(R u112 Z2076 112),(R Z3262 u128 128),Z5173⟩⟩,⟨⟨⟨Z178,Z5610,Z178,Z178⟩,⟨Z1507,(R (R Z7700 u25 25) u89 89),Z1507,Z1507⟩,(R u48 Z2402 48),Z3670⟩,⟨⟨(R (R Z617 u74 74) u80 80),Z5801,(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,Z1770,(R Z2786 u114 114),Z4758⟩,⟨⟨Z1029,(R (R Z7096 u25 25) u89 89),Z1029,Z1029⟩,(R Z1972 u70 70),Z3081,Z5035⟩,⟨⟨Z1193,Z7491,Z1193,Z1193⟩,(R (R Z2187 u74 74) u105 105),Z3382,Z5320⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z5637,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,⟨(R u96 Z1547 96),(R (R Z7725 u25 25) u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3761⟩,⟨⟨(R u77 (R u75 Z763 75) 77),Z5868,(R u77 (R u75 Z763 75) 77),(R u77 (R u75 Z763 75) 77)⟩,Z1834,Z2840,Z4839⟩,⟨⟨(R Z1089 u81 81),Z7133,(R Z1089 u81 81),(R Z1089 u81 81)⟩,Z2002,Z3125,Z5092⟩,⟨⟨(R u96 Z1236 96),(R (R Z7578 u25 25) u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2253 48),Z3456,Z5398⟩⟩,⟨⟨⟨Z335,Z5675,Z335,Z335⟩,(R u32 Z1581 32),Z2673,Z3821⟩,⟨⟨Z936,Z6814,Z936,Z936⟩,Z1869,(R u121 (R u113 Z2921 113) 121),Z4930⟩,⟨⟨Z1126,(R (R Z7211 u10 10) u74 74),Z1126,Z1126⟩,Z2028,Z3193,Z5128⟩,⟨⟨(R Z1382 u25 25),Z7629,(R Z1382 u25 25),(R Z1382 u25 25)⟩,(R u41 Z2306 41),Z3524,Z5468⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z5575,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u96 Z1450 96),Z7677,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2363 48),Z3639⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z5746,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z2755 u50 50),Z3878⟩,⟨⟨Z999,(R (R (R (R Z7042 u10 10) u25 25) u74 74) u89 89),Z999,Z999⟩,Z1932,(R (R Z3023 u51 51) u57 57),Z5007⟩,⟨⟨Z1177,(R (R (R (R Z7246 u10 10) u25 25) u74 74) u89 89),Z1177,Z1177⟩,(R u41 (R u9 Z2096 9) 41),Z3328,Z5182⟩⟩,⟨⟨⟨Z183,Z5616,Z183,Z183⟩,⟨Z1519,(R (R Z7704 u25 25) u89 89),Z1519,Z1519⟩,(R u48 Z2409 48),Z3680⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z5810,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),Z2797,Z4789⟩,⟨⟨Z1037,Z7106,Z1037,Z1037⟩,(R Z1976 u70 70),Z3093,Z5041⟩,⟨⟨Z1198,(R (R Z7516 u25 25) u89 89),Z1198,Z1198⟩,(R u41 Z2203 41),Z3390,Z5343⟩⟩,⟨⟨⟨(R u6 Z263 6),Z5645,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u96 Z1557 96),(R (R Z7729 u25 25) u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2477 112),Z3765⟩,⟨⟨Z883,Z6738,Z883,Z883⟩,Z1848,(R Z2865 u64 64),Z4871⟩,⟨⟨(R (R Z1094 u81 81) u117 117),Z7141,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,Z2009,Z3134,Z5097⟩,⟨⟨(R u96 Z1244 96),(R (R Z7583 u25 25) u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 Z2269 112),Z3489,Z5411⟩⟩,⟨⟨⟨Z347,Z5692,Z347,Z347⟩,(R u96 Z1601 96),(R (R Z2677 u114 114) u115 115),Z3826⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z6829 u25 25) u89 89),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,Z1879,Z2946,Z4960⟩,⟨⟨Z1139,(R (R Z7219 u10 10) u74 74),Z1139,Z1139⟩,(R u48 Z2045 48),(R Z3207 u128 128),Z5136⟩,⟨⟨Z1395,(R (R Z7637 u25 25) u89 89),Z1395,Z1395⟩,(R u77 Z2330 77),Z3566,Z5488⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18901 ok18901)
