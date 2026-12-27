import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s36751 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424597) (lf 1125990074984284196) (lf 57349)) (node (lf 8486322024707295297670) (lf 8043555121041219354652) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1736904) (lf 17248141326) (lf 1736904) (lf 1736904)) (node (lf 1892515) (lf 115458116829196) (lf 1892515) (lf 1892515))) (node (node (lf 13624254603) (lf 900809545336029200) (lf 108859033976902) (lf 13624254603)) (node (lf 61027123585067) (lf 8855419032465845207080) (lf 61027123585067) (lf 61027123585067)) (node (lf 14832738445) (lf 1157562554194542628) (lf 14832738445) (lf 14832738445)) (node (lf 138555110080692) (lf 6567779558648170446862) (lf 138555110080692) (lf 138555110080692))) (node (node (lf 7674566190327676371080) (lf 963862690173468712) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12148170917) (lf 9371900852629469298742) (lf 12148170917) (lf 12148170917)) (node (lf 1745107) (lf 5460866824533992112136) (lf 1745107) (lf 1745107)) (node (lf 69827243729007) (lf 7305649324896429572116) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 10478164998020239958028) (lf 963883580894396494) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 4094124077) (lf 9371927887421373104206) (lf 4094124077) (lf 4094124077)) (node (lf 16846119115) (lf 9076545756577952743432) (lf 16846119115) (lf 16846119115)) (node (lf 3490079) (lf 108863597101106) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483101701) (lf 3244399) (lf 91266847932454) (lf 2483101701)) (node (lf 101716168319113) (lf 7527046288075924013086) (lf 101716168319113) (lf 101716168319113)) (node (lf 1035945575865450695) (lf 141296774529038) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 66528037642313) (lf 6567806579146423091212) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112709673787531) (lf 819744752580083736) (lf 1126015363751723090) (lf 112709673787531)) (node (lf 855780147877691534) (lf 9372062976718496792620) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 122609439662223) (lf 891806195512819754) (lf 122609439662223) (lf 122609439662223)) (node (lf 136905775308983) (lf 7453250295785603809294) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 46731190542357) (lf 900815593925050414) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968418983) (lf 9371846811632964010042) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415303) (lf 6124958618387998687240) (lf 135804250415303) (lf 135804250415303)) (node (lf 1056889) (lf 765693307493105684) (lf 1056889) (lf 1056889))) (node (node (lf 999903581619609742) (lf 1135039058432458864) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12684992669) (lf 9298239996915272777818) (lf 12684992669) (lf 12684992669)) (node (lf 16980353229) (lf 7453376393276635529224) (lf 16980353229) (lf 16980353229)) (node (lf 3260715) (lf 135253487173706) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13356032135) (lf 3424633) (lf 945849387216158762) (lf 13356032135)) (node (lf 96218878664843) (lf 8855220874082240544808) (lf 96218878664843) (lf 96218878664843)) (node (lf 972891882211819656) (lf 11141390374) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 138554573144236) (lf 909804097522712588) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 43433863667727) (lf 810737553593761820) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879686289) (lf 9371864819434403758126) (lf 11879686289) (lf 11879686289)) (node (lf 7583965201) (lf 141299190399026) (lf 7583965201) (lf 7583965201)) (node (lf 16712130777) (lf 891790798927478798) (lf 16712130777) (lf 16712130777))) (node (node (lf 10330573028833030774792) (lf 963869287243235380) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 3825541145) (lf 9150666026733141884986) (lf 3825541145) (lf 3825541145)) (node (lf 5973385289) (lf 7453151213295266594824) (lf 5973385289) (lf 5973385289)) (node (lf 3449251) (lf 9076743921558627172372) (lf 3449251) (lf 3449251))) (node (node (lf 3020234789) (lf 7379481334988652527632) (lf 3020234789) (lf 3020234789)) (node (lf 17114325179) (lf 17248092168) (lf 17114325179) (lf 17114325179)) (node (lf 14967070879) (lf 1107960283043577864) (lf 14967070879) (lf 14967070879)) (node (lf 3350935) (lf 7748380198661611896868) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110512261243017) (lf 3539325) (lf 9076707909254282559538) (lf 110512261243017)) (node (lf 95119232770189) (lf 7896107275837910876200) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 2105448) (lf 1679437) (lf 1679437)) (node (lf 2056435) (lf 666610817558544398) (lf 2056435) (lf 2056435))) (node (node (lf 7600770206283894702214) (lf 954852741804097566) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 102816619585683) (lf 9371765743541136310324) (lf 102816619585683) (lf 102816619585683)) (node (lf 1522266157846519826) (lf 1157560357721391178) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 9372081034555501134042) (lf 1125977980356378638) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 14698127499) (lf 900822190994817082) (lf 14698127499) (lf 14698127499)) (node (lf 67623924949035) (lf 9372026963314640552008) (lf 67623924949035) (lf 67623924949035)) (node (lf 9150562459341049888920) (lf 137448081276936) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3457297) (lf 97867675353126) (lf 3457297) (lf 3457297))) (node (node (lf 1324083581899038726) (lf 9371648634557661675544) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 1564833) (lf 1157515273583230988) (lf 1564833) (lf 1564833)) (node (lf 1827033) (lf 6124985642184786214924) (lf 1827033) (lf 1827033)) (node (lf 3490121) (lf 801730901007810596) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 155655) (lf 3391835) (lf 765703203097755686) (lf 155655)) (node (lf 22542605918217) (lf 9371765730346996776988) (lf 22542605918217) (lf 22542605918217)) (node (lf 47834057990151) (lf 765700456868823054) (lf 47834057990151) (lf 47834057990151)) (node (lf 133056612319394) (lf 137448349712396) (lf 133056612319394) (lf 133056612319394))) (node (node (lf 1400971) (lf 963859940119330832) (lf 945866979402203210) (lf 1400971)) (node (lf 97318524510375) (lf 9298239969427482083368) (lf 97318524510375) (lf 97318524510375)) (node (lf 61028197556295) (lf 1157533967026012198) (lf 61028197556295) (lf 61028197556295)) (node (lf 2023543) (lf 738668411596603406) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 1134999476013858856) (lf 1204243) (lf 1204243)) (node (lf 12416622741) (lf 8855419040162426601526) (lf 12416622741) (lf 12416622741)) (node (lf 14564368533) (lf 6272523563778688778248) (lf 14564368533) (lf 14564368533)) (node (lf 115457138711701987074490430) (lf 738671710131486740) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 12684861581) (lf 1135020366734786638) (lf 12684861581) (lf 12684861581)) (node (lf 4094074909) (lf 9372062995410194464846) (lf 4094074909) (lf 4094074909)) (node (lf 8389369947) (lf 7748398197666958622728) (lf 8389369947) (lf 8389369947)) (node (lf 3162407) (lf 11946278962) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3375473) (lf 7748434245155675324458) (lf 1105927)) (node (lf 828759099802173576) (lf 8855220868584682405918) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1035945575865442438) (lf 10805739540) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 2056427) (lf 9076563773175485513740) (lf 2056427) (lf 2056427))) (node (node (lf 112710479126669) (lf 927831143637172248) (lf 1126035154961088622) (lf 112710479126669)) (node (lf 3288719377) (lf 8855256906177794457646) (lf 3288719377) (lf 3288719377)) (node (lf 999913480378728590) (lf 945849391041364010) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 135805189939383) (lf 9076563774274997141518) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 46732801122309) (lf 963865988708352046) (lf 46732801122309) (lf 46732801122309)) (node (lf 1107989974287311026) (lf 8855364999165921312826) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 135804653068487) (lf 7453124191697502322696) (lf 135804653068487) (lf 135804653068487)) (node (lf 2105593) (lf 801722104914788372) (lf 2105593) (lf 2105593))) (node (node (lf 270353) (lf 1144052854756982908) (lf 270353) (lf 270353)) (node (lf 4228341815) (lf 9372081016405773746266) (lf 4228341815) (lf 4228341815)) (node (lf 6376087639) (lf 9224263824355973709832) (lf 6376087639) (lf 6376087639)) (node (lf 3506477) (lf 135254024044626) (lf 3506477) (lf 3506477)))) (node (node (node (lf 40133852274697) (lf 3539321) (lf 1125993373519118378) (lf 40133852274697)) (node (lf 6862972516324592599178) (lf 7379517376979811090472) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1486237360290627659) (lf 17248370730) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 69826572574799) (lf 9224317869750525509644) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 87420906365067) (lf 954852741669879836) (lf 87420906365067) (lf 87420906365067)) (node (lf 16174686353) (lf 9150512897748741242926) (lf 16174686353) (lf 16174686353)) (node (lf 14027448465) (lf 909835987185123398) (lf 14027448465) (lf 14027448465)) (node (lf 2056315) (lf 909805197034340366) (lf 2056315) (lf 2056315))) (node (node (lf 119309428007049) (lf 1144013272338382900) (lf 119309428007049) (lf 119309428007049)) (node (lf 12416639145) (lf 9372062984415078187066) (lf 12416639145) (lf 12416639145)) (node (lf 5973286937) (lf 9076464691784659927048) (lf 5973286937) (lf 5973286937)) (node (lf 3383707) (lf 1107966880113344532) (lf 3383707) (lf 3383707))) (node (node (lf 3020201989) (lf 8855220860888101011472) (lf 3020201989) (lf 3020201989)) (node (lf 12819226783) (lf 1157536164036034568) (lf 12819226783) (lf 12819226783)) (node (lf 17114587343) (lf 78074720927756) (lf 17114587343) (lf 17114587343)) (node (lf 3473729) (lf 9224119724561060380708) (lf 3473729) (lf 3473729)))) (node (node (node (lf 900812294652502150) (lf 3441023) (lf 97863917699122) (lf 900812294652502150)) (node (lf 11879686309) (lf 9298059825442386935848) (lf 11879686309) (lf 11879686309)) (node (lf 14027432139) (lf 16510099574) (lf 14027432139) (lf 14027432139)) (node (lf 16577880275) (lf 91268994875406) (lf 16577880275) (lf 16577880275))) (node (node (lf 7600842271574514024582) (lf 1116982328389730334) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8929061901273685835922) (lf 9372080995515052818484) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1089990970954121427) (lf 141301337882706) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 9298289549712696230074) (lf 93468420816916) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698143883) (lf 1116994973108994106) (lf 14698143883) (lf 14698143883)) (node (lf 12685107371) (lf 9371873843126332932172) (lf 12685107371) (lf 12685107371)) (node (lf 12765696389844770185298) (lf 7305649318299359805448) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3424537) (lf 11140923430) (lf 3424537) (lf 3424537))) (node (node (lf 96218610196615) (lf 9371720692151699734552) (lf 96218610196615) (lf 96218610196615)) (node (lf 1548449) (lf 1157518572118163468) (lf 1548449) (lf 1548449)) (node (lf 1810649) (lf 7453151215494289850380) (lf 1810649) (lf 1810649)) (node (lf 3260747) (lf 891802893152731172) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 801732000519438374) (lf 1204359)) (node (lf 57727112224777) (lf 9371846795140289593372) (lf 57727112224777) (lf 57727112224777)) (node (lf 1468220762757849094) (lf 1157533965415399438) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 15503777959) (lf 7453223273088327909388) (lf 15503777959) (lf 15503777959))) (node (node (lf 24740957921293) (lf 1134996725959720976) (lf 1107996566927245386) (lf 24740957921293)) (node (lf 96218744414351) (lf 9372080988917983051816) (lf 96218744414351) (lf 96218744414351)) (node (lf 61029271330887) (lf 141298385092646) (lf 61029271330887) (lf 61029271330887)) (node (lf 69826975031351) (lf 7305658328797149446158) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1220755) (lf 837764099630121004) (lf 1220755) (lf 1220755)) (node (lf 1499191) (lf 9150666024534118629430) (lf 1499191) (lf 1499191)) (node (lf 1745045) (lf 7748263089678137262088) (lf 1745045) (lf 1745045)) (node (lf 140204310257855) (lf 6567788569145960087572) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1288063580436160526) (lf 1080981569252753494) (lf 1288063580436160526) (lf 1288063580436160526)) (node (lf 8389107741) (lf 9372062998708729348180) (lf 8389107741) (lf 8389107741)) (node (lf 8389369933) (lf 9224137723566407106568) (lf 8389369933) (lf 8389369933)) (node (lf 3309863) (lf 115462009143366) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617368583) (lf 3482023) (lf 9224173771055123808298) (lf 2617368583)) (node (lf 25841543503883) (lf 9372026940224896368670) (lf 25841543503883) (lf 25841543503883)) (node (lf 12101532535098593320968) (lf 1157533965818052628) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 16846250155) (lf 7748434228663000907788) (lf 16846250155) (lf 16846250155))) (node (node (lf 918820095555379338) (lf 1080953530968047640) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 3288670225) (lf 8855274920576303972398) (lf 3288670225) (lf 3288670225)) (node (lf 5436465229) (lf 141298653528106) (lf 5436465229) (lf 5436465229)) (node (lf 9150697582724241866934) (lf 7748434229762512535566) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 117110136316053) (lf 1135002774548742190) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515577) (lf 8043744288718243676218) (lf 1515577) (lf 1515577)) (node (lf 1108004270019068102) (lf 9076437670186895654920) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3219847) (lf 891794097462362132) (lf 3219847) (lf 3219847))) (node (node (lf 1319057) (lf 9371630615761105649680) (lf 1319057) (lf 1319057)) (node (lf 4228309023) (lf 9372081032898448162936) (lf 4228309023) (lf 4228309023)) (node (lf 8523604055) (lf 9076707886164538376200) (lf 8523604055) (lf 8523604055)) (node (lf 3277107) (lf 16778215528) (lf 3277107) (lf 3277107)))) (node (node (node (lf 92918464454791) (lf 3277179) (lf 7748524321546269409330) (lf 92918464454791)) (node (lf 1417261) (lf 9371765736944066543656) (lf 1417261) (lf 1417261)) (node (lf 120410416455883) (lf 17248600134) (lf 120410416455883) (lf 120410416455883)) (node (lf 1648379043718479918) (lf 1107962482066833420) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 96217938927759) (lf 774708756708950046) (lf 96217938927759) (lf 96217938927759)) (node (lf 32439150206995) (lf 9150548926545760272430) (lf 32439150206995) (lf 32439150206995)) (node (lf 16174948553) (lf 141300532625478) (lf 16174948553) (lf 16174948553)) (node (lf 69827243499579) (lf 945833994053369870) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 972878685320454280) (lf 927841589735833654) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12416622745) (lf 9371873840927309676616) (lf 12416622745) (lf 12416622745)) (node (lf 16711885015) (lf 93467615510536) (lf 16711885015) (lf 16711885015)) (node (lf 3244301) (lf 108862657576996) (lf 3244301) (lf 3244301))) (node (node (lf 94569275629730) (lf 7600959357463881646096) (lf 94569275629730) (lf 94569275629730)) (node (lf 516153) (lf 88519813742600) (lf 516153) (lf 516153)) (node (lf 778329) (lf 7453124193896525578252) (lf 778329) (lf 778329)) (node (lf 3211591) (lf 765702103586127908) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2885787659) (lf 734170311808974864) (lf 7748542346939895201862) (lf 2885787659)) (node (lf 12684992653) (lf 8855364989270316662824) (lf 12684992653) (lf 12684992653)) (node (lf 13758980237) (lf 1157516374705487908) (lf 13758980237) (lf 13758980237)) (node (lf 16309182643) (lf 111060204470286) (lf 16309182643) (lf 16309182643))) (node (node (lf 82209907429036952849072140) (lf 783718705078321192) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 29140480991253) (lf 9371783759039157452854) (lf 29140480991253) (lf 29140480991253)) (node (lf 1089990970954113170) (lf 10805428328) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 14020102025499227422780) (lf 115458653700116) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 837756402579685514) (lf 1080973872671359048) (lf 837756402579685514) (lf 837756402579685514)) (node (lf 16845889723) (lf 9372081008709192351820) (lf 16845889723) (lf 16845889723)) (node (lf 138003676356819) (lf 738665113061720072) (lf 138003676356819) (lf 138003676356819)) (node (lf 3375389) (lf 97867943788586) (lf 3375389) (lf 3375389))) (node (node (lf 127004935774343) (lf 9371864807339775852568) (lf 127004935774343) (lf 127004935774343)) (node (lf 2105529) (lf 1157536164304470028) (lf 2105529) (lf 2105529)) (node (lf 1777873) (lf 9076464693983683182604) (lf 1777873) (lf 1777873)) (node (lf 3490125) (lf 909817292064899108) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335443) (lf 3490145) (lf 945847188192903206) (lf 1335443)) (node (lf 101716168335525) (lf 9372026939125384740892) (lf 101716168335525) (lf 101716168335525)) (node (lf 127008023060679) (lf 88520216346638) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584161833) (lf 6567788564747913576460) (lf 7584161833) (lf 7584161833))) (node (node (lf 80999653353768227677749252) (lf 756694357796782104) (lf 9224480033421971603530) (lf 80999653353768227677749252)) (node (lf 855780697969082534) (lf 9371873825534146887724) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 114912858267791) (lf 1157560355305472038) (lf 114912858267791) (lf 114912858267791)) (node (lf 140204444672215) (lf 747675610851360782) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1728659) (lf 1080958479508570156) (lf 1728659) (lf 1728659)) (node (lf 135802102669491) (lf 9372080996614564446262) (lf 135802102669491) (lf 135802102669491)) (node (lf 65427317907539) (lf 9224002615577585745928) (lf 65427317907539) (lf 65427317907539)) (node (lf 1153061708849987774) (lf 9076545763175022510100) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 10551960982613844549646) (lf 1080983768276009050) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 16980091067) (lf 9150666042126304673878) (lf 16980091067) (lf 16980091067)) (node (lf 14832853149) (lf 801715507442368520) (lf 14832853149) (lf 14832853149)) (node (lf 3522857) (lf 137452242026566) (lf 3522857) (lf 3522857)))) (node (node (node (lf 11208302727) (lf 3252619) (lf 7748542331546732412970) (lf 11208302727)) (node (lf 1342097980676988938) (lf 7379481348182792060968) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 114912455614601) (lf 141297177182228) (lf 114912455614601) (lf 114912455614601)) (node (lf 16980517037) (lf 7748524300655548481548) (lf 16980517037) (lf 16980517037))) (node (node (lf 1171471) (lf 734173611149213724) (lf 1171471) (lf 1171471)) (node (lf 11879702697) (lf 7896107279136445759534) (lf 11879702697) (lf 11879702697)) (node (lf 7583965261) (lf 1157562554597195818) (lf 7583965261) (lf 7583965261)) (node (lf 13872528070710259417144) (lf 9224173755661961019406) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 954862087250813074) (lf 900818892459933748) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8120639543) (lf 9371909862027747311674) (lf 8120639543) (lf 8120639543)) (node (lf 5973401685) (lf 6124985639985762959368) (lf 5973401685) (lf 5973401685)) (node (lf 3318163) (lf 9076707892761608142868) (lf 3318163) (lf 3318163))) (node (node (lf 1466531) (lf 7895918111459421437968) (lf 1466531) (lf 1466531)) (node (lf 8523341855) (lf 1157502079175065608) (lf 8523341855) (lf 8523341855)) (node (lf 8523603999) (lf 9224317867551502254088) (lf 8523603999) (lf 8523603999)) (node (lf 3506485) (lf 6272640672762163413028) (lf 3506485) (lf 3506485)))) (node (node (node (lf 110512261111943) (lf 3416479) (lf 9224263847445717893170) (lf 110512261111943)) (node (lf 90671650296583557193433100) (lf 9150422822457658785832) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 981897982156300426) (lf 14094180434) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 111225898279995991730552880) (lf 6567707501054132387854) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 96217938911367) (lf 837759151492251678) (lf 96217938911367) (lf 96217938911367)) (node (lf 1378133375436873746) (lf 9150666020136072118318) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 1728595) (lf 1157540566511796298) (lf 1728595) (lf 1728595)) (node (lf 140204713140411) (lf 78072708399118) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 14698143901) (lf 1080963977066709046) (lf 14698143901) (lf 14698143901)) (node (lf 16711622809) (lf 9371909869724328706120) (lf 16711622809) (lf 16711622809)) (node (lf 14564368537) (lf 115457848393736) (lf 14564368537) (lf 14564368537)) (node (lf 3293455) (lf 11006754852) (lf 3293455) (lf 3293455))) (node (node (lf 30239724216359) (lf 9371873810140984098832) (lf 30239724216359) (lf 30239724216359)) (node (lf 96718788214909369626001440) (lf 725157614727577612) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 761945) (lf 9076437672385918910476) (lf 761945) (lf 761945)) (node (lf 3342663) (lf 7305712384087305895972) (lf 3342663) (lf 3342663)))) (node (node (node (lf 5033517067) (lf 783715955024183312) (lf 9224281872839343685702) (lf 5033517067)) (node (lf 61026184060971) (lf 9371900844932887904296) (lf 61026184060971) (lf 61026184060971)) (node (lf 14027432077) (lf 141298250874916) (lf 14027432077) (lf 14027432077)) (node (lf 16980582581) (lf 135249460641806) (lf 16980582581) (lf 16980582581))) (node (node (lf 114908697059469) (lf 900812295390167080) (lf 114908697059469) (lf 114908697059469)) (node (lf 101716973740181) (lf 9371864823832450269238) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544200349672429731860) (lf 141303753916526) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16980598973) (lf 137448886583316) (lf 16980598973) (lf 16980598973))) (node (node (lf 981886983818330250) (lf 927853684363739212) (lf 981886983818330250) (lf 981886983818330250)) (node (lf 16845856939) (lf 9298122896727891165262) (lf 16845856939) (lf 16845856939)) (node (lf 16846151899) (lf 7305658325498614562824) (lf 16846151899) (lf 16846151899)) (node (lf 3359007) (lf 11409358890) (lf 3359007) (lf 3359007))) (node (node (lf 6715398561535624495238) (lf 9372026936926361485336) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 9445588753034933305504) (lf 141296640311308) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1712289) (lf 93467883945996) (lf 1712289) (lf 1712289)) (node (lf 3293523) (lf 90167336304676) (lf 3293523) (lf 3293523)))))) (node (node (node (node (node (lf 90117) (lf 3490133) (lf 6567806593440074252326) (lf 90117)) (node (lf 1384489) (lf 9371720694350722990108) (lf 1384489) (lf 1384489)) (node (lf 1736908) (lf 738668412871671822) (lf 1736908) (lf 1736908)) (node (lf 1990891) (lf 9396092940) (lf 1990891) (lf 1990891))) (node (node (lf 1171595) (lf 918823943845543952) (lf 1126008766681907270) (lf 1171595)) (node (lf 61026049810447) (lf 9298140890235679752232) (lf 61026049810447) (lf 61026049810447)) (node (lf 1695823) (lf 765703206922960934) (lf 1695823) (lf 1695823)) (node (lf 136355683926196) (lf 7305649321597894688782) (lf 136355683926196) (lf 136355683926196))) (node (node (lf 7674638256168252850316) (lf 981877088682983464) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12148170901) (lf 8855401025763917086774) (lf 12148170901) (lf 12148170901)) (node (lf 14295916693) (lf 76974940848136) (lf 14295916693) (lf 14295916693)) (node (lf 115457138711704186634747998) (lf 7453223277486374420500) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 85837127663781805736230924) (lf 981897979403911246) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4094124061) (lf 9150666037728258162766) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956933029675210) (lf 6567806576947399835656) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522847) (lf 111062620389426) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 1107976775717994534) (lf 1409392645)) (node (lf 828759099802173604) (lf 7600833264370896437278) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 963883583378350214) (lf 1157560353694859278) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 66528037642281) (lf 7453250294686092181516) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 95118293049483) (lf 837759151089598488) (lf 135247849963624) (lf 95118293049483)) (node (lf 1450033) (lf 6863008546213539004462) (lf 1450033) (lf 1450033)) (node (lf 999913480378728646) (lf 1157533967294447658) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 135805995245751) (lf 7748398200965493506062) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 29138736029701) (lf 918829992434565166) (lf 29138736029701) (lf 29138736029701)) (node (lf 135802505322663) (lf 8855355991966666555450) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976631495) (lf 6272532570977943535624) (lf 122609976631495) (lf 122609976631495)) (node (lf 1056881) (lf 7305712375291212873748) (lf 1056881) (lf 1056881))) (node (node (lf 270367) (lf 1144046257687216240) (lf 270367) (lf 270367)) (node (lf 16980091053) (lf 9372026973210245202010) (lf 16980091053) (lf 16980091053)) (node (lf 14832738461) (lf 7748524298456525225992) (lf 14832738461) (lf 14832738461)) (node (lf 3309867) (lf 137452510462026) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122313) (lf 3449251) (lf 945849387618811946) (lf 1122313)) (node (lf 102815948431499) (lf 9150368779262130241576) (lf 102815948431499) (lf 102815948431499)) (node (lf 1663051) (lf 17248337958) (lf 1663051) (lf 1663051)) (node (lf 131957100478636) (lf 909804097925365772) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 81605370651179753903570950) (lf 819744752848519196) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 16174686381) (lf 7896134300734210031662) (lf 16174686381) (lf 16174686381)) (node (lf 14027448525) (lf 141299190448178) (lf 14027448525) (lf 14027448525)) (node (lf 16712130745) (lf 9076689875064563744782) (lf 16712130745) (lf 16712130745))) (node (node (lf 84628054252200188107194376) (lf 981883685752750132) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8120639529) (lf 9298239979323086733370) (lf 8120639529) (lf 8120639529)) (node (lf 8120901717) (lf 7748299118475156291592) (lf 8120901717) (lf 8120901717)) (node (lf 3482023) (lf 81371243282452) (lf 3482023) (lf 3482023))) (node (node (lf 3557105701) (lf 7527055287578597376016) (lf 3557105701) (lf 3557105701)) (node (lf 12819292335) (lf 765700456466169864) (lf 12819292335) (lf 12819292335)) (node (lf 14967038159) (lf 1125974681821495304) (lf 14967038159) (lf 14967038159)) (node (lf 3375425) (lf 747687705076613156) (lf 3375425) (lf 3375425)))) (node (node (node (lf 756688309946753158) (lf 3359103) (lf 9224281861844227407922) (lf 756688309946753158)) (node (lf 11611234469) (lf 8043681228427855724584) (lf 11611234469) (lf 11611234469)) (node (lf 44535388921869) (lf 1319022) (lf 44535388921869) (lf 44535388921869)) (node (lf 1990867) (lf 9076464695083194810382) (lf 1990867) (lf 1990867))) (node (node (lf 7600842263877932630150) (lf 963859941058854942) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8929061901273753084066) (lf 8855274923874838855732) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 120410953392339) (lf 1157562556744679498) (lf 120410953392339) (lf 120410953392339)) (node (lf 9372081034555501134010) (lf 9224480000436622770190) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 14698373277) (lf 927843788759089210) (lf 14698373277) (lf 14698373277)) (node (lf 11585104751533025091634) (lf 9298276015816687157320) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1794139) (lf 6125057697579801018376) (lf 1794139) (lf 1794139)) (node (lf 3490065) (lf 108862791794726) (lf 3490065) (lf 3490065))) (node (node (lf 1324087979945549830) (lf 6420178589958019465240) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 2105535) (lf 747686058225090572) (lf 2105535) (lf 2105535)) (node (lf 1827025) (lf 6272559594774731063308) (lf 1827025) (lf 1827025)) (node (lf 3162443) (lf 9224173767756588924964) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 155659) (lf 3473755) (lf 7305712385186817523750) (lf 155659)) (node (lf 57727112241189) (lf 8855274910680699322396) (lf 57727112241189) (lf 57727112241189)) (node (lf 1468220762757857351) (lf 1157518572252381198) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 860197) (lf 6272631652368769122316) (lf 860197) (lf 860197))) (node (node (lf 1663115) (lf 981874338628845584) (lf 945866979804856394) (lf 1663115)) (node (lf 97318524510351) (lf 9372026945722454507560) (lf 97318524510351) (lf 97318524510351)) (node (lf 43435743043599) (lf 909818394999078950) (lf 43435743043599) (lf 43435743043599)) (node (lf 69827109511255) (lf 9076536752677232869390) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 3422724115) (lf 1144006675268616232) (lf 3422724115) (lf 3422724115)) (node (lf 12685058213) (lf 9150566945342316298294) (lf 12685058213) (lf 12685058213)) (node (lf 14564368533) (lf 6567671468958578475016) (lf 14564368533) (lf 14564368533)) (node (lf 140204578889951) (lf 9076536755975767752724) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 14832345229) (lf 1144027565989544014) (lf 14832345229) (lf 14832345229)) (node (lf 8389107765) (lf 9372081009808703979598) (lf 8389107765) (lf 8389107765)) (node (lf 6241820749) (lf 765686710423339016) (lf 6241820749) (lf 6241820749)) (node (lf 3211559) (lf 135251876560946) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1006706695) (lf 3408241) (lf 801734199140040746) (lf 1006706695)) (node (lf 828759099802157192) (lf 9371729702649489375262) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1646665) (lf 9933168660) (lf 1646665) (lf 1646665)) (node (lf 1925323) (lf 9224137725765430362124) (lf 1925323) (lf 1925323))) (node (node (lf 112711552868493) (lf 954852741401444376) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703087) (lf 9150404811357684154414) (lf 7583703087) (lf 7583703087)) (node (lf 999913480378695822) (lf 1157540564364312618) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 9372063017957968363734) (lf 9224137726864941989902) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 99516339626131) (lf 981880387217866798) (lf 99516339626131) (lf 99516339626131)) (node (lf 1107986675685277862) (lf 9298086856935755857978) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9076798002144061571270) (lf 7748272096877392019464) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105585) (lf 7453376399873705295892) (lf 2105585) (lf 2105585))) (node (node (lf 1319071) (lf 5829855753602429288464) (lf 1319071) (lf 1319071)) (node (lf 4228341791) (lf 9298276037806919712880) (lf 4228341791) (lf 4228341791)) (node (lf 6376087631) (lf 7748542312855034740744) (lf 6376087631) (lf 6376087631)) (node (lf 3162419) (lf 137453047332946) (lf 3162419) (lf 3162419)))) (node (node (node (lf 40134926016521) (lf 3187075) (lf 1107978974741250090) (lf 40134926016521)) (node (lf 8633859947400709554314) (lf 7896026211044618059816) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1486230763086635018) (lf 11946696754) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 69826572574767) (lf 76973196771340) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 113809185431691) (lf 963859940924637212) (lf 113809185431691) (lf 113809185431691)) (node (lf 8855234388183685070992) (lf 9298086850338686091310) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027432137) (lf 1157536168196784198) (lf 14027432137) (lf 14027432137)) (node (lf 69827377979483) (lf 909805197436993550) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 828750302635262088) (lf 837769597188259894) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12416639129) (lf 9372080998813587701818) (lf 12416639129) (lf 12416639129)) (node (lf 8120901657) (lf 9224038644374604775432) (lf 8120901657) (lf 8120901657)) (node (lf 3178761) (lf 91270471270436) (lf 3178761) (lf 3178761))) (node (node (lf 3557072901) (lf 9371729694952907980816) (lf 3557072901) (lf 3557072901)) (node (lf 17114325167) (lf 945830694041690120) (lf 17114325167) (lf 17114325167)) (node (lf 14966972575) (lf 6051171644292049518604) (lf 14966972575) (lf 14966972575)) (node (lf 3506497) (lf 6567806592340562624548) (lf 3506497) (lf 3506497)))) (node (node (node (lf 900812294652559497) (lf 3473791) (lf 1107983372787712050) (lf 900812294652559497)) (node (lf 11879686285) (lf 9371846801737359360040) (lf 11879686285) (lf 11879686285)) (node (lf 14027432139) (lf 17248993398) (lf 14027432139) (lf 14027432139)) (node (lf 16577880243) (lf 93468018163726) (lf 16577880243) (lf 16577880243))) (node (node (lf 1187857) (lf 1134996726899245086) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 8043618185729653817398) (lf 1482805) (lf 1482805)) (node (lf 981902380739747986) (lf 141301337931858) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 9372076526007534436538) (lf 97866467393556) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 14698373279) (lf 1144016570873266234) (lf 14698373279) (lf 14698373279)) (node (lf 16845873339) (lf 9371900864724097204300) (lf 16845873339) (lf 16845873339)) (node (lf 12765696389844770185290) (lf 7453223270889304653832) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3473689) (lf 11140972582) (lf 3473689) (lf 3473689))) (node (node (lf 127005338443943) (lf 7600842268271616311320) (lf 127005338443943) (lf 127005338443943)) (node (lf 2105533) (lf 1157522970164740108) (lf 2105533) (lf 2105533)) (node (lf 1810641) (lf 7748299120674179547148) (lf 1810641) (lf 1810641)) (node (lf 3293515) (lf 891802893555384356) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1335431) (lf 3408225) (lf 7748524314949199642662) (lf 1335431)) (node (lf 89462576903014139050622984) (lf 9371864809538799108124) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 118211393167559) (lf 909815644944941070) (lf 118211393167559) (lf 118211393167559)) (node (lf 135255433986214) (lf 738667312084975628) (lf 135255433986214) (lf 135255433986214))) (node (node (lf 42333143965709) (lf 1144003925214478352) (lf 1126010965705162826) (lf 42333143965709)) (node (lf 105015105904783) (lf 8855274919476792344620) (lf 105015105904783) (lf 105015105904783)) (node (lf 61028197523471) (lf 91266847391777) (lf 61028197523471) (lf 61028197523471)) (node (lf 1684412239320891446) (lf 7453232281387094294542) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 12013707411) (lf 900814494413422636) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 9298239977124063477814) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 630578721601978376) (lf 1761367) (lf 1761367)) (node (lf 1153061709118619870) (lf 7748380189865518874644) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 1288081172622204942) (lf 1117010366271782998) (lf 1288081172622204942) (lf 1288081172622204942)) (node (lf 12685107381) (lf 9372081013107238862932) (lf 12685107381) (lf 12685107381)) (node (lf 8389369885) (lf 7305712368694143107080) (lf 8389369885) (lf 8389369885)) (node (lf 3326247) (lf 13288407110) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764852231) (lf 3506545) (lf 7453376411968333201450) (lf 4764852231)) (node (lf 32438613270539) (lf 9372062969021915398174) (lf 32438613270539) (lf 32438613270539)) (node (lf 14027399367) (lf 1157536164841340948) (lf 14027399367) (lf 14027399367)) (node (lf 15772246187) (lf 801717706465624076) (lf 15772246187) (lf 15772246187))) (node (node (lf 918828891648401546) (lf 1116982327987077144) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7583703081) (lf 9150422825756193669166) (lf 7583703081) (lf 7583703081)) (node (lf 7583965263) (lf 93469293789226) (lf 7583965263) (lf 7583965263)) (node (lf 9372063017957162926262) (lf 801718805977251854) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 117110136348821) (lf 1144009973803499566) (lf 117110136348821) (lf 117110136348821)) (node (lf 3825655861) (lf 8855401027962940342330) (lf 3825655861) (lf 3825655861)) (node (lf 1108007568621101254) (lf 9224011622776840503304) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3227907) (lf 9076689878363098628116) (lf 3227907) (lf 3227907))) (node (node (lf 1351843) (lf 9371648630159615164432) (lf 1351843) (lf 1351843)) (node (lf 8523341879) (lf 17247830049) (lf 8523341879) (lf 8523341879)) (node (lf 6376054815) (lf 9224281838754483224584) (lf 6376054815) (lf 6376054815)) (node (lf 3309875) (lf 16509747310) (lf 3309875) (lf 3309875)))) (node (node (node (lf 110510650499207) (lf 3309947) (lf 891810589734125618) (lf 110510650499207)) (node (lf 26941055131685) (lf 7379535391378320605224) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314784459) (lf 13557309514) (lf 129207314784459) (lf 129207314784459)) (node (lf 1648386740299874350) (lf 1125976880844750860) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 113810124972175) (lf 783715955963707422) (lf 113810124972175) (lf 113810124972175)) (node (lf 32439284424723) (lf 9371909855430677545006) (lf 32439284424723) (lf 32439284424723)) (node (lf 14027399313) (lf 1157560357452955718) (lf 14027399313) (lf 14027399313)) (node (lf 1702428837122097210) (lf 945833994456023054) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 7969822190145161560200) (lf 954863187500105782) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16711622837) (lf 8043744296414825070664) (lf 16711622837) (lf 16711622837)) (node (lf 14564384921) (lf 97865662087176) (lf 14564384921) (lf 14564384921)) (node (lf 3293453) (lf 111061680865316) (lf 3293453) (lf 3293453))) (node (node (lf 98967322140834) (lf 9371846788543219826704) (lf 98967322140834) (lf 98967322140834)) (node (lf 499769) (lf 141296371875848) (lf 499769) (lf 499769)) (node (lf 778321) (lf 7748272099076415275020) (lf 778321) (lf 778321)) (node (lf 3227975) (lf 765702103988781092) (lf 3227975) (lf 3227975)))) (node (node (node (lf 5033271307) (lf 734173610343907344) (lf 909835983359918150) (lf 5033271307)) (node (lf 6936768500368374268044) (lf 9150512894450206359592) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14832738507) (lf 1157533966891794468) (lf 14832738507) (lf 14832738507)) (node (lf 16980533461) (lf 115458251046926) (lf 16980533461) (lf 16980533461))) (node (node (lf 82209907429036952849072136) (lf 810740302842593320) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 11363464596172608782372) (lf 8855337975369133785142) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1744981) (lf 17247879272) (lf 1744981) (lf 1744981)) (node (lf 14020102025499227422780) (lf 9932963860) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 981871590655541386) (lf 1117002669690388552) (lf 981871590655541386) (lf 981871590655541386)) (node (lf 12550824107) (lf 8043744299713359953998) (lf 12550824107) (lf 12550824107)) (node (lf 14967070931) (lf 9076536749378697986056) (lf 14967070931) (lf 14967070931)) (node (lf 3391773) (lf 108863060230186) (lf 3391773) (lf 3391773))) (node (node (lf 100617059360903) (lf 9371873814539030609944) (lf 100617059360903) (lf 100617059360903)) (node (lf 1450145) (lf 1157540562351046668) (lf 1450145) (lf 1450145)) (node (lf 2105561) (lf 9224038646573628030988) (lf 2105561) (lf 2105561)) (node (lf 3195219) (lf 9224281854147646013476) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 89070240874630) (lf 3514795) (lf 945847188595556390) (lf 89070240874630)) (node (lf 92919941079177) (lf 9372062967922403770396) (lf 92919941079177) (lf 92919941079177)) (node (lf 127007083520135) (lf 141296774479886) (lf 127007083520135) (lf 127007083520135)) (node (lf 8121032777) (lf 7748380185467472363532) (lf 8121032777) (lf 8121032777))) (node (node (lf 81000834017446539126980612) (lf 774708756306296856) (lf 115456103743570) (lf 81000834017446539126980612)) (node (lf 792729753094504590) (lf 9371900847131911159852) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 122609439695047) (lf 1157562554328760358) (lf 122609439695047) (lf 122609439695047)) (node (lf 140204444672183) (lf 9076545759876487626766) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14161436819) (lf 810743601377476654) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669479) (lf 8043681238323460374586) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426781003847) (lf 5460875831733246869512) (lf 65426781003847) (lf 65426781003847)) (node (lf 2105473) (lf 6567806583544469602324) (lf 2105473) (lf 2105473))) (node (node (lf 12819095695) (lf 1117012565295038554) (lf 12819095695) (lf 12819095695)) (node (lf 12685058221) (lf 9372026971011221946454) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 801715507845021704) (lf 14832804045) (lf 14832804045)) (node (lf 3162411) (lf 115462277578826) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355786375) (lf 3277175) (lf 909820590197129258) (lf 13355786375)) (node (lf 1342104577746755594) (lf 7600842277067709333544) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 119310502125705) (lf 1157562553120800788) (lf 119310502125705) (lf 119310502125705)) (node (lf 16174915757) (lf 891789699013197836) (lf 16174915757) (lf 16174915757))) (node (node (lf 25840603766799) (lf 756694358065217564) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879702673) (lf 8855337970971087274030) (lf 11879702673) (lf 11879702673)) (node (lf 5436448785) (lf 1157533967831318578) (lf 5436448785) (lf 5436448785)) (node (lf 13872528070710259286072) (lf 7453376396575170412558) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 954862087519248530) (lf 918833290969448500) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3825639465) (lf 8855419042361449857082) (lf 3825639465) (lf 3825639465)) (node (lf 5973401673) (lf 6272559592575707807752) (lf 5973401673) (lf 5973401673)) (node (lf 3326211) (lf 9224281845351552991252) (lf 3326211) (lf 3326211))) (node (node (lf 1351717) (lf 9371702673355143708688) (lf 1351717) (lf 1351717)) (node (lf 12819325111) (lf 725157614459142152) (lf 12819325111) (lf 12819325111)) (node (lf 14967070935) (lf 74774173515784) (lf 14967070935) (lf 14967070935)) (node (lf 3359035) (lf 6567788577942053109796) (lf 3359035) (lf 3359035)))) (node (node (node (lf 92919001391241) (lf 3441021) (lf 7748542335944778924082) (lf 92919001391241)) (node (lf 11068316684945203691532) (lf 9297996775047603634216) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1053955576194228362) (lf 14093918290) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 13577380161131920359472) (lf 7453151216593801478158) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 113810124955783) (lf 900809546275553310) (lf 113810124955783) (lf 113810124955783)) (node (lf 102816619602099) (lf 9298239972726016966702) (lf 102816619602099) (lf 102816619602099)) (node (lf 50033618231379) (lf 111061479784522) (lf 50033618231379) (lf 50033618231379)) (node (lf 139105067163835) (lf 1107963581578412046) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 12550643859) (lf 1116992774085738550) (lf 12550643859) (lf 12550643859)) (node (lf 1531963) (lf 8855419050058031251528) (lf 1531963) (lf 1531963)) (node (lf 16711885001) (lf 9127657480) (lf 16711885001) (lf 16711885001)) (node (lf 3375377) (lf 135250937036836) (lf 3375377) (lf 3375377))) (node (node (lf 25841275035655) (lf 9372026932528314974224) (lf 25841275035655) (lf 25841275035655)) (node (lf 1564861) (lf 666609719321985036) (lf 1564861) (lf 1564861)) (node (lf 729169) (lf 9224011624975863758860) (lf 729169) (lf 729169)) (node (lf 3408201) (lf 7453286336677250744356) (lf 3408201) (lf 3408201)))) (node (node (node (lf 9597722763) (lf 810737552788455440) (lf 945864780378947654) (lf 9597722763)) (node (lf 34637770743847) (lf 8855401018067335692328) (lf 34637770743847) (lf 34637770743847)) (node (lf 14027432077) (lf 141298250924068) (lf 14027432077) (lf 14027432077)) (node (lf 16711852213) (lf 137448483930126) (lf 16711852213) (lf 16711852213))) (node (node (lf 97316511015049) (lf 918826693899681832) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416622771) (lf 7896134305132256542774) (lf 12416622771) (lf 12416622771)) (node (lf 1531274456747122708) (lf 141304022384750) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 16980598973) (lf 6125057704176870785044) (lf 16980598973) (lf 16980598973))) (node (node (lf 981886983952547978) (lf 963882481382768716) (lf 981886983952547978) (lf 981886983952547978)) (node (lf 9224227824150620029098) (lf 9371909873022863589454) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003407855819) (lf 7748380183268449107976) (lf 138003407855819) (lf 138003407855819)) (node (lf 3408159) (lf 11409408042) (lf 3408159) (lf 3408159))) (node (node (lf 8486322024707362447522) (lf 9372062965723380514840) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14295867593) (lf 1157560353560641548) (lf 14295867593) (lf 14295867593)) (node (lf 9445732885817342951584) (lf 97865930522636) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3342675) (lf 1107975676206317604) (lf 3342675) (lf 3342675)))))) (node (node (node (node (node (lf 155653) (lf 3424599) (lf 7453250308979743342630) (lf 155653)) (node (lf 26940786663461) (lf 7600842270470639566876) (lf 26940786663461) (lf 26940786663461)) (node (lf 1630279) (lf 747686058359308302) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 9396142092) (lf 1925283) (lf 1925283))) (node (node (lf 11476787339) (lf 927831143100301328) (lf 1107994367904038982) (lf 11476787339)) (node (lf 34637770711055) (lf 9371927866530652176424) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523139655) (lf 1157518573862993958) (lf 44535523139655) (lf 44535523139655)) (node (lf 138554707181748) (lf 7453223274187839537166) (lf 138554707181748) (lf 138554707181748))) (node (node (lf 7674638256168252850312) (lf 1080956280485314600) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 101716973625493) (lf 9150548930943806783542) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916693) (lf 6051162634893771505672) (lf 14295916693) (lf 14295916693)) (node (lf 115457138711704186634616894) (lf 7748371182666264117268) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10537312397) (lf 1080977171206242382) (lf 10537312397) (lf 10537312397)) (node (lf 8389107771) (lf 9298239990318203011150) (lf 8389107771) (lf 8389107771)) (node (lf 6241869909) (lf 7305676339897124077576) (lf 6241869909) (lf 6241869909)) (node (lf 3178789) (lf 115460666966066) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3309935) (lf 7305712387385840779306) (lf 2483134469)) (node (lf 792726454291169416) (lf 7379481342685233922078) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1035941177416278150) (lf 1157562552718147598) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 62129453998121) (lf 7748398199865981878284) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 112710479093899) (lf 900809545872900120) (lf 137447141654632) (lf 112710479093899)) (node (lf 3288719405) (lf 7600878309163263246382) (lf 3288719405) (lf 3288719405)) (node (lf 8191291231262545068174) (lf 909820594022334506) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140204310323383) (lf 765690008958222350) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 46732801155093) (lf 927837191689322542) (lf 46732801155093) (lf 46732801155093)) (node (lf 855785096552530086) (lf 9371864826031473524794) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 135804653068499) (lf 6567680476157833232392) (lf 135804653068499) (lf 135804653068499)) (node (lf 2105599) (lf 7453286327881157722132) (lf 2105599) (lf 2105599))) (node (node (lf 270365) (lf 1135043456478969976) (lf 270365) (lf 270365)) (node (lf 16980091037) (lf 9298276025712291807322) (lf 16980091037) (lf 16980091037)) (node (lf 16980353181) (lf 891787499989942280) (lf 16980353181) (lf 16980353181)) (node (lf 3326251) (lf 14093713490) (lf 3326251) (lf 3326251)))) (node (node (node (lf 22541129293829) (lf 3473785) (lf 93465871188010) (lf 22541129293829)) (node (lf 129205167038635) (lf 9297942731852075089960) (lf 129205167038635) (lf 129205167038635)) (node (lf 50033081294923) (lf 11408850977) (lf 50033081294923) (lf 50033081294923)) (node (lf 138554170245292) (lf 945832894541742092) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 81605370723237347941498886) (lf 918823944650850332) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11879653521) (lf 8043708253324154880046) (lf 11879653521) (lf 11879653521)) (node (lf 14027448521) (lf 1157560356110778418) (lf 14027448521) (lf 14027448521)) (node (lf 16711884985) (lf 9224263827654508593166) (lf 16711884985) (lf 16711884985))) (node (node (lf 101715094446217) (lf 1080962877555081268) (lf 101715094446217) (lf 101715094446217)) (node (lf 8120639513) (lf 9372026955618059157562) (lf 8120639513) (lf 8120639513)) (node (lf 5973385241) (lf 666607518621007880) (lf 5973385241) (lf 5973385241)) (node (lf 3514795) (lf 1107966880113295380) (lf 3514795) (lf 3514795))) (node (node (lf 2751766533) (lf 7600842263873569800208) (lf 2751766533) (lf 2751766533)) (node (lf 12819292319) (lf 1157533965012746248) (lf 12819292319) (lf 12819292319)) (node (lf 17114587351) (lf 9224479997138087886856) (lf 17114587351) (lf 17114587351)) (node (lf 3408193) (lf 747687705479266340) (lf 3408193) (lf 3408193)))) (node (node (node (lf 900803498022609030) (lf 3383707) (lf 945853785262669874) (lf 900803498022609030)) (node (lf 12684992683) (lf 8855337967672552390696) (lf 12684992683) (lf 12684992683)) (node (lf 51132458688525) (lf 2105454) (lf 51132458688525) (lf 51132458688525)) (node (lf 1990835) (lf 9224038647673139658766) (lf 1990835) (lf 1990835))) (node (node (lf 7600842271574581174410) (lf 981874339568369694) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 8929043885775664726162) (lf 9371873829932193398836) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 118211795902611) (lf 115455700910113) (lf 118211795902611) (lf 118211795902611)) (node (lf 9372081034555501002938) (lf 90169885884436) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 12550660243) (lf 963872585778118714) (lf 12550660243) (lf 12550660243)) (node (lf 11585104751533025091626) (lf 9372062992111659581512) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 67626206978123) (lf 6272631650169745866760) (lf 67626206978123) (lf 67626206978123)) (node (lf 3375385) (lf 111061815083046) (lf 3375385) (lf 3375385))) (node (node (lf 1324087980348203014) (lf 7600770210677578252312) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1548473) (lf 1157516373094875148) (lf 1548473) (lf 1548473)) (node (lf 2105567) (lf 6567707499954620760076) (lf 2105567) (lf 2105567)) (node (lf 3195211) (lf 7453376408669798318116) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1161938600137375748) (lf 3539291) (lf 7748434242956652068902) (lf 1161938600137375748)) (node (lf 57727112241161) (lf 9371783744745506291740) (lf 57727112241161) (lf 57727112241161)) (node (lf 1468216364308684806) (lf 1157522970298957838) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 16577781959) (lf 6567779557548658819084) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624500363) (lf 1080953530431176720) (lf 9224317903835385970762) (lf 13624500363)) (node (lf 97318524477583) (lf 9298275998224501112872) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232104534031) (lf 1157536166049300518) (lf 52232104534031) (lf 52232104534031)) (node (lf 69827109511223) (lf 9224110705267177717774) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 5570207763) (lf 783720904101576748) (lf 5570207763) (lf 5570207763)) (node (lf 12148056213) (lf 9298140897932261146678) (lf 12148056213) (lf 12148056213)) (node (lf 1810645) (lf 7305541231908302716936) (lf 1810645) (lf 1810645)) (node (lf 140204578889919) (lf 9224110708565712601108) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 8117414157133615890572) (lf 963886879429279828) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4094009373) (lf 9371909876321398472788) (lf 4094009373) (lf 4094009373)) (node (lf 8389369941) (lf 765686710825992200) (lf 8389369941) (lf 8389369941)) (node (lf 3227943) (lf 137450899849266) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617319431) (lf 3441009) (lf 801734199542693930) (lf 2617319431)) (node (lf 1400875) (lf 8855274911780210950174) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 17248190484) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925291) (lf 7305712370893166362636) (lf 1925291) (lf 1925291))) (node (node (lf 112711552966797) (lf 963859940656201752) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288703017) (lf 7600896323561772761134) (lf 3288703017) (lf 3288703017)) (node (lf 999912930287337614) (lf 93469293740074) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9372063017957968363702) (lf 7305712371992677990414) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 99516339658901) (lf 1080959579020197934) (lf 99516339658901) (lf 99516339658901)) (node (lf 1107989974287311014) (lf 9371873833230728282170) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 999917878962176198) (lf 639585920856735752) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3162371) (lf 7748524305053594992660) (lf 3162371) (lf 3162371))) (node (node (lf 1319069) (lf 6420151563962208682000) (lf 1319069) (lf 1319069)) (node (lf 8523341883) (lf 9372063014101892137072) (lf 8523341883) (lf 8523341883)) (node (lf 6376087583) (lf 909801898499457032) (lf 6376087583) (lf 6376087583)) (node (lf 3195187) (lf 901224) (lf 3195187) (lf 3195187)))) (node (node (node (lf 40134926082057) (lf 3219847) (lf 9224480015829785559082) (lf 40134926082057)) (node (lf 8633913990596238000266) (lf 8855256902879259574312) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1486237360156401674) (lf 17248436274) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 62129856700463) (lf 1107962482066784268) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 96216999387271) (lf 1144003926019784732) (lf 96216999387271) (lf 96216999387271)) (node (lf 1466419) (lf 9371873826633658515502) (lf 1466419) (lf 1466419)) (node (lf 16174948557) (lf 141300532576326) (lf 16174948557) (lf 16174948557)) (node (lf 69827377979451) (lf 9076707889463073259534) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 972865490711117960) (lf 900819991971561526) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 16711622839) (lf 8855365006862502707272) (lf 16711622839) (lf 16711622839)) (node (lf 14564384981) (lf 90169080578056) (lf 14564384981) (lf 14564384981)) (node (lf 3211529) (lf 93469494558756) (lf 3211529) (lf 3211529))) (node (node (lf 10773132750418941878276) (lf 9371765723749927010320) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 17114325151) (lf 945830697196208136) (lf 17114325151) (lf 17114325151)) (node (lf 17114587295) (lf 6272532573176966791180) (lf 17114587295) (lf 17114587295)) (node (lf 3522881) (lf 7305676355290286866468) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1138699) (lf 3506559) (lf 1125997771565629490) (lf 1138699)) (node (lf 12684992677) (lf 9371864816135868874792) (lf 12684992677) (lf 12684992677)) (node (lf 14832738507) (lf 16778535034) (lf 14832738507) (lf 14832738507)) (node (lf 16846315731) (lf 97866064740366) (lf 16846315731) (lf 16846315731))) (node (node (lf 9346855575561) (lf 1144003926154002462) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638579237) (lf 8855274924974350483510) (lf 31339638579237) (lf 31339638579237)) (node (lf 1089988771796639890) (lf 1157560358258262098) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 2072701) (lf 108861583835156) (lf 2072701) (lf 2072701))) (node (node (lf 14698373267) (lf 927851485340483656) (lf 14698373267) (lf 14698373267)) (node (lf 105015911276715) (lf 9372026965513663807564) (lf 105015911276715) (lf 105015911276715)) (node (lf 138003542139091) (lf 7748371176069194350600) (lf 138003542139091) (lf 138003542139091)) (node (lf 3490073) (lf 135251071254566) (lf 3490073) (lf 3490073))) (node (node (lf 100616656707719) (lf 9371765728147973521432) (lf 100616656707719) (lf 100616656707719)) (node (lf 1515697) (lf 891801246301208588) (lf 1515697) (lf 1515697)) (node (lf 2105565) (lf 666609717644263436) (lf 2105565) (lf 2105565)) (node (lf 3342667) (lf 9224263839749136498724) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1204363) (lf 3440993) (lf 891803992664358950) (lf 1204363)) (node (lf 89464347826477860678565896) (lf 9371873816738053865500) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 127007486189767) (lf 1157536164438687758) (lf 127007486189767) (lf 127007486189767)) (node (lf 8121098345) (lf 9224110704167666089996) (lf 8121098345) (lf 8121098345))) (node (node (lf 42334217707533) (lf 734172511369134104) (lf 1107996566927294538) (lf 42334217707533)) (node (lf 105015105872015) (lf 9371846803936382615596) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858300615) (lf 91270270533670) (lf 114912858300615) (lf 114912858300615)) (node (lf 1684415537855774774) (lf 7748380186566983991310) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 14161191059) (lf 954857689941966892) (lf 14161191059) (lf 14161191059)) (node (lf 34638307680295) (lf 9372026953419035902006) (lf 34638307680295) (lf 34638307680295)) (node (lf 48934106587207) (lf 630578722004631560) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445881521099733975230) (lf 747678908983590932) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1288081174635479071) (lf 1135024764781297750) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 12685107373) (lf 9298140915524447191126) (lf 12685107373) (lf 12685107373)) (node (lf 14832853205) (lf 7453286321284087955464) (lf 14832853205) (lf 14832853205)) (node (lf 3408169) (lf 13288456262) (lf 3408169) (lf 3408169)))) (node (node (node (lf 4765048839) (lf 3539313) (lf 891806191687614506) (lf 4765048839)) (node (lf 32438747488267) (lf 9372080983420424912926) (lf 32438747488267) (lf 32438747488267)) (node (lf 14564270279) (lf 1157540562887917588) (lf 14564270279) (lf 14564270279)) (node (lf 15772262573) (lf 801717706868277260) (lf 15772262573) (lf 15772262573))) (node (node (lf 918828892453707914) (lf 1134996726496591896) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 7583703057) (lf 9371783754641110941742) (lf 7583703057) (lf 7583703057)) (node (lf 5436465169) (lf 141298653577258) (lf 5436465169) (lf 5436465169)) (node (lf 9372058511608756486326) (lf 801718806379905038) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 810733705035423890) (lf 819754099167117364) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3825655849) (lf 9150548933142830039098) (lf 3825655849) (lf 3825655849)) (node (lf 1108007568553951430) (lf 81372987424776) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3260675) (lf 7748542319452104507412) (lf 3260675) (lf 3260675))) (node (node (lf 1368227) (lf 6198817656675055681552) (lf 1368227) (lf 1368227)) (node (lf 4228243487) (lf 17247879201) (lf 4228243487) (lf 4228243487)) (node (lf 8523604047) (lf 945830695518486536) (lf 8523604047) (lf 8523604047)) (node (lf 3326259) (lf 16778215534) (lf 3326259) (lf 3326259)))) (node (node (node (lf 92919001325703) (lf 3375485) (lf 891810590136778802) (lf 92919001325703)) (node (lf 33538124898341) (lf 8043618178033072422952) (lf 33538124898341) (lf 33538124898341)) (node (lf 129207314800843) (lf 17248632906) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974385) (lf 81373390077966) (lf 1974385) (lf 1974385))) (node (node (lf 113810124955787) (lf 810737553727979550) (lf 113810124955787) (lf 113810124955787)) (node (lf 1378131176279400466) (lf 9298140893534214635566) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 16174948497) (lf 1157562556476244038) (lf 16174948497) (lf 16174948497)) (node (lf 1702429936633724986) (lf 9076743918260092289038) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 10671595667) (lf 963870386754863158) (lf 10671595667) (lf 10671595667)) (node (lf 12416524441) (lf 8855401035659521736776) (lf 12416524441) (lf 12416524441)) (node (lf 14564368585) (lf 108860778528776) (lf 14564368585) (lf 14564368585)) (node (lf 3211535) (lf 115459727441956) (lf 3211535) (lf 3211535))) (node (node (lf 98967590576290) (lf 9371864802941729341456) (lf 98967590576290) (lf 98967590576290)) (node (lf 499745) (lf 1157560353292206088) (lf 499745) (lf 499745)) (node (lf 1056863) (lf 639588119879991308) (lf 1056863) (lf 1056863)) (node (lf 3260743) (lf 9076563786369625047076) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2885804043) (lf 756694357259911184) (lf 909835983762571334) (lf 2885804043)) (node (lf 1433647) (lf 9298086847040151207976) (lf 1433647) (lf 1433647)) (node (lf 13758980237) (lf 1157536165915082788) (lf 13758980237) (lf 13758980237)) (node (lf 16309199029) (lf 9530310670) (lf 16309199029) (lf 16309199029))) (node (node (lf 82209907429036952849055752) (lf 819747502097350696) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11363464596172608667668) (lf 9150485880549023481910) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1531274456747122770) (lf 141303753916520) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 1711438235534327868) (lf 9933013012) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 981886983952629906) (lf 1135017068199903304) (lf 981886983952629906) (lf 981886983952629906)) (node (lf 138001260109995) (lf 8855401038958056620110) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003676356811) (lf 9224110701968642834440) (lf 138003676356811) (lf 138003676356811)) (node (lf 3440925) (lf 111062083518506) (lf 3440925) (lf 3440925))) (node (node (lf 127005875364007) (lf 9371900836136794882072) (lf 127005875364007) (lf 127005875364007)) (node (lf 2105521) (lf 141296640262156) (lf 2105521) (lf 2105521)) (node (lf 1777825) (lf 90169349013516) (lf 1777825) (lf 1777825)) (node (lf 3227987) (lf 945846089083928612) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 872488965) (lf 3539297) (lf 9076743931454231822374) (lf 872488965)) (node (lf 101716168335497) (lf 9372080982320913285148) (lf 101716168335497) (lf 101716168335497)) (node (lf 127008023109831) (lf 78072707817486) (lf 127008023109831) (lf 127008023109831)) (node (lf 8121032745) (lf 747674510937079820) (lf 8121032745) (lf 8121032745))) (node (node (lf 86321394720907) (lf 783715955561054232) (lf 1108000964973756498) (lf 86321394720907)) (node (lf 855780697969082510) (lf 9371909854331165917228) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 113813078204559) (lf 801734202965245994) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905775440087) (lf 6567806580245934718990) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1220629) (lf 819750800632234030) (lf 1220629) (lf 1220629)) (node (lf 105015642841255) (lf 8855337977568157040698) (lf 105015642841255) (lf 105015642841255)) (node (lf 12618104422856315822162) (lf 78074452492296) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1056895) (lf 7453250299084138692628) (lf 1056895) (lf 1056895))) (node (node (lf 14966579343) (lf 1135026963804553306) (lf 14966579343) (lf 14966579343)) (node (lf 12685058205) (lf 9372062999808240975958) (lf 12685058205) (lf 12685058205)) (node (lf 16980353237) (lf 9076599799773481287688) (lf 16980353237) (lf 16980353237)) (node (lf 3195179) (lf 13556842570) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11208351879) (lf 3375481) (lf 909820590599782442) (lf 11208351879)) (node (lf 1342104577880973322) (lf 7895990182247599030312) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 14027399305) (lf 11007172644) (lf 14027399305) (lf 14027399305)) (node (lf 16980222125) (lf 9224263826554996965388) (lf 16980222125) (lf 16980222125))) (node (node (lf 43432789811215) (lf 774708756574732316) (lf 43432789811215) (lf 43432789811215)) (node (lf 16174686383) (lf 9150485876150976970798) (lf 16174686383) (lf 16174686383)) (node (lf 7583965257) (lf 1157536166854606898) (lf 7583965257) (lf 7583965257)) (node (lf 113643749955258445145505848) (lf 7748524301755060109326) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1253401) (lf 927840490224205876) (lf 1253401) (lf 1253401)) (node (lf 3825639449) (lf 9150566947541339553850) (lf 3825639449) (lf 3825639449)) (node (lf 8120901719) (lf 6567707497755597504520) (lf 8120901719) (lf 8120901719)) (node (lf 3350935) (lf 945837292588253204) (lf 3350935) (lf 3350935))) (node (node (lf 29140078370853) (lf 8043555114444149587984) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819325103) (lf 1157503178686709768) (lf 12819325103) (lf 12819325103)) (node (lf 14967070927) (lf 1107960283043528712) (lf 14967070927) (lf 14967070927)) (node (lf 3391803) (lf 7305658340891777351716) (lf 3391803) (lf 3391803)))) (node (node (node (lf 110511187435657) (lf 3473789) (lf 909824988243640370) (lf 110511187435657)) (node (lf 11068316686594672459788) (lf 9371783751342576058408) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1053962173263995018) (lf 17248698450) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 140753663295664) (lf 7748299121773691174926) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 113811198828687) (lf 918823944785068062) (lf 113811198828687) (lf 113811198828687)) (node (lf 133602945179827) (lf 9372026949020989390894) (lf 133602945179827) (lf 133602945179827)) (node (lf 1522263958689046546) (lf 141300801011786) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 139105067032763) (lf 1125977980356329486) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 14698127507) (lf 1135007172595253302) (lf 14698127507) (lf 14698127507)) (node (lf 33539064487979) (lf 9150566955237920948296) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564270233) (lf 9127706632) (lf 14564270233) (lf 14564270233)) (node (lf 3408145) (lf 137449960325156) (lf 3408145) (lf 3408145))) (node (node (lf 30239321546759) (lf 9372062961325334003728) (lf 30239321546759) (lf 30239321546759)) (node (lf 1564857) (lf 10805673996) (lf 1564857) (lf 1564857)) (node (lf 106390194915959185433296928) (lf 81373255860236) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3424585) (lf 7748434241857140441124) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1155211) (lf 819744752043212816) (lf 9076743949046417866822) (lf 1155211)) (node (lf 25841409253391) (lf 9298122875837170237480) (lf 25841409253391) (lf 25841409253391)) (node (lf 1810637) (lf 1157560355171254308) (lf 1810637) (lf 1810637)) (node (lf 16980287669) (lf 6125057700878335901710) (lf 16980287669) (lf 16980287669))) (node (node (lf 114908697059465) (lf 927833893154439208) (lf 114908697059465) (lf 114908697059465)) (node (lf 12685058227) (lf 8855364996966898057270) (lf 12685058227) (lf 12685058227)) (node (lf 14564368595) (lf 1157562559697469558) (lf 14564368595) (lf 14564368595)) (node (lf 2072797) (lf 6272631656766815633428) (lf 2072797) (lf 2072797))) (node (node (lf 1286173) (lf 981896879892283468) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 8855419053356566134862) (lf 1548349) (lf 1548349)) (node (lf 14698569931) (lf 747672311913824264) (lf 14698569931) (lf 14698569931)) (node (lf 3440927) (lf 135251339690026) (lf 3440927) (lf 3440927))) (node (node (lf 8486285992611741450374) (lf 9372080980121890029592) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14228750536) (lf 1157562552583929868) (lf 14228750536) (lf 14228750536)) (node (lf 1925351) (lf 108861046964236) (lf 1925351) (lf 1925351)) (node (lf 3375445) (lf 1125990074984235044) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 90119) (lf 3359067) (lf 7748398214159633039398) (lf 90119)) (node (lf 31338833174565) (lf 9371729701549977747484) (lf 31338833174565) (lf 31338833174565)) (node (lf 47834058006599) (lf 1157516373229092878) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990819) (lf 135249326424076) (lf 1990819) (lf 1990819))) (node (node (lf 13624270987) (lf 954852740864573456) (lf 1126008766681956422) (lf 13624270987)) (node (lf 61026049777679) (lf 9150666016837537234984) (lf 61026049777679) (lf 61026049777679)) (node (lf 52232104534087) (lf 1157522971909570598) (lf 52232104534087) (lf 52232104534087)) (node (lf 138555109834932) (lf 738668411193950222) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 7674638256168252833928) (lf 1116985077504344104) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416622757) (lf 9298122883533751631926) (lf 12416622757) (lf 12416622757)) (node (lf 1777877) (lf 6124949611188743929864) (lf 1777877) (lf 1777877)) (node (lf 115457138711704186097745982) (lf 738671709728833556) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 12684861589) (lf 1117005968225271886) (lf 12684861589) (lf 12684861589)) (node (lf 4094074925) (lf 9372026966613175435342) (lf 4094074925) (lf 4094074925)) (node (lf 6241869901) (lf 7453250292487068925960) (lf 6241869901) (lf 6241869901)) (node (lf 3309861) (lf 11946229810) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483200005) (lf 3342703) (lf 7453286339975785627690) (lf 2483200005)) (node (lf 828755251310133384) (lf 7895990176750040891422) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1035945575462789254) (lf 9932382228) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 66527500509225) (lf 765688909446594572) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 95118293082253) (lf 918823944382414872) (lf 1126035154961088616) (lf 95118293082253)) (node (lf 3288719401) (lf 7896026214343152943150) (lf 3288719401) (lf 3288719401)) (node (lf 936862535504150670) (lf 1157536166317735978) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 140204310192311) (lf 765690009360875534) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 46732801187861) (lf 954858789453594670) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 8043708259921224646714) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 7305550239107557474312) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105597) (lf 801722104512135188) (lf 2105597) (lf 2105597))) (node (node (lf 270361) (lf 1144050655733727352) (lf 270361) (lf 270361)) (node (lf 1564735) (lf 9372063002007264231514) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 891787500392595464) (lf 1826911) (lf 1826911)) (node (lf 3391789) (lf 14093762642) (lf 3391789) (lf 3391789)))) (node (node (node (lf 22541666230281) (lf 3506553) (lf 1107978974741200938) (lf 22541666230281)) (node (lf 129205167055019) (lf 9371729708147047514152) (lf 129205167055019) (lf 129205167055019)) (node (lf 50033081278475) (lf 11409825834) (lf 50033081278475) (lf 50033081278475)) (node (lf 138554572898476) (lf 945832894944395276) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 81605370723245044522893318) (lf 927831143905607708) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 16174686377) (lf 8855364992568851546158) (lf 16174686377) (lf 16174686377)) (node (lf 16174948559) (lf 1157562555134066738) (lf 16174948559) (lf 16174948559)) (node (lf 1153058410315055288) (lf 7748542316153569624078) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 119307280490633) (lf 1135006073083625524) (lf 119307280490633) (lf 119307280490633)) (node (lf 12416639157) (lf 9298276008120105762874) (lf 12416639157) (lf 12416639157)) (node (lf 8120901705) (lf 666607519023661064) (lf 8120901705) (lf 8120901705)) (node (lf 3547567) (lf 1125981278891212820) (lf 3547567) (lf 3547567))) (node (node (lf 3557138469) (lf 7895990169053459496976) (lf 3557138469) (lf 3557138469)) (node (lf 17114325175) (lf 909815644542287880) (lf 17114325175) (lf 17114325175)) (node (lf 14967038111) (lf 5460875833932270125068) (lf 14967038111) (lf 14967038111)) (node (lf 3440961) (lf 9076545771971115532324) (lf 3440961) (lf 3440961)))) (node (node (node (lf 900812294115631238) (lf 3408255) (lf 945853785665323058) (lf 900812294115631238)) (node (lf 11611234445) (lf 9150485872852442087464) (lf 11611234445) (lf 11611234445)) (node (lf 1495245659191222284) (lf 16509747233) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 16846348531) (lf 90169483231246) (lf 16846348531) (lf 16846348531))) (node (node (lf 7600842271574581174406) (lf 1080953531370700830) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8929061900174174208146) (lf 9372026952319524274228) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 133605361377491) (lf 115457378811986) (lf 133605361377491) (lf 133605361377491)) (node (lf 9372081034554964132026) (lf 91269397528596) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 12550660235) (lf 1080966176089964602) (lf 12550660235) (lf 12550660235)) (node (lf 103916399648939) (lf 9372081006510169096264) (lf 103916399648939) (lf 103916399648939)) (node (lf 67626072694859) (lf 6567779555349635563528) (lf 67626072694859) (lf 67626072694859)) (node (lf 3408153) (lf 115459861659686) (lf 3408153) (lf 3408153))) (node (node (lf 100617059377319) (lf 9371702677753190219800) (lf 100617059377319) (lf 100617059377319)) (node (lf 1548465) (lf 765700456734605324) (lf 1548465) (lf 1548465)) (node (lf 1826977) (lf 7305577262904345001996) (lf 1826977) (lf 1826977)) (node (lf 3244363) (lf 7748524313849688014884) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 801732000116785190) (lf 1138823)) (node (lf 26940786647049) (lf 7600959364060951412764) (lf 26940786647049) (lf 26940786647049)) (node (lf 1468220762355195910) (lf 891801246435426318) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16577781927) (lf 7305649320498383061004) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155085) (lf 1116982327450206224) (lf 111058057232458) (lf 1155085)) (node (lf 105015105904807) (lf 9372062974519473537064) (lf 105015105904807) (lf 105015105904807)) (node (lf 61028197556239) (lf 1157540564095877158) (lf 61028197556239) (lf 61028197556239)) (node (lf 66528440148023) (lf 6567788565847425204238) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 5570453523) (lf 810742501865848876) (lf 5570453523) (lf 5570453523)) (node (lf 6936804533563976614036) (lf 9371927874227233570870) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832803989) (lf 7453115184498247565320) (lf 14832803989) (lf 14832803989)) (node (lf 140204578693311) (lf 6272640663966070390804) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1302559) (lf 981902377450422358) (lf 1302559) (lf 1302559)) (node (lf 8389107757) (lf 9372026969911710318676) (lf 8389107757) (lf 8389107757)) (node (lf 6241820701) (lf 9076563770976462258184) (lf 6241820701) (lf 6241820701)) (node (lf 3260711) (lf 111063962566726) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4764803079) (lf 3457393) (lf 9076599818465178959914) (lf 4764803079)) (node (lf 32438747504683) (lf 7600959365160463040542) (lf 32438747504683) (lf 32438747504683)) (node (lf 12101460473106039095304) (lf 1157518572655034388) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16846250187) (lf 7453286323483111211020) (lf 16846250187) (lf 16846250187))) (node (node (lf 774704907479523466) (lf 981874339165716504) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3288702993) (lf 8043618181331607306286) (lf 3288702993) (lf 3288702993)) (node (lf 1712209) (lf 93467146256426) (lf 1712209) (lf 1712209)) (node (lf 9372063017957968232630) (lf 7453286324582622838798) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 117108525703317) (lf 1116988376039227438) (lf 117108525703317) (lf 117108525703317)) (node (lf 1107989974220161190) (lf 8855392020763685584954) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1108007568621101266) (lf 639585921259388936) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3195139) (lf 891794097059708948) (lf 3195139) (lf 3195139))) (node (node (lf 1319065) (lf 7600743184681767469072) (lf 1319065) (lf 1319065)) (node (lf 4228309039) (lf 9372081028500401651824) (lf 4228309039) (lf 4228309039)) (node (lf 6376054863) (lf 909801898902110216) (lf 6376054863) (lf 6376054863)) (node (lf 3227955) (lf 16509747304) (lf 3227955) (lf 3227955)))) (node (node (node (lf 79791760605864921497911300) (lf 3244411) (lf 7453376416366379712562) (lf 79791760605864921497911300)) (node (lf 8633913991695749628042) (lf 9150404808059149271080) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1486237360290619402) (lf 13288874054) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 69826438094895) (lf 1125976880844701708) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 113809185431687) (lf 756694358199435294) (lf 113809185431687) (lf 113809185431687)) (node (lf 32439284441139) (lf 8855401021365870575662) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027432081) (lf 108862456578118) (lf 14027432081) (lf 14027432081)) (node (lf 68727731871803) (lf 9224281842053018107918) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 972878685320454292) (lf 918834390481076278) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12416622761) (lf 9150512912042392404040) (lf 12416622761) (lf 12416622761)) (node (lf 14564384969) (lf 91268592222216) (lf 14564384969) (lf 14564384969)) (node (lf 3178765) (lf 97867541135396) (lf 3178765) (lf 3178765))) (node (node (lf 99517413531813) (lf 8855274904083629555728) (lf 99517413531813) (lf 99517413531813)) (node (lf 9371806279240076607646) (lf 141296371826696) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 778333) (lf 6567680478356856487948) (lf 778333) (lf 778333)) (node (lf 3547567) (lf 7453250307880231714852) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006739467) (lf 3539327) (lf 1107983372787761202) (lf 1006739467)) (node (lf 11611185293) (lf 7896134297435675148328) (lf 11611185293) (lf 11611185293)) (node (lf 1679563) (lf 17249026170) (lf 1679563) (lf 1679563)) (node (lf 16846315699) (lf 108861181181966) (lf 16846315699) (lf 16846315699))) (node (node (lf 82208726765350394861289480) (lf 774711505823563816) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 33538661834789) (lf 9297996782744185028662) (lf 33538661834789) (lf 33538661834789)) (node (lf 1089990970819895442) (lf 1157562557281550418) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 1711438235534573660) (lf 111060607123476) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 14698373259) (lf 981894680869027912) (lf 14698373259) (lf 14698373259)) (node (lf 138001528610995) (lf 9372062994310682837068) (lf 138001528610995) (lf 138001528610995)) (node (lf 14832853195) (lf 738665112659066888) (lf 14832853195) (lf 14832853195)) (node (lf 3522841) (lf 137450094542886) (lf 3522841) (lf 3522841))) (node (node (lf 127005875314855) (lf 8855274908481676066840) (lf 127005875314855) (lf 127005875314855)) (node (lf 1515681) (lf 909815644810723340) (lf 1515681) (lf 1515681)) (node (lf 1810593) (lf 666609718046916620) (lf 1810593) (lf 1810593)) (node (lf 3457357) (lf 909817291662245924) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335435) (lf 3473761) (lf 909818391173873702) (lf 1335435)) (node (lf 97318121824421) (lf 9371909845535072895004) (lf 97318121824421) (lf 97318121824421)) (node (lf 113812943986823) (lf 1157540562485264398) (lf 113812943986823) (lf 113812943986823)) (node (lf 7584161865) (lf 6272640659568023879692) (lf 7584161865) (lf 7584161865))) (node (node (lf 42334217805837) (lf 734173610880778264) (lf 1126010965705211978) (lf 42334217805837)) (node (lf 7010555477762724118670) (lf 8855364991469339918380) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912858300559) (lf 141298385141798) (lf 114912858300559) (lf 114912858300559)) (node (lf 140204444672231) (lf 747675610448707598) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1466515) (lf 963864889196724268) (lf 1466515) (lf 1466515)) (node (lf 65424633258023) (lf 9372062982216054931510) (lf 65424633258023) (lf 65424633258023)) (node (lf 52232641470535) (lf 9076428662987640897544) (lf 52232641470535) (lf 52232641470535)) (node (lf 1153061709118423230) (lf 747678909386244116) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 10551960982613844549646) (lf 1144031964036055126) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 12685107357) (lf 9371927891819419615318) (lf 12685107357) (lf 12685107357)) (node (lf 14832853197) (lf 7748434226463977652232) (lf 14832853197) (lf 14832853197)) (node (lf 3424553) (lf 135253218738246) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9597689991) (lf 3211639) (lf 891806192090267690) (lf 9597689991)) (node (lf 1342104577880981547) (lf 6715398561528040243240) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 13490512009) (lf 141297177133076) (lf 13490512009) (lf 13490512009)) (node (lf 16980517069) (lf 7453376395475658784780) (lf 16980517069) (lf 16980517069))) (node (node (lf 918828892453732493) (lf 1144003925751349272) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879702701) (lf 7600959373956556062766) (lf 11879702701) (lf 11879702701)) (node (lf 5436448841) (lf 1157560355573907498) (lf 5436448841) (lf 5436448841)) (node (lf 2039929) (lf 9076599803072016171022) (lf 2039929) (lf 2039929))) (node (node (lf 954848893111279762) (lf 837768497676632116) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 3825655833) (lf 9298122885732774887482) (lf 3825655833) (lf 3825655833)) (node (lf 1777753) (lf 6051198663690790535176) (lf 1777753) (lf 1777753)) (node (lf 3293443) (lf 909808495569223700) (lf 3293443) (lf 3293443))) (node (node (lf 1400995) (lf 7379409277394614468624) (lf 1400995) (lf 1400995)) (node (lf 8523341871) (lf 725156514947497992) (lf 8523341871) (lf 8523341871)) (node (lf 6375989279) (lf 945830695921139720) (lf 6375989279) (lf 6375989279)) (node (lf 3424565) (lf 137455463252086) (lf 3424565) (lf 3424565)))) (node (node (node (lf 110511187370119) (lf 3391869) (lf 9076689894855773044786) (lf 110511187370119)) (node (lf 24741897609229) (lf 8855274917277769089064) (lf 24741897609229) (lf 24741897609229)) (node (lf 1053962173398221003) (lf 14093533217) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 13577380161132323012656) (lf 6051198666989325418510) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 113811198697611) (lf 819744752982736926) (lf 113811198697611) (lf 113811198697611)) (node (lf 1378133375302656018) (lf 9371927869829187059758) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 8855378520966094717072) (lf 945866983227408458) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140204713140443) (lf 9224317870850037137422) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 12550660253) (lf 981884785264377910) (lf 12550660253) (lf 12550660253)) (node (lf 16711622825) (lf 9298122893429356281928) (lf 16711622825) (lf 16711622825)) (node (lf 16711885013) (lf 111059801817096) (lf 16711885013) (lf 16711885013)) (node (lf 3244303) (lf 11006705700) (lf 3244303) (lf 3244303))) (node (node (lf 1368103) (lf 7896134284241535614992) (lf 1368103) (lf 1368103)) (node (lf 466993) (lf 1157562552315494408) (lf 466993) (lf 466993)) (node (lf 778273) (lf 639588120282644492) (lf 778273) (lf 778273)) (node (lf 3293511) (lf 9224137738959569895460) (lf 3293511) (lf 3293511)))) (node (node (node (lf 5033287691) (lf 774708755769425936) (lf 9076707920249398837318) (lf 5033287691)) (node (lf 26941189349415) (lf 9371873823335123632168) (lf 26941189349415) (lf 26941189349415)) (node (lf 1712333) (lf 1157540563961659428) (lf 1712333) (lf 1712333)) (node (lf 16980582613) (lf 9530359822) (lf 16980582613) (lf 16980582613))) (node (node (lf 79724190736521) (lf 837761900606865448) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716973740197) (lf 9371846809433940754486) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544200349672429731860) (lf 141304022384744) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2072827) (lf 135249863294996) (lf 2072827) (lf 2072827))) (node (node (lf 981886983952629898) (lf 1144024267454660680) (lf 981886983952629898) (lf 981886983952629898)) (node (lf 16845856947) (lf 9150548944137946316878) (lf 16845856947) (lf 16845856947)) (node (lf 14967070923) (lf 6567788562548890320904) (lf 14967070923) (lf 14967070923)) (node (lf 3490077) (lf 115460130095146) (lf 3490077) (lf 3490077))) (node (node (lf 127005875298439) (lf 9371909843336049639448) (lf 127005875298439) (lf 127005875298439)) (node (lf 2105505) (lf 88520082178060) (lf 2105505) (lf 2105505)) (node (lf 2105553) (lf 91268860657676) (lf 2105553) (lf 2105553)) (node (lf 3277139) (lf 9224317882944665042980) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1409359877) (lf 3211631) (lf 9224317884044176670758) (lf 1409359877)) (node (lf 97318121808009) (lf 7379454321087469649950) (lf 97318121808009) (lf 97318121808009)) (node (lf 127007486173319) (lf 88520216395790) (lf 127007486173319) (lf 127007486173319)) (node (lf 7047028777) (lf 747674511339733004) (lf 7047028777) (lf 7047028777))) (node (node (lf 95117487743115) (lf 810737553325326360) (lf 1126015363751673938) (lf 95117487743115)) (node (lf 855780697969049742) (lf 9372026947921477763116) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122609439694991) (lf 1157522972178006058) (lf 122609439694991) (lf 122609439694991)) (node (lf 136905775440055) (lf 7305676343195658960910) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 29139004497941) (lf 837765199141748782) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802505322675) (lf 9298059835337991585850) (lf 135802505322675) (lf 135802505322675)) (node (lf 119311441748167) (lf 6051171642093026263048) (lf 119311441748167) (lf 119311441748167)) (node (lf 1056893) (lf 7748398204264028389396) (lf 1056893) (lf 1056893))) (node (node (lf 14966841503) (lf 1117024659922944112) (lf 14966841503) (lf 14966841503)) (node (lf 16980091061) (lf 9372081014206750490710) (lf 16980091061) (lf 16980091061)) (node (lf 14832803997) (lf 9224173752363426136072) (lf 14832803997) (lf 14832803997)) (node (lf 3244331) (lf 13556891722) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355835527) (lf 3408249) (lf 9076707904856236048426) (lf 13355835527)) (node (lf 102816082665643) (lf 8043564134837543878696) (lf 102816082665643) (lf 102816082665643)) (node (lf 14564270217) (lf 17248321572) (lf 14564270217) (lf 14564270217)) (node (lf 138554573144268) (lf 7748542315054057996300) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 43433863553039) (lf 783715955829489692) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879686313) (lf 9371846805035894243374) (lf 11879686313) (lf 11879686313)) (node (lf 5436416017) (lf 1157540564901183538) (lf 5436416017) (lf 5436416017)) (node (lf 13872528070709319761976) (lf 891790798524825614) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 10330573028833030774804) (lf 954862087988478004) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 8120639541) (lf 9371927876426256826426) (lf 8120639541) (lf 8120639541)) (node (lf 5973401625) (lf 7305577260705321746440) (lf 5973401625) (lf 5973401625)) (node (lf 3416479) (lf 945837292990906388) (lf 3416479) (lf 3416479))) (node (node (lf 24741763391493) (lf 9371720687753653223440) (lf 24741763391493) (lf 24741763391493)) (node (lf 12819325087) (lf 10805641224) (lf 12819325087) (lf 12819325087)) (node (lf 17114587355) (lf 1125974681821446152) (lf 17114587355) (lf 17114587355)) (node (lf 3506491) (lf 7453232293481722200100) (lf 3506491) (lf 3506491)))) (node (node (node (lf 110512261177481) (lf 3506557) (lf 909824988646293554) (lf 110512261177481)) (node (lf 11879686315) (lf 7600959370658021179432) (lf 11879686315) (lf 11879686315)) (node (lf 1053962173398212746) (lf 1319016) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 2023667) (lf 666610817155891214) (lf 2023667) (lf 2023667))) (node (node (lf 6420178585566483398790) (lf 927831144039825438) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 102816485367955) (lf 9372062977818008420398) (lf 102816485367955) (lf 102816485367955)) (node (lf 1522266157712302098) (lf 141300801060938) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 140204578660539) (lf 1107963581578461198) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 12550643851) (lf 1144014371850010678) (lf 12550643851) (lf 12550643851)) (node (lf 34638576115755) (lf 9298239987019668127816) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711884953) (lf 135249057988616) (lf 16711884953) (lf 16711884953)) (node (lf 3440913) (lf 93469628776486) (lf 3440913) (lf 3440913))) (node (node (lf 1324087980348211239) (lf 9372080975723843518480) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1564849) (lf 17248124940) (lf 1564849) (lf 1564849)) (node (lf 1827037) (lf 6051198665889813790732) (lf 1827037) (lf 1827037)) (node (lf 3457353) (lf 801730900605157412) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11476770955) (lf 837759150552727568) (lf 9224317901636362715206) (lf 11476770955)) (node (lf 61026049810471) (lf 9371909852132142661672) (lf 61026049810471) (lf 61026049810471)) (node (lf 1679501) (lf 1125990077601628196) (lf 1679501) (lf 1679501)) (node (lf 138555110080724) (lf 6272631653468280750094) (lf 138555110080724) (lf 138555110080724))) (node (node (lf 114910844559497) (lf 954855490918711336) (lf 114910844559497) (lf 114910844559497)) (node (lf 99517816152213) (lf 9150512902146787754038) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564368595) (lf 5239505895649074839560) (lf 14564368595) (lf 14564368595)) (node (lf 2089087) (lf 6567779561946705330196) (lf 2089087) (lf 2089087))) (node (node (lf 10478164998020239958036) (lf 1135019267223158860) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 4094124085) (lf 9298140911126400680014) (lf 4094124085) (lf 4094124085)) (node (lf 16846119123) (lf 747672312316477448) (lf 16846119123) (lf 16846119123)) (node (lf 3473695) (lf 137450362978346) (lf 3473695) (lf 3473695))) (node (node (lf 8486322021408760414342) (lf 9371702679952213475356) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1671368) (lf 10805690382) (lf 1671368) (lf 1671368)) (node (lf 1990887) (lf 111060070252556) (lf 1990887) (lf 1990887)) (node (lf 3391829) (lf 1107975676206366756) (lf 3391829) (lf 3391829)))))))
set_option maxRecDepth 524288 in
private def p36751 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c9c1fa83f10c121a0430881cf04452be63928729162e1cac88f4af18e4a1ca458b872b162a257c39383f507e20fac1f185fd0c0618b48fb8af10d020c3c57c8b0f0c4618845288af70456088c02c8201053a045c8694b0f8c5218ac39486030e4e19fc2808cdd19ee1c942f685e50b0633a42b38b0e95f31ca430187270c5a18a4578867f0c561c9458b872b162a17b42f283f507d609cc32383fb0a022bdc2c18621161e33dc66e856719d12bc6578872b0e4e47d2578d1fd23ee18a431686030e4a1ca458b872b162a1c9c58c871b0bda0fdc1f5818d1412164c1c886f510ae1cfc41590e50cfe2bc41fd864715f2073c25c8a510566188c32d51fd8c061ca4393868095e31c941f183eb06f62bc43948b170e562c5457b862123f73304658836119ed47e63948727061a1a028fbc6030e521c9c288867ea3eb09bc8f9c47f0c8d457e8af883ea3e317cc1fb83f1029d47be042801aa3db17b41fb83eb022206328eec66d23b947ae0dc866f06ee47a608b82e8a3cf01dc22551e599aa122467d50e58cca43928f1c3612213043c88451e1810605ea8efc37b02f5212e27087f7801a1fdc41187348f1309448e5474b809e1e24425874aa3bb1c9c392857f0dc1476e1fa83e3008200fc14b51d98232006a8ebc11923ab020c00d51d3821a47462b384de98731ca4393868105d60c348728c391986042c1b082d6a39f1cac393862d0c7d473639285c90bf546768ce818282bf1794255415b82be056c00d51cb80fa02ca8e4c4c307fd465e2ee919709f5453e0d68599229d471e2888111027147160978400a3570f0c0f391ab234142b61f683dd2159278e05f80bd13c5470e3308608a3831f44207514f8b7a17ea0bbc27d229d05d60bb801502e946be26291aea37f155420151af8b7a46f48d791ad0aaa17ea8dec5950b2e100a8ddc451094946e6088813493cb279405d89ea8f8b1f141ec51b78cca0b9a8d7c4c5235e17ea8dac55d145f15642004a25945e02fc05e8a24945f28bc05d8ab6a31f463c1ec51b3836a006a8d8c65f0d5946be21a84a4a35b11442014417882e006a357c6af0bfe1aca8d5c32d0cd60b9a8d4c07d015d469e33386aaa34b0d8416c51a38e8e20728d0c1e70649467e3a08840a33b17743b98859102546662c285a92331466e23884a4a33314e426d85dd09ee465e409919590b21ffa40cc745103217728c9c4c5082e11023f8c38f0f53164412e84670f52206c3f8519187b245848c7c7c310c72194431518d84520104220518b8ab61b1a1b7c6290c890c761b7831d0cde0ba28c4c6290c85461e15f839b039e09ca63fcc7f19020fe28c2c1af22e217cc1fc5183839e08aa3bac18305ea1dd43dbc8430f6d46063338608a2ff18c4304517d8c2218228bdc39b057e0fe20a5c1af029545e63148608993b327c64e83f89907320c64283f8860b06cc182821903a545de41187a0a2eb1184226517385fe04d2870c44b21c208ea0a8c1af0aba05428b8c1af02a145be89387f490a7203c429516da17e1f928b5c6330c1145a6063878d22cf20e43ab51658c66117a398c7d10e621f942255163837218c48b147bb90ca1eea8b1c375049d1c2638e85b50e11458638e8708a2bf21643b9515d8e4619648adc3d9105e20c43e451598fea213e41c884ea2af19ac3045155801e10a28a9d0e121d145468a68238a29f45048a6d0ed0f39452e18681d497171cac39387251716192c5c2514984fe0a1c6054a598bee0fdc1fa80ab0205294e395872914b2294c3108a56a1ff19a487f5131a26210328a3c80f0fad45162279143a1c208f28a0c07504fa08f289fc03701c144f63c28788a27711042004b99803600dc11447a58e561ca45cc473d8e7a1e9289cc7a30e73003439bc7390e6d44de86b840ca26b1cf43c951338f26104439e87d88eab21343aa50fba1f60792898c7d7101e1e42897c42b07fd2c4639587290c4a189c588512d89c244ae8948410973318943138b98a2531f4442687f2a24f20e43f35125862e0b62885c72b0e4e442a891c4710805444e395872722252bf6327864b15f94486279867ea23f185458a511d85d61a0288dc3170a36442288cc62119e5445e16b910709bd1fe640787f8a22b208c3fb511384c61902888c72b0e521c9458b8b110c922bfa887c03503c5443613f8238a21711bc31f510989c20b64883c7f9101e1eca882c031050e0792881c31718d5440667c848919a543fe394872507e20f8c19286aca1fb078c87dc78b0e621eb416c4243836e006c12181d4a1f31eac3c2c84b0f091d3e425874ea1ef1ca439385050cfd43d641187b0a1e700343f390f190721cca877c0f7006e01ec07150eda17e0782875c69115bd43a603c844ca1cf1a3c5c450b980f242e286ec07b21b94396394872706021a02871d0df089d43863d190df901e1faa86ec03f00352a1e39587290e4a2a3c543864b1485436e24490d9889e104486bd0c90fc9435639487250a4e1aaa06ac0d50035434e30290d180f600dc00d50cf80f6006a866d0c10479432e3d1823ca19321343e850c790721e7a862c03518a1430e0f290c18f3a42fe426878aa17b122420850bb98ca09fc62450b98912113a85bc03503c942d639487270e4a1abc859c2db0d0142c6675827f191d42be0878c5ca15b06d40db8296a1570fd41f881e70445) (ReplayFast.packedGroup 6 0x466c90480470bee17cc2208bbd8022003c3958725134617941fb83e3082e00fc5c38bbd034202f4518519b8e4a1cac4ed8a8b056201544fc80470e522eb41a2854b034e023c01b803b233648f607a875f0e821da40a0519b8e4a1cac2fb919aa477069c0a180f50ed2210c3af5239807e00dc01e85f70be60fd41f882290882482291ac185026d200e3a28802a337179425a84bb170e466c4f851858506325a02ac3f507e20fac1f191850e561c944d18729175a01f491a801b00aa015c91bc82918c148d61fb83f10be604440a7521b908e485e40d876ca3eb0aac32d51999912328c13f8cd0a307189490b50d3999a33742448cf2973b1cac3948725175a2d945c48b9d15be101c3268cd08bb30cfc90385d90d7d060e1c8818294d717dc2f98511227528ce39587290e4e19fc301864090531cac39288290c42486a414c72b0e4a29ac5b0480d87ea0fc48c148018c4647d23b8c72b0e4e19021e9c4f7102105a63a1876082c31d1c40640d58dea217c3a2877702fd032e91984f30e521c942fb83f707ea11fc20083d30196069c0d489fb13ba017408340cb8e521c941e989a709e61004919846f0b1a04742fb85f30bca0fc406585d10a7215145ce89fb01aa14cc29691710cd2015c02e84ef003627740b4816102de020c5198a1b169212941d5839102fe2e243b880bd0e921de40cb47ff905213de432877881ab17cc2f281150a59032e394872507a6269c3958bad246611bc2c6811d0e3617dc2f2880109ee035406585dc81ab48cc23783d309e610043948725134e17dc2f985e5022203545d38169146616dc5c484a501060f5600d8037088105a608885f307e205a40ac801b026e015c8b840d58e521c944d385f70bca16ac2d68b891466129406d80d4819712cc26083d51712277425280cb244913de2c6811d0e521c9438d85f30bda1794409873f0ffe215c27b86f309b21b242c18ba709b614b45ce48018e521c944d3858d0e3617cc2f28391070a286c5a4816302ae056c5d38a330b5a0f542ee919910262e7439f87ff09ee136429643d58e4a1ca43958bad0bee179425984c11712277406784a487a713cc200858d023a1ca4393871b0bee17cc2f283f107c6150c27d87ff10021cfc3a08767107e216c37a83d307aa0e4435d86890882010c0a1921f0cfe198c29592350d1e434a91ac725142e48644fb523389e6100a41bc84d106d48c610d81d2a45f043c39487270e4a197c35586ad0d02144c18882eb09ba441c16a522d8e521c9430686aca45706dc00d522987e20f8c19252278f1e43d416a52258222006a911c7290e4e48863038680a43f1ca4393866506061a0290ec56723c5486e3138a8a83a706cc0e94a6b8c4629aa90cc7290e4e04bc0968686a42f012c5e7521593f61a3c4fb52138c4201245e752118d1e2e6a907c7290e4e1c945d8868f173d4836099867ea4170d1490052098e561ca43928bad13f22a2c5b08627009a2f3a902c68f18d5480e1f883e3065147ee1f883eb0a220c3a8fbc62318c147d60238bcea31b17dc1fb83f5016e02d403d81048eeb06943ba50d386520f5a5ccc51108052dbe2fb85f307ea0fc402c918c96db01041144b698bee0fdc1fa805f020d2c961bc86e2962f0c9c57cc31707ad29b63718cf693e31ca43928b6f0e562db439383f507d60f8c32389f1142618fc8e7862904e6461c8728a6d06f6188c8fd8b2495831c9c3958af90c8d27c64f88a138e561ca439386810c0618fa4f8c08f0e4e1cac323826f13e2010c133872516da1ca438d85f70bca0fd41f883eb07c618fc301862b0cfe2c5c50980a70266275418781a9056a130408b80f521a61d8c14e84a90e8a2b045b488330c9a195a5b5c07d00352c663b988590ecd27c6393872b0c8e09bc394872507ea0fc41158a6d0c7e180c340807d13e12c5e392872716e21c6c0d2859307221bd442f87450eee06024f8c7270e56191c394872516de2dc45b6871b06860acc31189f1014e284c2c9839124021bd42ed885d0cb620be3a1882e93e31ca43928b6f0e562db431182b306861c6c2f983f707e2275405884c10cb620b43a088410d7e150c2a58b6b13e204cc0a94b158a96480257cc3f507d6473c13948458d7e10c442287df90621f7a57bc15500352bc6028801a95c300f400d4a5187ea0fc45cc47998e8e1e62504c13123e127b61fd8686939b022c00d43d795e21c943948b170e561c9c31f91f72406047457c87250e522c5c3958b150e4e2c6438d85f707ee0fd45708a09034a164c1c892010dea0f5c1a1834510ae217c52889ed0e7e1d1441587770cb6060c25e84c1011e2bdc4e68061020d2b86901811d0e561c9c578863f0c822be43928729162e2c5438d92050d7e20fc42088470e7e1d043a28857105a1db457089ed034e050c02191f5139a2c0615a84c10cb52b86393872516321c6c097812d16022b842c6920787161bd2902c345067e27b40968ae0a4071cac3938af10c7e190439285ed07ee0fac9018a09015a0632901caf90e4a1ca458b872b162a1c9c58c871b0be60fdc1f8859307221bd4900885707ae0d0c1a2873f14a227b441581530cb6018425e8af6a4030e442c986bf0dea47fe41f91fd90b2215a8fbc5430a8e2c041fd8af6a3eb17dc1fb83f50156041a88fc7270e52198c280867e8edf1d1c3b74b0f8e52)) (q (ReplayFast.packedGroup 6 0x1c9450d89ff136620044f040558e521c9c1fa83eb0a221a1c519830d04e5014639587250bee17b41fb83f507d6268c0288055143206348f680a52432032c01d801b0106040c21b806481970fac02885ed07ee1c943958055143206343938baf0a22032c5c740a580a21c94395805514320fac2f683f7031a1c9c39480a50e4a1cac02a8a1907d601442f683f7031a48648f689a307ea04cc18687490ed2006c044827314651da6392872b13f217dc1fa83f700a2041c4ed8b6d151648240238bbc8e931cac39283eb00a217b41fb80551432063409985f70be644ea3a1c03723a905fe0d28143163205fa3a0c2730c811bc61f883e3064a183c1944519a3fe1aea02ac7270e4a1cac5d783910b261c6c02a873f10ae1bd216fc03723dd0a9608d801a8307023400d415f867e0bd2095c1cf141201aa077c1a502fd015639387250e562ebc1c881a500a21ca45d685f707ee0fd43b3805515ce03bc4fc854b068a050409f80430242041c5c789db008e01245458b61025606ec0e78a9f01220abc1fd89f109761ea2095c3f507e208aa077c7250e560154573883f0e522eb439385f307ee0fc41f1814f02622e3c181854301de0ce41eb83290cbe19fa077c3f707e217cc0a783e30e4a1ca43958bad0e361aec344832907ae2b7404ec66321ed01563b387250e561ca45d6805513f202742a18b8f0be60fdc1f88511029d0276392872b0e522eb43b3805513f217cc1fb83f1013a04740a7409d8e4a1ca43958bad067e1c6c41f86bb0d7e1d9c02a89f905d6027407787270e521a1c1fb83f10be6054c021868910261f6c392872b175e164c0d28bad0e3617942808c3502560fec5b0882900b6276c25f85dd085e1464202852b173504ae392872b13e20ffc049805d13b503be393872905d602962888686813b01445ef4055867e06942a5811f027d014639387250e562ebc3948bad011e01544fc81a70a960d1404e8ae705be1c9439587431462014402a89f9034e268c03e815b014a006c5a2885502ba0eac3a48ba30ef216b40ca40a58e4e1c943958baf013a2b9c1c5805113461c6c03e815b00362d140ae8ba30b121b3c378409d8e4a1cac02889a301de0274872812b16d5028e39487250c1e0c8433586ac813b03bc02887250e521cac5d6805513f20d142a581a7011e268c3938baf023a044c17f919b003601ec0af81430ece1da439f87410ee61d7c0c18a19014602740528a9f13b627c415784bb01e9057e39587250bee0fdc1fa83f1008608ac0828a8b008e276a077c05101de1cac39289a302be17dc8d885f3054a110430881ff0e8628c43948bad00aa27e41a2854b034e1c9c5d7871b07e20f8c19486890cbe1aac35d867f082621041fd8b870e8227c42db84b1102a4902152c15f00a2015403180f7054a057c392872b01de268c1f883e303a20984908860f06521f1a908c7250e5603bc02889a307ea0f8c14e81fca363014402a80692411466e39387250e562ebc2c9858d143204cc5c7415f82be0c34152c7290e4e0fc41f191fb223e19fc32f832915ba0f5a0afc7250e560fc41f5830f039e2a7c152815ea2bf1ca439291b095bb1c94394872b175a17cc2f28c6b0a5e48423e3c7250e560f5c0778729175a1c9c2f985e50bfe1844307867f0a0214ac9028b9a854b1c9c392872b175e0e3c3a18a3101de1ca45d6805513f20d142a581a70e360fc41f181e715ba0ed415283d90f8e1d0442086bb0d120ca2600c3d902821f1c5e0c8430ed11d0e028872b0e4a268c03e87430f4f045c00d474387e20f8c0af832900fa0144392872b1346006c392872b0d121ca45d6805513f20d142a581a7011e1c9c5d7871b02aa28642c983910302457c35d415f81de1c94394815f0c1e46c20afc3d700fa0144392872b1346057c00d42df9432164c08f8183163204fa12cc7c707b1057e39287290e562eb42f985e518d61a3c5cd81190a5d04ae1f883eb022e0c3a077c25907ea0f8c07780510e861cac3928c430bca0fdc0d08a3100fe1ca45d6805513f20d142a581a713461c6c1f880430282006c3b387690e7e1d043d387c702be30fc5e0812b07b208141118a8a82571c9c392872b175e0fc41f5839107160e1450c8ae7168a0b7c095830e97830fc41f183b107ae045c19240ef80a21d0c39287290e562eb402a89f9068a152c0d3808f07ea0fc405c8259008603dc0a089db00c61da43a082230ebe098407782af153d09665e08c430e561c941fa83f118c208a412c474398861cac392825b21762b7212dc3f507c60a6212cc20d1515057e11687250e56023c3938baf0376098454f838f04b501460af805524721c94394872b175a17dc1fb83f5020a014c028923682bf1c9439589db2336057c02c8b61097e179401b83e307ee0684518803900860fd41f8822304b20a5c56e80bb180109660dd87250e5601544fc81a7011e1c9c5d7822d04c22a7c1c782af04b203d4248c7a710b21d720afd19b0e4a1cac4ed85f716da1d0c5b084bf247e057c248523f8022003c395872513461d8601e8a508e872dbc8cd4491a3361c9439589db0e522eb402a89f90a96069c0478727175e1c6c5c3923f15ba02fc1548c21182203c424884890ec230543a18471102e27c4920c5910bb948fe1fa83e303d20a7a5b6c3f507e22db28cdc7250e56276c02a89f91516) (q (ReplayFast.packedGroup 6 0x17941f181a0868720cc0aac81b0ec5029635c83eb0e8a17b41fb8343031a01f439387250e522ec44d4871b0be60fc400d815b023205540ae8117169628d45d4814f014a0eac0d185ad13fa1a241a2854b0d7620f4432877903291ae63a287270e4a1ca45d880510e3647c44fe83450d72010c3b486b90e4e1c943948bb100a201643b646b98e4a1c9c3a291f113fa1ca45d8805107ee17dc2f983f50eee2d9c5b78441152200fc400810513bd0d0e3a287270e4a1ca45d8805107ee17dc1fa874923e227f41a187770d722d9c0838b6f13be200454843438e4e1c943948bb10e8a47c44fe8345143a014438d804306861da63b48b668d731c9439387450e9247c44fe800f143a0fdc2fb85f307ea1ddc5b384410d7200fc08280b08f5301f48ec47498e4a1c9c3a48b670eef014439387250e522ec43b9c62118c11d2639287270e922ba450e87450e522ec402883f70bee17cc1f8834302a611044fe80550d724634406876da3ee2a4235cd11f0e8a1ca439387250bda17941fd8471172619fc0908661186a30ec61985830ace2ea21a1c7270e4a1ca45d886b906860d14548806113f91ae621b8043223e1d1439387250e522ec4028871b0d7227f42a587770c462a4402f89df056a13043b686bb0f522dc41fd8b93024230d43b98c308f530694049923c8edb014426082b50e4e1c943948bb10a96069442088471086206c3af876d01ea050c049812116e20fec5c947778e4e1c943948bb10d7227f42a58043034a1c6c35f884710361db40a046b9886e010c88f81a50e4e1c943948bb100a21c6c02e806113be2a4415a84c10c4633a4666877319ea1ae432f88410cfe210c1fd875f16e2024c07a47738e4e1c942f985e50d12146c2958b9e8e931c9c3928a1d0e8a1ca45d880510e360fdc2f983f105d60cfc343874913fa054c021876916ce0fec5094769897a18842a388448e931ca439387450e4a2ec4028811f0c2a30da3a2c7290e4e487c288867f0cc6197c052c7270e4a1ca45d885f30bca0fc41f1852f06522e7c90283d680ab1ca43938055014a0444288867f0c0e006a39fc1b907e20fac0d9830f2445029602a87290e4e0fc41f180a507ae447c3bb83290de2197c33f84f30e7e2fcc9178bea8e7f17b42fb874907d60fdc0c6873f014a0f5c1f883e300aa1ddc194865f245206d439487250e4e19fc1fd83f50d0247ec0e8821b020e30b42f9814f0e8a1da43d480910ee6012454a47a980a21ca43928a1b242628423b4c725137e1da44d9477783721e9a3b9c74907d617b41fb818d0e7e014439487251542280c0908a9b07f62a543108bce8e8b27a44f0809113611cfe39587270c8d146621b83fe814b447c18880a507ee17cc1f585ed031a1ca439285e50a5e146450d9205142d146618880a50be61794297874907d617b41fb818d07e2053c28c8773034e1cac39487270e4a1c6c39f80d502422e44323877107f617f4213473f8a960cdc0d380510e4a1c6c06a85930722274c09086f50c46188442b885f0e7e1d1441f87770d7606043478a9d171a29fc5ac8091012e2da41fd89d48a331ca439387250e3627a44f089fb13fa27dc3e3838f0b260ce429e85190de91d2602a83eb07ea1d2413981b30036046487287290e4e0fc41f18c4d18ba1ea41eb83290de227e23d4c3eb07ea09cc8728c4d036617cc2f28311014a14bc8818c430c2207fc8c387a9142527e632f89f5a24248ba4f3c1b324491d2602a81b7244a1d224eec1a7068a152c09f921b0d7d03562c9839101a9276e42f881b0eed274e1a28b149377197c304474984c61d223edc43700d11f1e394872524291ea639487270d0e1a041fd85ff084d1dce9078c6a8e930fac0db87290e4e17cc2f283f1158218d43b986110c12198c32f8665061e1d243434773836e0fc41f187730cca045c1b9860905d2183419647738e521c9c2f985e507e20fac914830f014a1a1c34085ff0cc61d261fd8748848b06dc12286088e8f1d1c3c1476980a21ca439387250e3617cc1fb83f10ed2054c04889dd13be274c4d886210a8e482a3b4c5f307ee0fc40a780648ceb456c32d40cb80a21ca43928b490c462972052c65f2459015600b80510e561ca439387250bee17b42f283f707ea0fac1f1808b010602240818055031a02944f884b914262b0432391870c7e43942fe86030c5212a414e837b03fa48a41eb86ad019606a415a867501262f945f5831717f519d602887290e4e1c9450d8a1d141a27fc50a8a0706720e141d486230c9a4572065c0510e521c944ee89bb1396188c0ec8c90814b0fdc04580890bee0fd40418103002e1cac39487270be6179488f80a507f619d432080cb0d0217fc32f87498a5e109a33ac5f70bca17f4095c4a90849032e33a83f507d618d413991870c124394095860d0c2248a41eb80cb105205fe6488cf5062e3302065c0510e521c945b289dd23062a3a052c5ed223e0fac1fb8055031a1ca439387250be617941f883e30d0e28cc200867f230e10dc330866502a6160c1bd80a501962ec45c889dd151e27ec2c983910a8a0484023834102fd032e1fb83f10be6054c02887270e4a1c6c3b4854b068a032c4ef874913751da602887270e4a1c6c4fa89e713fa150c1a187498c464802065c0510e4e1c944008a8514f22a4452e86cf024230ea052c0510e52) (ReplayFast.packedGroup 6 0x1abc2968119152a2bbc63287e7156e122462847e78bee179425190d319820d8455641978c1e18343cf83f507c60a640b386010e561ca43b691990fce2a4408b8a51152a065c52e8aeb0c9629c45c186271699065e30781170eda17fc64b827b14ea065c35490b4832f059c08b8a750c1e325c3068a950c02294434485ff0e561ca41728aa7032e287e5388a730c42297a0cbca7d176a1c9c243870910da206c3c08197164e00dc5e9842d14d2287c365816b14c529f6394872510522a3a53ac60f192e183454a860102ce29442ff872705ce0ba43548b2b154e294c3668a7514fa101c5344aa787ee17cc1f8820b041a31ec5e982ff85fe00dc0a780689523183c3f3876d02ce0f8c30686010e561ca439285f30bca0fac1bd86f10d5e14b408c8a51152a319413f8a5d190e2bac1b0864b16511f9e67d827f19351e7e1fa83e305321c9c3928c251842301c608914909122b3456586cd0fcd1dce0b3860115ba1e7c548803d0ee62a9c58c81eb0f4e2d2a5b0c7010ca52d2e1f583e306f631bc6308c650e02032c1b08c4c964f059c300801a96332a4430887250be617941f883e30a6627fc19481ef022e2a545778c650e022b3459590d295df33dc8f28ab693ff1ca439289fe954f1dcc30886010bfe33f467a9101154e045c54a8ab703ea2c641744ab78e561ca45648ac70c422ada3b9c6110e521c942f985e50a6631bc5778b27022e2a546328a5d0e022e24028877316a129f63938a7d0f4a2d5a595c82917392c9e39487250de2319452e870107ae2e243478b7a95df18446378cf5220233e45538117152a2bbc58cc35b0fcd2bbe5c586010bfe1cac17481ef15d6192c3668b2895d71ca4392882917112a9e5758cc494372dec3258b748f3f1e7c56e49ff93fe286c346868b154d286e392872913fe0f5c3478ad28f3f31bc03c81670c0217fc5778b19164e2cac08b8a5114360d6c11e879f10721ebc3058a350e0230e463d4b2b87ea0f8c14c81670c021ca439285ed0bca0fc41f5837b064e2cac380805115be28a43118583148e04645284b2b992e330c18b836115452c9e1fa83e3053231bc5778613007e059c3008cf90f4e1cac39283eb07c60dec6628361156a2ac432487e69633184c01f81670c0233d467987010f4e05fa40fc84d103d05fe1f883e3064e05fc1eb4aef8c2600fc5778b1582ce18043d34aef98de42ec64b8c8714ba2bae1b087e695d344cc0f24ae78c1631fa56ec5ff0bfa1cac39487270e4a0fd41f18c2515163084611829d0e02014456b8a5d1712306c310867f16a20fec31f4ad780a218042ff85fd0e561ca4393872515be2b342448c111836188c5238b0f0c812b0688f8cec95432e543668b96953f1e2c426879d047209443204a9d8c16439463a4a8997562a243138b5e952b059c30083d58bee17cc1ea47e78bfa1cac393863f0c82118412887e68d9f1c9c1eb8aeb0d962bba052c6d10d9e029250dc6010bfe0fc41f1811714352a36014801a8c3f1ca4393861b0c3e2a3251ac7290e4a014430c8615151d28ae50e8b810d9a2dfa50ec7270e4a2c9c59686cb1655286e19682e893fb447c67749cb909a10ac3e8840c8fcf01e48704167943617f439587270c82022450e87e70116337c51a828319c602e454583f507ee17dc03e810307c60a74036872504a208e43ce884d0fa227f454a8ce10e022b344e58a29017a059c5154a95946a022450e87e719be0a0c05c8a8b07ea0f8c14e872b0e52183c3068cdd191a332c0188493081a2b1c3108ac894531c940528ad70d9e2ad24fec08b0bda179454d49c98c92272405e8a288fcf17f439587270c82286c03e8089146a287403685ff0bfa1cac39383f507d60944139863f08c227f48f387e70fd620e440787af0f4608e41418c3919f527f603e808907ea0fac1398251143628d450e848f09162a5467d8cd104fa00c43068cf913fa43946614a9ba23e160a54ac48f0916325c3088cd0952317dc2f2861109452a2e2fb85e5095128d60418a3494ff0c440f24a35946a022c60a4a35946a17f43b84a3580fa094404485fd0e561c9c1fa83eb04e618fc2308083146929e68a9823a94bb193c3268050946b022450e8a1b184a28d48748567223e305a51ac089143a01b43f5880f0f4608ec1b090e5181928c664b821b17a528762ff85fd0e561ca439383f507d601f431f864108de11841398ca7196a020c605848f23ce1f9c41c87f5143632e488f867f23f232ac27991d3185d286e2ff85fd0e4e1c94371816f0dc1286623f863e942f2adc5a8864b1699284651289d08eaf031c00690f10ead19ce33986088cb71c8c15986250cb5283616081029413194422590df1049281e2df87189407171429549ff955643ac56849fd862e0d840f289fba18208da4fcc4d5059204124fbc4c3237527a626585970bf51966391865893c3134c08149df8556195a0c6c1ad03190336066815a93ab19ac4e9c11b09e126fe1c886f2936713dc3b249b18a9e170c26285fa8f07068c25880c107a717741e9819882c306542b481610f0526a631e840290af14fc09f484587d20f9c26780a9020d210638f858d0de9200604084588f8f154c0a74779806e03ec10f80668eef199c371476d99e609fc64847698522093a3a4c60d0e911d8e31691128e9319a486a474588e2020405846b987ee)))) (q (q (ReplayFast.packedGroup 6 0x29042ff872708b629a439487a507f619fa170c1970d5e17942fb80b9095617cc307852b07ea0f8c378829d1542290452482e103e22c52170c1670bca17dc0cb80b909562a8453486010be61e94220803900360b840fc4aa18c1e1cac394872516ea2dec5bb8a1b19f233cc346862315f607bc53746f18bfe17f43938725164a1bc2534cccd092633ca378c6af0c1e2a2435781670bfa1804378824f03ea17cc2f2860f0a5617b45508a690b05279e4f3814e954317942fb8197017212ac0b387290e4a45945508a4119fa296655a8b7a8de31abc3078a890bfa1cac3938aef0de20d6c2f985e50d5e183c29585f7032e02e425581670c0217f41258aa71482116c22f8a5902d626e64e380bf018226e2553c7290e4e1c945bd8b7716f2286c67c8cc319d633ec3468ada8de32cdc357c6af0de2184a51cc7291471287e3958729143d2a8e5bf8cb68ee71cac3948772949317fc2fe87270e4a0fac1f1837b148716043704a3d99aa2d5c67e4a27970232624e4c26704991abe2f985e50a5a065c3098a43170e02e41f183f5053e17942fb84ab02ce17fc2fe872b0e521c9c39283f70bda1abc18881a118862924371811702f605c42c1845b16e228f45138cd1199a27245534a3d8e561ca43938725158e2b345648acb155a1b3466a8cf70c422c1a513c49318c9271e05c872b0e521c941fb85f707ea2b0c5678ad315a2289c32480bd19e6271c51e8621020a017c55c4a43832e02e41f183f5053e2bf2520cb6d1696334251cca411546290c3108a38970f2e1c13e828719692e1e8c28c849703322428d8c8e96ff32ac28d8ca296e743243ce4b7187ee17dc1fa80a902052db6247849319952d9e2ff85fd0e4e1c945acc3750dc52d5e28d8cee96ab18042ff91e896a7334428d8cea9697122c66f4b3782ce18042ff85fd022e0dcc12781f505d12cc6872860b18f92cb68728b2b8c1631ea542c7290e4a01445d3862315092c362f685e50232160a367c6cf014a1c9c1eb86cf0d9a2c32585c3e307e20c9c67d8c9719f2330c66f8317161604646754b0b87ae1ca43938567161a2c2c366868b22112c9e395872700a22e843668b3a963311841ff4a498bfe42d23d2c72914921e9250bc72b0e4a285a58bc7270e4a2de45bd86cb16e52c46393872516b22d4c3658b56960f00d489890b695431c9c3928aa1014a2ce43658b3695af2b5c20848219072208257ec1670bfa2bae3008aea95f343cc2274af587ae19245814a498c2a18645244aa18e4e1c945508b3095d70dcc127419795d6065a579c61516791bc639487250be617943784a418e561ca45204aef847e1902575cc610bfa444c3058c3e8e6f003439b879095d300d45744add87c60fc4193872719f6325c67c8cc319d60c5c28d83d7160e1b3456dc6cb22112a461f183f1064e334466a8cd319122a4465d4ad78fa61c0441c88210ca52a266288a8918d52af63958abc94371cac3928a1b15852af687d8afd07ad1aa613a90fa832f312439285ff0bfa1c9c0cb86e306ee1aa254ac25704751aa6354860d0e4a17fc2fe8727032e1b8439485f30bca15fc378c6f115291aa639285ff0bfa1c9c0cb86e306ee1aa255acafb0d1a2dda544c51b18b91e9639587a48d531aa430887250bfe17f439381970dc2158c371835b02ce18042c0816d0afe2b842f985e50a5617dc25187290e4a308c6108c11181a305460b84890a362ddc5bd868d22111aa639285ff0bfa1c9c0cb86e10dc62a243548377007e0fd41f1829902ce18041f8832702d605b40748a51082a107452687e70eda27fc67a46a98bfa1c942ff87270dc61b84632837707ea0f8c14c872b0bee17941f883270b02128c52683d715fa1aa45528a8fa2023382526ca4d18852a2639285ff0bfa1c9c0cb86e10ac61b8c1ad83f507e20f8c14b8c07184647742c08377182e30545458327181a308418b910904fe2b5c345911094fb20a4395872914fa1b345298b410c4e2c7253ec72b0e521c9c5444a7b94fa31823d2ca7b0f4a2d5253eca8f10531ca43928051105229f43128b6495671b548ac84e0954f014430a8ade947b1cac3948a3c9547188c3128abc948b1c9c3928a47148a1b2c51f4a4195b229043138aba952b14b43574a918e022be2547c70118d5065e5348196947b2b4451e8623159d29a62378a6894eb297439587251652192c5964a73882229c600687d1109a1cba534c5fd0e561c9c31f4a678e561ca43928aad156a2acc5588aa30d1a192467c4a4f909a47023f3c72b0e521f9c5888af30c462bd2526cc6b062e3132525c31721f5292630b8a668fcf1cac3948a4d149e18845244197832e31223cfccb707ea0f8c1f883eb19062c5c64e47739606292c3118b04832f065c62a46a98be617941f883e30a660bfe19689fe832f059c30085ff07ee17dc2f985e507ea0fc41f180790ee6183c306829909461e7c0cb87e7022e294454a8aef14c6434c534848919124314354835b047a1e74426878b03ca0784188820b041a0b9463982ff17891aa630686010bfe1cac39382e90d522cac3248ab10d9a2b6a534c60d152a18040b3860f14a217fc6688c9714ea00d41ad823d0f3a21343c581e503c20c4455382e494c701e43938725159a2b2c52fc6cd0d9645123f3c3f507c6183c14c85f70bca183425187290e4a17cc1f5837b0de2) (ReplayFast.packedGroup 6 0x292453d85f70bca128c39387250be614ac5298a6d147a18c41bc86e70ac6480c3c58cf519c2308c03b80330fa2113a51ec5f30bca14ac395872919fa33dc51e878b16ee286c5ba862303ce29ba3f3ca4918de18c43f349c787aa292453d81b702ce33ec3188a5919f218c43f38cc30e4e1c945a98ceb021e294c6108033148244b42b189c694f717dc2f284a3036e059c2f983f107c6325c64c8c8d1936122431887e7064e1e2c2958a598cda18223c5c78b0e521c9452c4a778e521c940288b890c422d42429c03321b11fae36a88530fd5292688f8a48939306dc31689c894db29042448c14883718cc04685f70bca106c52984aa94a32bcc59347d18e561ca43f2884d0fa2103430d8617170520ee0db883a94931b242f985ed0bca14ac6328a510c662922528d10b14a129a601984932259294e0b392031485294663285f30bca14ac36485ed1493160c54485f70bca128c58b848918a91cd639a800c948706dc148803d040128ae5968cf2943b189452943d583ae0f540b38a2b21fe1aca3bbc7270e4a1dda4dcca1d014a26e2428c0510e561c9c4284a2b8e520f540b387250cd61aac2f985e5223e14b24dcc7270e4a28aa1eac62d07a9214659486cd17090f561ea816713711f5e661831719f10f5631681b714860f54044824f04ea314486281d7149a07943c8880f0fae0f8c1f883270be61794295872915122c143958b0307ae2144207864922310f563f38c6f036e075c5218089049e0f8c1fa829f022e294463283d514f5290e2f985e50a56075c39583f107c60dcc193837915222b745218275149a2a2457a88509487075c1bc85f30bca14ac5488add006a0f8c1f8832706b6290c5248a5d13fe33b4662810f149a2af2524c1d7152217cc2f2852b15ba290c5448aa69487075c1f183f1064e17cc2f2852b0e56120c5268a8910a20f5c3258b02943f03b406249e7a22631ca359c1670e521c942f985e507e20f8c192852d0d65271e1bc86e6937306dc331860890a329345448ae89077059c3044823a2d207923acc80f0eb11f9e39387250cde2d623c9c03b00351e2e39487250f16439c1eb478b8d161a4457f47338e6600323b9c47108b51bc601c801a8d5f1cac50f86af0c4e188c5a646af8e561ca45c18625169d065e41485f30bca0fc41f18533065a065c3d24167a23e059a20ec20d03c5106e2be845e85ff15ec37042e1904620ea130c60b18e1090e4118850832f1a443f34167832e02e42fe872b0e4e0fd41f182e10c22183414f82430a2609845c3816704060bfc4ff8c99196e00c403a8a9f03c10bfe170860d0c220fc41f1832c82cf065c170861104c22e1c05c83e307ea0a7c30681670bfa0fc4632841d05fe33d465b841f091e338422f8581083633f41938a49198a0d84533441b832e0b843088261170e02e41f183f5053e18340b3860105fe33d451c841b0f4d107e395872914762b243118ac685ff065c170861104c22e1c121851301720f8c1fa829f0c1a0fc417f441d98ca065c170861104c22e1c121851301720f8c1fa829f0c1a17fc2fe87270e4a120c20a8a39192233d4658803113fe0c440f287930f161f0442688270f3a194c8a0870106b629b2130c2430a260b8430883f507e2098420e8229007610dc211441d82ce17f40cb80b905c218441f183f5053e1804127837905c218341f1861107e21bc41938c6504c2059c2fe819701720fd414f8601049e0d6c1218513083a27fc64c8ced198a00c40878a4d21f51076394872514ba0a1c6488c9919361c041fbc0511712188c53b426182ce17f40cb80b905c218441f183f5053e180412583f70bee0fc420a841f083a088c114826102061aba20ec1670bfa065c05c82e10c220f8c1fa829f0c02093c12185130c1a17fc394872707e210743b98287147233d44ff90b3064d1dce1f883e31922326441486910e021f9c64d9163064d10760b385fd032e02e4170861107c60fd414f8601049e090c30683f119f233cc41486910fce0dcc1934243832e02e4170860d0be6179412186b90a5e065c3088b8701720f8c1fa829f138e065c05c861107c60fd414f8725170e2b4c3948ad10e562b3c30685ff0bfa1c9c5458415157218846798cf50e02290c67b4243832e02e4170861107c60fd414f860d02ce18042fe83f70bee17cc2f283f10496093c20e8773044608a413081cf0076040c12181650a5e120c4dc477385c218342f985e50a5e10740cb80b905c218441f183f5053e1cac392877314ba2b3c3248ad28ee70b8430883e30c1a0fc467c8c9719e61bc41938cc3062e1dca378c2e102ce17f40cb80b90c220f8c1fa829f15d510760b385fd032e02e4170861107c60fd414f8601049617fc587841c8d5f01940b383f70be60fc44f3441d832e02e4170861107c60fd414f860d0be6179420e852f0e561ca45378b7516ee286c3118cf2883b065c05c861107c60fd414f860d0e4a0fc420a841d0f4a32446798cf5050e27fc56983270e022d9c67b42e18d5e183c54483f50d5e0f8c0cb80b90de20a742f985e50c1e14ac2fb84ab02ce17fc2fe87270e4a2a84520845f0ac60b843718a6903de2d5455a8a5d092627fc6694ab58e521c9467c8ceb196a33ec661836122122ce43468b3494d317942fe85f7032e02e435784ab02ce17cc307852b07ea0f8c378829d1542)) (q (ReplayFast.packedGroup 6 0xd3436350c5801e040c08082c500d1430e043801aa16f010410050b585360a7402082b903fd42ce030835502a52e7e336857f173d33e6538840c99a70d2c1934ca381d20384648c2bb020d32260168da2990b00b46aa4ad384ea2b4a63fc489089531c600490c298bb07440e9825105d62ea262acc6118be0fe2628c19b052a03a23c7c27f0f1d31263308bde9863043c61847c5870a1bcc8fe87c4987f44e411d4c3b8afe04645c84b3584a22cd261cc57f0dd530d61cd82b707f130ce89c82389847080c6114c31862e0b523c7c10f062e077c3c6878f218e43d411c8a9f05a930be2308518985b10dc1144c2383a6074417582510f630b543d88238982f15640a74c0d821637aa603c30103a52fee0cd832c949f00cc5274b558a362d52582c10d16092fce2638424960b00b45824beb8b8e14ba5f2d18f0e0d2f7e18082e4979f0c1c0e94bc5899e283236dc6db0d092ef62808ba0976b042c39d4b7996f21fb25d8c73d104d2ebe87a8734975b1ba437183c7140d2eae08d82e6949f122c5274ba984762e8e3d882d6974311842014b9f823213ba5cec4e90a2610042158b54865f2554195c32f07ba0caa527ca4f08192e6e2b1846121d12e5e280840082c316b40b04b95862e354a2b8c20b1a2515b62b685710bf52e4e2808402972319b42784b8f86ee27725c6c42b07f92e2e227916f09bd1a5637f869496e32dc4225418b82e606b40c585fa970b45bc22747598eb21e8a5c0c10f1f012dfe3fb84dc96f70dfc3e64b798e7a08e25bbc43708011b9e21984248dcb1b9c30186e496e32dc43f44b75850608e25b8d11509b92db60178d4e96cf12242054b5984fa00c40f24b57a18608e25aac035081d2d4e0868de496a310041ff854d0b3617ea5a7c4dd169b10ac27984008d271a4c31381e296970d6c18882e89673158c2264b3784fa08e259ac20303a12c9610181fe96331e8c11c4b1587fe100c21584f3081e44a43c54b0f80561ce2583c7390f660b52582c01f0e752c0e1a4832895fb0dac57e4b01860e08640e94aff85aa04943c54afd86e20fe257dc56302e92bd62af81388b4b16941d2818c95e70f140d04aeb81da026a56ec30315792b6e28d8f5095a70c441004ad18a26120c2144acf8ea61e8a561c54d08011d4601580ed003a1ccc3a8809a8f070ed43c14abd8cde0ddc55cc11705cd2a8e11d82d7153f094417581d4949f112c4f2c42b1631278e527872e93bf06cc8e149dd80fa04440c281788eeb10dc01d806482c3068c0b041a5834a46720cbc689032d09160b3824487130e243ba49bf869246aa432c1b9236d03560d280d48bb31c842ec485993c62792359ca9f0d65215e17f8aa2909b0bfc5bf48438e46277a41cc72113b9057e1c5815e9063069c42b481d8e3e26fa40dc721240d205e39191f4902b01f4912480f869e45ea3f0c34923411afe39086be8d7b1c8435e4181834a0602382c71d0e091c1e38e87068e071c7438146bb8e421aea07ac1a901e903c60d480f08287069c0a1413f834e04fa0a0c1a702811bd638f86f48ddf1c7c37746f38e3e1bca32bc7230cad1f0640d87e08f03206c3c0473b8f821cea3dac7c10f691d4e40787528fdf20c43f74805908620123eec8430fb9202642c88088f7b21643de480790ca201a3a8c8390ea11d36426874c8bbb20742ee4813902e1772408c8150bb91f2e40985dc8f9320442ee43d98f960f62396c7c907b10036396800c8e771cec006472f8e5e00320c9c1a3032506560d181948323068c0c840f3835203ca0ccc1a30331196e25e865a93ef16f44fb4a078e4a281a55ac729231528360d88a0c93c306c44f047c7835e1f1a420c38b10812a9e3918b00863b06d418e4aa194ba2e2a083c1b1020d04060d88100820b06c408241038362040a54fc16721fd06860d581a0849306dc124465d8e5619720a9c1af02a505360d7814c829f06bc0a741f9836a07e20fec1b503f92a46315910a85d306e417441ff836a07fa100c1b5040107ee0da81fa8e331c9438c46c78e521b1a0e8c1b303a107560d981d485cb06e417242e383720b8a173c1b905cd09360db824c849f06dc127424b836e092a38bc7250e2d1c5639287148e271c9438949c980fe27224fcc1b113f12a2e0b3915e951302348b24a7b85fe328a3cbc8430f2d29be16c87b104751f361ec85dd23461f323e1c7c307b11f3e1ec87cf0f99296616c823d0f6345dc3d84a53807e10a2524c4df147b118491949e78ac6137a256c51b0ace12b40038009138f113c3f3d16f09c112b628d8567095a002c89644ad8a36159c86c44a7821e446a150c4ad0bc6129a14dc29b07be0a8216fc1b705bd1f4624489b88f17043c26e476999c2146c66c42ff8c5a0bfc666860b13cd0bfe88f82fe88370214148803d01d10f560db80850ed10bfe17f81670e521c942f985e50a5a197c35542ff8e4e1c943c586330fa20f5433682fe87ab1f443f3878b14920f5420d8c9a8fa31e2c319808d1492271c22f8a3d14a616043e88cfa94a729241ea8a53193528f63f38a4907aa28f4529c78b0c6606dc0b391c2947b294c64d49c78bca1f9c2fb84ab14a60f5462147d1984a124c51e478b94920f540db81670bee17942518a7b138e1f9c3c58a5314da296467b8ce3184a00cc3e891e708c2473a52cc63114b11e2e3f389c707aa) (q (ReplayFast.packedGroup 6 0xfd41f882610f821c0464d90e51902088c1058a870d1a28da130c82b02ce065c85b90bb21ca0982415c1970e82059c13c86090c5220ac3a4832118c217b42f28583106a31bc42183f507e2323c65590e5216231dc428c22304162912421c7290e4e159c62190bb0d021f0456a82db0d9a2aba415ca2b0e82059c13c86090c5220d439487270bda17944158843196233dc33f8681223e0c0c03c870109e60b6c2c18ce9186e28a42b3810d14ba2e2a421c8350c161ca439387250bda1794340911f21ca0b6c2c18c771902159c3808b270c2a2e9a41aca9d19b920ae5988cf4902f33dc38089f108fe01523ebc07908951d0633287d72452197c33186610e82319439587270c06190431f846f102e29341eb48178bda17942c1872b0e4e192c359881716262c243658c6e902f192c39583f507e21d843808c9919c209fc0ec85670c3a2a0413182228faf059c0cb90b70cbe199490147418cca065c0b38741216e0fc41f1865f06511f06394872515be01441fa83f10c4618845238c2d157d1db60448379049d1d0633283f107c60c943a04761993633f418b8cc68e83197c3a0475188a2160a3a0c5f30bca31ac4ff911f0a5d1c6e0378aea8e1301bc3a846b399da1c04677461d99721c0465b448586e6093a1c7c5f70bca0fc41f1803f008212a41968a7514cd09ee27b8194832f2a442fb85e509460bfc0b3872b0e521c9c1fa83eb04f2065c66e8ccb194e337c13d8bf100e20e3c320825104e612141408c8d04fe00d411c879d217e078430e861915b112166658cdd0bee17cc5e48441085a285a1c7ca9105fe09e40cb8cdf19ba17dc2f284a3071e43fc50b438f871e18d420fc3fb14650e3e54882ff04f2065c3018ca704f62fc40388cdf19ba332c2fb85e50946059c39587290e4e1c942f9864704a20ffc2158441071e2aec646827f006a107c11c91010f3a432485f840f03ca144c34786ab19c10e3e39587270c8e461c509427b95220bfc13c819719be329c6658cdd0bee1794251872b0e4e17cc23f863f07fe18a42208ce321de30545368283083e2dbc40b42798e561c9c3028a190979065e13c8cf305fe17dc2f28a910946059c0cb8c2114821acc13d8abb170e107a13dca9114820bfc65a85f70bca128c8888cfb14c609ec5c341978106065a13dc21b1655065e13c8cf319a20bfc65a85f70bca2a44251872b0be60e3c38d80370ec200f42208bd31472065c64b90e10d5e20a4216827b14ca12143848843105e21aa38dccf30bee179454884a305fe308452086b300722e1c55b8b6f083d1ace6108cf319a217dc2f983f508822f4c08283ff085a11fc4e880ed17f10e3e13c8a91071e308400d8a4105fe17dc2f284a307d60f8c8888cfb161a26e41fbc11706f50e3e13c85f70bca2a4425185f3071e43bc23f844107fd0e3e2fb85e51522128c07182ff196a01e40b387290e4a17cc1f883e30036045c661911119f60d841c7860307ee0ca435591d70a590fde58681670e521c9410086ad16150e3e661810907ea17dc083804305fe32d4395872707d61904128827314de3174518821b0d661f5a13cca910bee179425182ff0be60e3c50b844104f2123c8698a5d0912440460890ef006e020c0718b69097a444400d83f723c912f6395872707ea0fac0d986050e810fde53d82ff0e560fac1f18b0d022e29141bd8cbb0c460d8455842798bee17cc2f28a9109460e3c50b844105fe059c395872707ea0fac25e82790c5218fc320847f04e606cc304866d0cce14ac50d885704fe289c140c21b157509e625e85f70be6179454884a3071e285c22082ff02ce1ca43928279196232e41408abb170e302c01b87c107ed0a0665c8cb1142e1ca43928b6f0f82014430a8b8884f317dc2f28a91094612f455085f3071e285c220804305fe1ca4392828104f20a0c3b68b6f00be018441587c100a22e2438d861521de306a3e0caa10e56192c365898510a21f045be476d84fe2a840b3872b0bda179455d876d193628d432586cb223e160c5be471b8e521c9438d85ed07d601445c489d913e606a426080f3068a152c3af815517820f640a18391023a063450a482b84fe0a0c021872507ea0fac54b8c251936192c877821b17fa09cc6408257153112f62fb85e51522128c3958729158e2b2430a84bc902f1c9c5658725159a249436686cb155a2b143e0cb0d0bb305bc00d44bd8bee179454884a3124a0bfc0b384bc871f2a442fb85e509460bfc0b3842b221212241c78ab7124a12f66588a63221633da1c7d109091217dc2f28a9109460bfc0b3910319621db41418c1b007a07f41c7911322310e3e17f8cb104f20a045d98aa10e521c9438d85f307e212f43258817171220cc41a882b105a151c3e091fd233e10c42ec804315ca29ac4068153153227cc1c783450f9d446667b83eb07c60144428870106f6028c67a4a978e560fd41f58cb917ae0a0c13f8c25193643bc10d8bfd04e6320412b8a96a2271cac4c2911182ce442e31491c2a2133334881c5f70bca2a4425190fea203297439587290e4a2b643248adea1ff1cac39486170c362b6452e8b82a1f718a44ef50f78c561dce0408772957700e40fe4a178e561c9450b8a5d1576192455f50f180e208e2875c07106c229ba3b0c0110ec1439e0178cf8a1c32f4c679820d192d4366315845aa1ab) (ReplayFast.packedGroup 6 0x1ae40e8821b03ce1ab43a08cf303d233da3a0c42b085a29dc5eb8bd30e022f52357c05508562fd43a0842d0d5e2f8410d8bb88e83182c5fa46b98c52180c02a842b02fe09d40b387290e4a31e43a086b90d5d1dde17f8055085605fc13a8cb107fe11fc2308be900e632d430b8a088ee32a442fb85e50945090617f82408e7f159c8a941e996c233d202ac05518c104ae3b182ff152205fc0b385f70bca0fd41f8822304560a440f484370255015639f862d00aa06dc0b389ba8e7f027402a46b983ce1ab230ec1b922ad185603c9144814700f404191b2813b2a440bf81670e521c9c39283f507d60f8c32f8a8b0d5619fc279809d0c520a640f380a306f6096c0528cc7245e27f212dc5ed0bca138c2c1409d8e521c9c32f867f09e61a045458a9102fe09d40b3872b0bda179404e87710c7e118412d86150d721cfc2b185830eee0d6c30e922f197a01e48a190e88c3b2a4430e8cd88e7f1ca4393865f0cfe13cc0b3872507d60f8c370837b014a33bc9178cc68d73073c85546158e521c9c32f867f09e6059c655922f193d096e051824080ab05fc39487270e4a096c30a80550c521ae433087710dc61b8433f868106b608fc2b184f305d60ddc64f86cf821e445a35cc0790c5205fc13a872b0e4e1c94320863f04a2118411c87a321be43a42b186610dc1107e03c841e80ab0154637461580aa27f412d86150c3b18a40bf82750e561c9c39286610ee218fc37186e104a208fc2308563195643a403c8b788c2b18a48ee409d82ce027439f8608871f0de44e4425b80aa2a4467182458c521cac39386410c7e11fc12240558d920e3c02a822d04b60fdc116827902fe0fd41f1829d0532020c570441f96f2112a12dc60b0d922a442fb85ed0bca447c12d8583014a107c0e7880d18ea10dc2518c730fa231ea20fc7290e4e27b4509425b8e561c9c20f8646814b1874052424184b605fa065c3f507c606d414c405582fe01540db82ff0c5a18543b88241097a006a052c0cb014a2a1230ac0550c5a05fc395872715de2a443648b0d00aa05fc4e491ed0c2a05d230ec72b0e521c9c30e80a50d962d0c5a3862314b518763938b270c3a188c54186cd14a918763948727174a1b3459e461587e20f8c35c811705220c9c52686ce80ab1b24548817f07ea0f8c6538cb7053a0a6465a803d036a1874028882b00aa01ec00d8b0d07ee18543948725174e02945a443f787d60f8c1fb482b8d9217dc2f985ed0bca29ec251911f0912160c295884d162d1da60b383f507c60a7414c803d03fd0e3e3b4911f0c16210c41586c9152217b42f285831076159c1c7483b8e561ca45ae861516b50e3e364817f04ea059c393872507d60f8c63b876321ca476c1bd8cab084a2c8458f8483071d20ae3648a910e4e1c942f685e507d60f8c41a8c75223e1d8c2c1837b16362c843658b1e8ed31b2454885f30bda17943b48843152220ac0bf827500f208f43d190df10761f045608567089d210e39487270e4a210c30a8b630d9a2d92421c72b0e4e01443668b5e9077210c30a883b00a1210e394872516ca20ee3808c648ed3447c2c1852b16221da4665482b8d9217cc2f685e5223e160c295885716211f065488a8e8e8331ec63e8b61190112f61fa83e3007e010414f424582ce1c9c39283f507d619844ef86e3048a09ca0bfc7c102fe18ac3a081670e561c9c304863f08ea12f23e0c17f0c561d0441d479f850e00c40f047618076109a0bfc74102ce05fc3a4c1b70c5a1822359c62d04ce01fc12543d792661924496438f80f2297a130c11723a9065e87187a282ff065c0b383f107c609841c7868907ae05fc193804103fa1acc3808741032e1cac39487270cfe1a0402a91fb039e47ca359c26107c60e3c0bf831107ae1d040b382790c1218a41f5837b0e521c9c39285ed0bca32d466183610d662d245a386cb15362cf2359c36119be1c942f685e5223e160c675856723c61a2c59f417f832e059c85b8c65071e0f5c0bf8689032e1d040b382790c1218a41f583e304c20dec39487250e0201443cf87c104fe321c30a836116910f5e1c7868902fe09840cb874102ce09e430486290e561ca43938cfb198e338c65c80790e9242dc3b08c9b07ae09fc33f8681223e1acc5558aa923f6188c3c74749871e09843449202871f1d040b382790c1218a4637838f196e0984662836102fe1d040b382790c1218a41f583e306f61d2426c8ac08e93338439485ed0bca160c676856714a10e3e13081970e82059c39487270e4a0fd41f883eb07c61d2491686ab0622144c1c78c9d194e32ac857856709c21fec3da911d05a90e3e3a081970e92059c3948727071e32f44fa8cd8871f1d040cb922d02ce1c9439486ab0a260c443a4872b0e4e01e41c78ceb197e0d848578a5914de0b6452e82510f66191c86f84610fad0e3e2b391e3189905fe0cb874102ce09e4304862907d60f8c130837b0e521c9466e8cc1196233dc0bf8cf50e9248b43558ce90622144c90e417f832e330467b836119e61d040b3872b0e521c9c3448701071e05fc0fe88170cfe1a0423091fb039e191a130c3f507e20fac1f18c55032e059c41590b70e521c943a086ad04f218243148b2d04c232dc64c827f193233f42f685e507ea0fc488f90e50b06214463e4261965a065c0b3882b216e1d0413c86090c52))))) (q (q (q (ReplayFast.packedGroup 6 0x2f62593cbdd00e2311a525c00b000e292a590c51b18d12c7e038806f18112c5e0d881ab227d08fe11f857d18b12c4e0d881af00c52c460d881ab007e12740704a1d822e2872523c1b1035a02ba11fc23f148e2c36586807900ee3022586cca500ea304a523c23f03622c34609806f148e2fba586c23f00e601dc5ec81b1148f11fc5234b0b9622314a3d4c1b1035a02c211fc1ab035a0fa41f0806d047e2c4c5858b0d00f21ea46544b0d835606b41f483e119ae1ea608c872b02e20dec0dc87a896172c345854b13847e314c5888b13162d2c6e17882d6962f179c2f7838f0b052c4e036811924552c460398bdc847f08fc6298079188d08fe0368011035a06ac0b8803f0bce06c42fc8c5300e608fc25180e4847f06c40d6823f23522f72586c07900e22fba585cbe700e632923a2c1b1035a1d1212ccbc104b12c2633282e495fb2ebc16c4aef836206bc101804700d62eda575c34b03fd2ba61a7834703fd039e13781d481cb039400780e695cf05c42ccc59903192b96031806909a6283229ac033091629ca298c5350bc214c2570c0bb15bf0ed40cc4ad9868a1aea56ac5cd03412b2e23883fe959315542a68426958f09b413483f8950f12642508a870bf62b1621a84269583021c24e845a950f104c54383ff0b36100255fca6d17e6197255dc2bd13fa29b44fa4ab794da197426a8066935326a43434ab38c1e4602557c4d302092ab626485bd09552aae23a826f01652aa63e9840c814b00e4052835103a5029603189e101492a7654e8aa19542123c249904e9543417c2459054953b3ad475684891d5d2a6e2df86df0e292a662ad8a978aae1002548c3cb14b92a3e2dd85fb1517153c5614a878f9a170c200854d0bf52a163198a651512109421487d18b761f42541c56717152a06044824c94fb003c53dc24d049607440ea8a6f07260ef415c83f894ef168c0c64a758b3e0632537c1d5069e0742110c22103a527d602089f494db134432e4a6b843607441cd81d294cf01042144a65811a116a531c56709c1297e2e4871694bb172438c4a5b8c2242da52ac567138d29462de85c309e11f462a787d0949b123c2274a398c2201040fe8a39049d291e13384bc948b11b421a85fa948302343198611008205fc0fe8a3984960eec51bc349145128d61278a29049528ce1e28a318b8e0682515c3bf034128a615f839507f1285601e8a14944f30f45df8a1b836206bc01c8a1a943b06ac0d6837302e1286e10d8062943306c40d58a14942f06b40d7811322e5285614880de942701d439d49ff8cfa100a4fec4c7057a19724fac611084927ce2fe86450c8227c6266865c93db170c2fd49e986020b8a4dcc73703c526c62a886c690af1534271852e90a3047c418484d867e1aea421c1b3003520ee23790d8906b199417e82e29057157c0a7482988fe0ffa40bc0b501620b04082405180a230d2407c05116a1062e028818a8adb01442b6480d80a22bf23e8c05113d11f3602889b08f8301448d747a580a2453a3bfc051101d17ee02885fa87f301441fc440b8a36102a3bbc65d057a097e12f824a8ee300cc206476d8ac6120c22f4769836e45aa11bcb35046d1d8e2dc83b90f991d0633380548e0f218c383472b823215fc0b94729a466137a393c1630dc51c9605e80bb083d1ae630286070d5f1b840b586e28c3f03dc03245f78c620de412645f384ea29622f6c40d0bcb27943eb44e58c621db225ec07f01650fde8cf881087eb01040ff43f180fa061405a43eba22a137a1f1c075018909e60c281110275096e3808ab2848b00dc8eb42418eb2031a0bfc08d049d059e215812b891600cc89b91e681af010421340a58072086c034409d831a05c202ac1b722fd0146395872702fe2a4402a842b00a2337404e862d048a338c320823f025620a430f8a7d0d9a287204eca9100a2027467186610149032e18b8ae8814b0144548809d19c618a40b382790c1102763648a9100a2329c66e80550e561ca41f583e3106a186c30b8cbd06f60d845a0405180aa10ac05283ff02fe0144065816704821824314847f097a109c04e85f71522179425480dd01ae100400d825b23da0fdc0ba42ff80f2450c3eb424180aa10ac05283ff08fe11840bf80510196059c25e84270a2602742fb8a910bca12a406b848304ea1cac39386030c82094420f840117d2006c27984e500e604245b88caa814b01440b38055085605fc25e84271522179439587270bda06dc316876302561824320823f04820bfc1f88c79014a139c2c143f180a205fc25e816700aa10ac21382410c5a06dc30491cf08c2182c67988170cbe33d217fc3f507e20fac1f18ae719ed09063168167036e18242f985e50cce19b429741e982d21dfa0f3c20b03c1027602a842b02fe059c25e842480a309040da81e700a2444466a405183ce33343b88cd105fe015439587290c36185c0288b83013a1c043e041e7848201542158a9103ce434c2038489085a2f4c1ff847f03d218d459586a3843607420f4c17f07ea0bfc0da80550856059c39587270be617941f586410c1209cc10d87690f4a1a8c29941e782fe09d439587270eee079c320863f04a2118420f41e780aa10ac0f3863507fd079e31486030eee01e4120877100aa05fc13a81670e561ca439387250c8e118420f844b0fca207c23f86af04ae) (ReplayFast.packedGroup 6 0x45840cc91538e8e21ba639c27f0e721e443d1915295832c4424e8c731581457e16c827506b605fa8a8c30d22a231828aec1111de9456e08b8f8ca2b3045c7b8515183a609441019150a2af09fc8a9c239166a078222cc56f08b101563378054850329ac140821b0d4607fc0e982b707862ba41fc514f95d201428a5c3c706494526370914587821c628a1c30b03a944fe1488a38a26f1a1433f8353136140f6318903ca2571bb41758684a2430944124511f8c1a1d0288ec1191f21441e1058031220d335e0188cd6a237045c7a7511982223b9288bc3cb14bd272689c91408d531acc35489c8a22709d4888c31114b5120623d8480a2130f940a751078e6e1e7a881c4a1093217ea880c529094210a2626cc4d00cd43fe13e81e68513160422e421d85120872147c0711c5d0876147821c99af1ce466b50ef891e2822872c2831865438e0888f008d530d6c35450e1893a2c445424c7798ee079286cc6b1078e297a869c45113ea1f4453345218a42109a85dc20d03c133d608c8cf490a7122c4294447888e138285bc119022e416a859c1191ea942c62b38f5ca15f0d8411e50ab82323e9267ec1111de533ee0888eee99e70464679444ba26e112a67bc7ed18fd33d608b8f8499e704447784cef8232045c7184ced837a084a675c06313c201a23b7c76f10c133662158cd899d301bc39c4ce3a44e078a061c755018533862aa85590c3d337e2c0845e99bb00bc6a94cd981d6019a66bc7a3166d335628d8cca99a309d42724ccda20e1382665d12b09b9331e18d8200998b146c2074cc383fa08041a4822a99833f7c1068fba997b03dc0088cbc997f0dd41264cbd8c3e310e62180669977177c2f584a2996f32dc0314cb98a36104265bc14b029e15740334cb58bbe17a42964481890217ea658c51314cd32ae16182c901651d8e0d1876299530f0c0284ca782ba02d264fc529095132761dd83f8993710e40324c9987760ef452d49ed88be2d744f6421d87f20c6c10e81fe992f0f240d04c8f835e06b409a4c8d87961c5a138c747109109ae138826b07f1321e08582d6990b044c19082e499030c8408b82e498fb046c1724c7b84fe3a8a63cc5950b3611723b6c4110eda138255cc373157131de1ad8275049d31d6894840c98e71f4422f4c6f857a0a5a60dc7f709bd293e03b8a4e8ec71c743b14bef8a8a2fba5f4c1a717d119d60d486748a6b01dc29a424180ea09020c5c07d03150fde0d383f6971702045c540a584360292522c433148928e651c8a5a9823130c60d4bf1856a304232cc2ab0cb12cb62378b2c94f301e453c471b803a1c6a066c0830199214619e88509483290452d40d58e3e03525dbc54b17e113062608bb696f300f45bc4b698c562da24e9c5110801089e33889d2844b089c1f6822494fb098c53e4ad98a962b6259ec08116792aae0408aaa90af16ec42b4a19810a286250ac085142927a633289e898d700d40f04485811212123edc03b0fb520762c9881c8fc30f0c3f04c358c6630d2056c3a101592c460438b1094cf18445334b49879a2d2256ac3cd15a9035e30880d6943b022450e45f7811217da415c35910552a6e1e08a9a82ff18cc0bf4c658aba42ca5d5c671175531860d9914a989b006c032811118870d540a74c378992040a61ac08d08b930960da917c984311bc28c4c1b898a0ffa60ac3df07da0c925a3c367168d304626080f106862eda605c6650d051af62a386210d79300615b829697fb09bc0e846598c9a19625fccebf1db212247644bf58bfa11a41ff84c508b52fce2fa83ef0bf20fcc1148a6708812fc61a286bc97df04840a184fb232a1d9a5f4c54b068a300233ac2b5098219d25f0c08108b92f5e28d8b1494bb183c3044a018dd21b943338a5c937b06c40d689bd012628025eac1ab035a05d25e9c6690a4e13c25e4c3f307c20a725dcc5f907e619725dbc2b50cad06064ed8180976718ac040847508b92c6e0858b1a8fcf1f9c22640cb8a36032a5d3c48f0506107a4eac6990d8d201604780f48d4f19ac08d82e90d4e275228ec811100a14721fbc721068a152c1fb86bc8e5b05a43964ba5864247aa5c5c4710ee6117456087c107fd2d9e5b280350fb21032398c4890802100c21584610e622d9a5c4cac90bf52e1e0f18b83806a321259bc075166d1d0e300874296fb16ec2964b79852207f25b8c2830ca129963198a64815b02b453b4b6f8a0e14342fd4b6988de11725b2c0350e752d8e21384c508512d7e1cd830e87470e8c15b82728483090411e4b5d88ba130c22f4b5b8c52198437b86e88ec310dc3b04b518056123c57c4b498b9a1c52547c5970802132c5474b4785260a2c1fc46038c0619fc1a98684967f045c173834705d12cf62388458819b099c35989c9036e11fc25e80cd016929f63168a7c946f0eec0ea8a3703a52cc626f91590da52cb641d85bd08b92c2e33086310dee114e37486e30796281a11fc23f161601b40d681b108fe02c21f5d12f081908fe596823f0ac6114c2418b3109e61144005800707fe10ac20683eb0fa92cc68d68452964b0c4459281cc965b313c229845108aa2b045968bff00de2f72596c1b1035a01b40584b1f8c1630f2229c06d08a611bc22d4453836206b4036863308a62cac0588b1e965706c40d583f307c20394070803d05312c7e58f8be700ea)) (q (ReplayFast.packedGroup 6 0xfa42f783e106f62f542c1811909ce45540b84acd8bce17bc1bb8582954b0c4494d80b9161a1ea412881b1035e073c031929904721e743d190bf21be0b6c8828bd51916158c526432d87c2179c38c929b0bf202e425483f305321ea412883ef036206b4196929f138a28145668aa518a64a246348c4108c2024c380831717ba31b4625929718914a6e1f783e907e60f8494d52998bce17e405c84a907e60f8414c83ef07d232945e18c83091e0a1c94c529f891e314a94ec5f50bf2110294dc283050e320a94cc1b1035e27ac4e2804714754a5e0d881ad002a02c294ac489091e303a0cbc19704714a2e945844e8f534a541f983e904e601f43d4529587e60fa4949c47f04e54a462f381ab035a17bc0b9817106f2160a589c031188107ae0f58b12944b0c3464749b7836206ac4db469d8cc617d42f3867f09da1a742994a1184fa31aa0c5cbd50bea179c0d583e90bf20f840c549c19852043462c418b86f6045c0c549b7944a28444e080c1136d28460d881ab14214a3e2f381b1035617e401e928d89460382945c23b0ac60d6c5ea528998c6311c5d38bfea50f4a1c6678c0f174e3282943cc47250b4a1460f8c05083f09fc244841ea50b122c5d3841f04fa3252941c5090a1e17ea940c66b05c9430e01b90c2a4ff19945ef42f784320bdc0e9527d95321b1a57ac55715e9302e2888c0aa4f749cc10083c907f149e6307832124e549de2ab84eca4eb080401c822aa4e707fc15c8200a4e318a45d64a078e32281c2e28226826315640984c858cd63212749c2c5020d3a467498e9909123a428c8c54d0b3a17ea404c5b50e3a0ad432491908f8f0d44096814e8ad704bc3e34445888a161c3e588090ad51e663cc886ea4df020400d526d837206d4192526b9146006a934c18d14ee167c2015267874209ca932c2c104e5236646c801aa4c7029c50652618576092a92fc21f03a1491e3328301248d33a60188ce8a4bb144409c525b88ee0ffa8b1c611050132a603880230e5d32761a38c9c96ab09fc0f04659868e19646549162906f071c16b4693906e42fc86480350a360c5c3498b5485f30c6417c82e4a4b307540e882eb0406338a92bc5950b7e17ea098c131029d2e265c484aaa4ab0b1c0e846718ce2046c277523d98f248f2929c7e524a3207c5b0524f890620ea926c5310a5e153c212433b86fe0cea63ec67118f9492e316824ea493135432e433b86761f0a3d3c1b701121e9a923ca3705cd49163318011243a13b2921c66309dd490633086850cfe156c1a986c6a47f198c28084eca47b15344f650e7885a439a91cc5950a9a16ec2fd5237899210921cfc67f073e0c3a90ed21d080148ce1e28326a45f2d748e6845ea45b1a0433f86b1073a0d1c099830ea4570d1c1a68680a453157c1ac86c6a01306d40d98fb90c164022912c37b077e05ca911c019002e06140b9521f8fa211b43e6845ea43b100c3e884ee927324e449e8407128148660b885c102f1485613e828320351bc60da86f0a4130adc904521384fa0a1c8164a1fa2ce287a908c5cb0955483e18681d2a417127466f51e381b605ea8afc7910f66457c0f2476d8fb21fec3b6421d8c1e0872543c03f150d1e0e2db8782a30b022c8c2485380ee214a5f7c58f17dd19d6391867494bb06d452e428180720a0264dc03b193502961f680a4951f2a3c2014a35810a28d2880c60f23c540f6317903c997f00fc88046598c6232fa259c4b30cb12cb63158b2c8c3f00dc30f428981160a2266fc08b19bd09960448264a41305ec1e4829ea40f06140b85205831e05ea89fc57708bd060e0db81829607290c5bc83d5146a0eec5814ab3836a2aca612c6610c52309250cc0411432021489f5199836e4662663c6f70dc128d6307803d052228646638a34a407098c6305201836645e28ffc085049928d65bc829123c628d2560c087093a00fc5604a53893a294a870c03f21c10dbe37b836ea3f7045c7b051f9822e3e1a8fbc31716b147d62288642a3e704446ee4ca7802a329a894c6f70c810c1e1838220881f00d426e9129081d47c633091a2851318bc1444cdf8c5e337a8f6c2630bed1d063078740a3d300d413f8237a3d20bac16b87ad0f5e42fc863823703c147a60e981d5040609444fd81e0a3cb153435851e386460a5410051dd82223bb28edc65f225743d412182d722561b4a52ec65f14b947663c8879ea3a71bdc31f436980ee01bc71742658c5a09941b4824c89230c040ea425d89220972653cbb308ea09bc65351cf858a04128e0c5c50e2546163159184a37717fc37b8b5b0dc627cc1ef8a06a36f0d2419351b3879a1c628d8c06900ca46be1628222a35b006488551ab84a2190a8d4c7372209452637b914916b5468e37b8684a3430c5c882519d8062284a8cdc06f1bf1376e0388dda93bf18bc4ef441d805a10728ccc62d1375463e13181d0a31b01c46e84a7b8c5a29ea8c5c01504de2ff402f80b2a30f0a0c11e5185892a126c2fd84730ade11723c4c0eb0f112bf603c836115f9460e32786d4a303159c1b08614a2ff01e42274a7b802a098c53d49c980620d8403a89c8a2fb159c5a8c07716a145ee2e28716a2ef045c0888e5895831094560842899af01d466b50d9a1b21aaa8b9c1171f1545be08b8f88a2d7044477b516986c235d240bc59f102d0a0650d8280a2cb) (q (ReplayFast.packedGroup 6 0x120c13a818b17ba0fbc39d8739104e1e8c328823d047219541ad825123ea2f52072c09b18a62c44627808703162f7407283ef835a06bc0128023187a30a418691b881cb31040d881af01ca00dc58b8b6700c9039662081b103562efc1f7848301ca09d450b820d18bd0fbe8738c5e844f2eac50e8c59021e312a0c5c09b0e8a314a0b7c1091756270204dc09b044e110c08d86290dee2ee4320409b8886089c08d8c4707d20f8404d8bd503160dec5ee83ef044e026c1f483e117aa0dec1ad8c6d188e29e42b38c590a0219c204dc2270886311c03c811b0bce06c40d581ad0bde06bc2b1858321d204643f187ed0e9e1cf40b78171175e01f45ff8bdd0922009412b82390e36026c5df872513ed124661e8b13144a0754614830100462ed4625416f8236311c1f483e106b60dec0b7823b148e2f741f7c257092230f2113c4430bce17bc1f78c6d13a21b545ff84e7002200fc113823f0b0611345d786630fd20d6c3a482430da61bb434e44e78daa2ffc04283ef18da274422181b10356038406f84e7090609d42248c630fca207c5b08aef18d1089e00882268dab0fbc63689d100ee11343f487ed21ea4454121807718da274422185e70bde287462586d50212044408c8c2918b2160c26f8bd506b62eec16b81290e751b5604489d1088606ac0d6817125220d6c33186d30daa1d243768c630e0231a4306869d8a021a724e8c5630ace316408c89d087df47b41f74bc7a1864a725e1cc4f161a00bc5e14b1380562c4a2fac1ab035a022c2fa8172975706ac0d68baa975f06ac0d68bae9787289c6204bbb836206bc0158033177e1dd46274baf810605c25d5c57d011605ca5b3c48308562d9a130c1b904c12cae4d981909627289c5894b21805a2efa58fc46f0c852c3601a8c4e95df18348cc43ef87de0fa41f983e1163e3152511c66f06ea0ba2273c5e7036206ac2fc928c809f139c0274a21836e47ba50dc4830ee1285e01a873718d5089e0d581ad044d283e01489cc940b28148a049f7817e28843ba89f7144517d62be85810be927460d581ad011205ca4e2c46f07fd26de244844a921f08240f047a98ac605ca3a6cbaf05ad18d604485f5835606b41f483e108420dec0458170865b095c178890e82370fcc1f085e70bf226dc2518aef053a1ea41968a1b04a217d4220811b16420ffc2308635174e1d3231acbc7138a332208dc5f50f520cb450d85f9136e110408d80290bce128c5778b0d036206b46098bbb1832307c6079295085a09bc22589d1141e024c5ec411b87e60f842f385f9136e128c577829d065a046c30787a9143606cc2fa820108820c8450b86348e9b333c5e8874d19e12c861f983e10bce17e44db84a315de0a743d4832d14362f0c650874d19592bbe19681b1035600f404180e093d7199c90049b7865a046c4db852713d6299a4dbc32d0236183c3d489b7142e48042104a178cd2199c21049eb8f520cb402081b30bce17e48eb84a8936f0cb4020811b0c1e1ea4335832103fe073c640411b8f520cb40d9811b007a475c196811b007a1ea40d985d901064a3c30891ad003517662f381ab035a17bc2108583022e089e041817282370cb408d8611008226dc3d48a17161a06ec1288a2717fe314c6238c69185200ac00f82270bb21e7440f89eb18da318c566c48f05062d822ecc251047208ec13a835b03fa073c5d542278bea179c29789c114ce1cec39c84830fda1e8c945411b865a26dc3d48a17161a06ec08d89c1144e2ffc6298c29189e3164017848b003e2c84539411b936e17d42f38533044e046c19687a90366301c180886518fa07b42ec49c58e9a336a4dbc7a9065a286c0dd83ef07d20fcc1f08bc9144e0ca45ff8c5514b61d34627463587fe18d4304474d8bea179c2fc8405085a129422089b689cf1d34397432d9882139c19682510bce17e41f08c53188e313c5668c01094a2ffc13e848b13892b3604184e693d70ddc2bf8bd4938b01b400781b1035e08e44f589c50f3a43243b8842b009201945df4aa5966e28168608b5889cf0cb43d482510bce0fbc0d881ad07d217e41f983e109460a64595826f154a32946598c8318122f9c94a8287140a271404984e6954b1ea413785e70bf20cb42518b2b161a0fcc1f0829904a206c40d68c53154a2b346678c95183e2fdc245827d15dd2b3655283f307c20a640d881ad252a2b346028bd904fe2bbe502809313892b361f983e1053206c40d681af253608e450289eb138a1e7404990c9217e2f8c5f68c6b15de10ac3b84aa5a50a303c5d38cce89cf4a1c652432d865a318a210c5e707d217bc1f0837b0b062f52196c42101060cb45ff4421865a10841f983e1053206c40d580df17fd108601f8bfe865b179c2fc80b909520cb42738bdf08422a941bb8bd4954b06ac0d68acd022e2af48f58171001e2a92210c60d0f52149c210842900762fcc6034bdf865a139c335860d0bce17e405c84a90f5206ac0d683e10e2e2f7c08d8527084210a435a800f007605c416d8bf303a52f7e2f387a909ce17e405c84a9065a18341f983ef035606b42f7858317aa045c0b9800f084a2f7c16d8c2d03a52f7e19687a909ce19ac5ef44e78bce17e405c84a9065a18341f783e90bde0f841928c490e2e0dec27386b517aa149c2c14c49865a183433392010f51139e2f381ab035a) (ReplayFast.packedGroup 6 0x18c198808f015602a407b90ad003204e402181b5180a0e244938953127e22ac46481d9023e3b9a1c4c1b5071222fc46188c103b2049c77343898b1e2fbc44f889b024e06f41c44c0591fe22645f788ba86bf0d7c2dc8c04971b06d40d98b8c980f06d40dc91b6980b0d840ca91530e0930062d985b9132d2ffe0dc81b3025a0c3a5fbc5bf02f52fce00c801702f52fb60bd8b218032005c0dc81b7077a2c825f3c27d1cf12f56303801917a92f8e08582f119c52f7e0db81b31faa2f76305904697b32554203894c97ab15542a784ec97a311fc2014bc98c163b6a5e3c607003213b42dd84ee978706cc7ad8bbf8c163eba5dec2090042285a5ddc257004a44e487844bb8976164407886f323fa1d72093c127024a22521cfc607037206cc1a8839e977306cc0da8224976b2414483862111f12ebe00c8013002e06e40db819d02e603a40b88579077a276e1cc837a81df276c0774bab836606dc1ca8272971b0d541114b8b8032005c0dc81b724492e260da81b7056e0a625b7c10f05ad17ae23e85ea96cf006400b81b9036e0e4c9124b618032005c0b845eb8bd6100a222c5ab096211122f5c5eb0bbe287a21cc01308712d3e6be8dbd062e366208ac1150a062b1a5a3c61114ce2d8c593c5bd0bf52c860b9839706f52c7e1b982e895ff04343d687f315fd28a62479253089d060e514818281cb146c08487ad0f6643243fc80e4962f170c1ff84c30f812c4e3318501158d2c46018827d048110e63008439246e326a563cac709d9059e201840108c2059a586d13318d501ae0359246958f01ac90e4a8f80d6453a546c06b25052a1e0359190950b01ac91e4a7f80d648ba4f6c06b13d929f603592448cb301ac32c4a7b80d6495a538c06b2471291e0358c9c948b01ac90f4a4180d62e2251cc06b24f512060358480946f01ac8c24a2980d629ea513c06b21a50876035821c944b01ac881426b80d609aa50fc06b16dd28760358b8a942b01ac5a34a0f80d62a1a4fbc06b158d27460358a7c8fa301ac3e849c380d62a3a4e0c06b146d26f60358a28901f01ac522480d80d62a123f1c06b14811f360358a3880a301ac02847c180d6203a2b6c06b0ad91ea6035880c8eff01ac3e6476980d61f023a2c06b23991ca6035877e8bf701ac2fd43f980d60fe2392c43308d20ffa34ec06b007e021c211923908bd1676035849b0bf6167434e46d588de003c00980111076105c1ff469d8c7e191434ac2c314d919c624e883a8c6b159c3f3461da3d619bc1bb83110d2a1baa11cc821218e124c1418b71047219548d545f9810e2cb22f7c083033a328a2f3c077091617660198a710ee110860818a0d24c11056307861c87e718a455943ef88c211221f4c46f08050f8620a83fe860311441ff425d86c206aa11fc48b23cd089e237862b0c7d07ae12e80f4836304448ea41af84ae1c220d6ca7f05d106ae39c90ca8317022c22d416f836e283a08dca1f0e6502de013884a813718ac322406b816e045c0358461016e2e4c62c840309e605bc08483e907c2026c26f856317aa0dec144811b06dd026e0358461016e05bc623929717ba0fbc0088109002a026c0d881ab0fea1fec863873b17762ffc0c580df162209d42738bc282df01ac23080b7252e2f741f781090136046462c840309e605bc39a911509be158c5ea8c3506f2314c4e88c6c82df06c40d581af17762ffc50a8c4116421dd458640b780d6118420180b702de14040449290816f05bc0358461036206b4623811b016e2f741b781eb04ae30f420181d50602140421041eb80d611840b7811b18a606c40d680b717ba0dbc63685e70bde100c2808c590b06159c4de418b80d6118408d836f172617620b7c06b08c2062c0dc83ff02de2ffc5888bc682df1d140f58c5907e614440b784f317ba0fbc04d81ab035a2eec39a911509be022c3d441eb977a01aa0c5c06b08c22e4c11381eb0e8a2f741f7809b18b2062c5ff8bbb0e6a445411f822700d611842fe83f309e6137c2b1808b08b90fce5d0806a83173164113874517ba0fbc04d806b08c2021c5888c4f07e617f40c5845d08b61cd439d8563090644543ec85f589be10342798b8c87e707ac11fc7690be907ae3a28bdd07de06ac0d686070cca198c33082270c6a05cc2b18a8d18b2026c03584610e6a4454394418b989e06c40d58029161a00bc06f8c4103d62efa04dc06b08c206c40d6806d016208fc035846117ba2c9c0398c3518a501ae04d8c5300d601b411f8b6880d7026c629806b02de089c181818a844f042411385f48317042404d8c53191e05ba035c09b18a618ac0358c6281cb2d3c662406b81ca2ffc0c58bdd0136314c035827505060a1c6238c41011a092c12883f303761c2451343f38bce06c42fc83f3035e20ec255861100821dd4661406b81ca2ffc5dd80e517fe062c5ee83ef0136314c0d883f307c206bc0358c4f0e66459c2378775177e03b406289c30906299414e44e784ae08e2035c3ef036206bc24984910e761ccc3c887d922ce1dc4062842b01da2efc035820318d6310401c8064892300cc39c40e583162f7404d8c53036206ac1f483f3010e2c440728a15007a311c06f80e104ea120c6318491178606ec12b827321e21e7440f86510caa026c58f8c52892306c40d580e5142a311c04d8c53010e00f406f8c6301c2)))) (q (q (ReplayFast.packedGroup 6 0xfb42d5885d09a6132c1c5869308b60ac408e923b0286023c3b5827302d203cc05c848d017e42b44938d6a90bb06942d585af069a0d5c36186c50bd6169c2fd83dd06620d641a980d1041e1d8c00c80130c02109442e925d0b152176303895712be255438a852b0dae138c3424805899e0ffa3b1c1b5037206cc026804706fe0e242da85ab0716134c462897712de0b3c54d8960871721f4449888b059e2a6c43f438992da134c4424387841a0c5c7fd437f99820824108900e841f175c2ea85cf0b4e006400981b5002e06e40d988a1113e226445485b50b5622dc457871515361b5c364926b116a0b3c1d4837f178e1bcc6608861041e1f3a0d2c1b3036e0d641f283ed0712069443888a9096a0e1c453838b2526226a025c04b11490e2e1ac81a5071222a443884b5070e229c1ab889906a6227c1a688a101a21b0c3038013036a06cc30081bd07161a141fd8425114a012c6028c0887170d5c1ac81a511320d4c44f81bd071222a443884b5070e229c00c83e50cee04e4455847f0715162e60f8bc68a8b3bec1068f06871717ac0d9818d112a049c0488dde870f0d64438835711320d4c44f834d114203442f58019002e06cc19883e507da0f7423083870cee04e4455897b0716226c05981bd031a049c6ef438b8032004c0da8017037206cc0db86390dee22c41bd926b059e0ea41bf8bc70cea0844660438790e20ac40d481b3036e0cc41f283ed116a1c7c1c58591070e226c139808f0dea217443081690f9e03c41d780b9215a22721c3c4610c0a094432241a58712034436281b3036e0d5c1a9835906620f941f68c29100a23cc47e8875096a220c13988ef070e0abc3b188fb012a069433b8876834b23cc2f58019027223fc0c68545024a162c45d8bdb03491d8e2f580130c02132c2fd844107f610a447f87d10b8e17142a28903119e242c2c2876291070d5c40288fd071221d425a888308fe23ea441c08f06ae21d41a988f3069a23d40d38017037206dc19883e507ba118405988770cee1bdc31c88ff06f624142a2858b11ee1c8c15a893a90ef2dec4844805900a30a41c4801706a60d3419883e507da0f74023887d10f6221443b808f08fe220c05984b1110e19dc4488b7b871616445f7488790f6069c30381b9036e1a1444386f70c7215142c5837b111a21fc39182b312770ea45bd487790f6181c0da81b9036606dc1398877037a3304167887f06f624ec44183fb234524ee230836e900b30a41c4801906a60d6492e869381a21b0c36281b906ae0d4c1a6833107ca0f743498677100a23d447988ff183e049469e480583662f1c4028c1f1276254c0928d45041634da402cbc70bd606d443d893d185a24fc25a82b11a721514090814111821dac0c6816910091a4e30386850a0206e40d9869311ea23cc5a78c1f0c16359a60fc1b312760c5c60f8d72927706d40d98d6305e234e2349c1b503662f1c49d84410d26178c6c08d791ac634e46bd852b05e2146c4a0493b8bd6181c00c8013002e18140dc81b70c0210a43738a71127617ea5e3c1b903662f1a614c38901a21b0c00981b9036618041ab8353069a10942008511172e30f44a688f9110230a45a786930416359a61ecc3d009a012443a4c3d8c02004c21281b918521a4c6048aff8c163662349c1b3185a1a4c60f82f111ea082c6a246939a6e35a46b98d6f1ada0c5c28d869315fd30b60d9893511e62d3c18b820b1ae530a60da81b31ac6182c6be4c1f85e20c5c6a44b4f836a06e45a74c19841634e25e3cbc71acd304e2bc86e89103011c0268880981f17143704bc7836a06e45e34c09837206cc6b38fd9085a3f7a602cd73062e358a5e3cd77041636624a7c1b9036606dc6b291691acd249e47881bd1219232618b8ef6918b23d4026894c871303441c484cf07da11fc08345998b7605ca1c4c38907fd14c63058da48973049408f88c88713034436285eb0c0e006400980170c0a06e40db860107ca0f7426985fb088210a420185bb0b8e171433b892681a31b0c36285eb002606d41ab8353069a0d64198804300c601a426985fb0b4e0e2433b84b90fb60fec28085110a622f1c4a78599132a22d4484853f122a05040ec8765126213dc85680d1017223ac1d881988b33004c03183e507da0e2c4628599114e22a42c884b112f62fbe37a84670fde21724bdc5eb036606dc0478273031a226c04b8894918b17ac0d981b707ca0fb44c0897b0b2212c437a885d0fde119c0478273031a245c04b88ca8b33010c0da833107ca14fc48a81410ece47f437a85910b12164c47d897d118a07642cc892301ee42b24a7c8a1129e25744aa8951034e1644258871f071614fc3e591fd0de92f1e3038019002e18140dc81b707ca0f742de85cb0b92249a49dc5c70b8a249e37091de897317ac009806900c6134c2fd833111e6251c38f889f034e24d42d38043036a0fec21b8501127614c42c889410a7e05045e089151022076425884b9123624f44fe8944922b3d8c7b6851b1ecd0e26362835906ae1b0c1a9834d0712100a45ec89903b222721c4c019027217ac009806900c6134c2fd8bc7008606cc0db833107ca0fb41c4827314ee10dc6028531117a24fc48a88ab1192047c0de8ee4917b06cc4938bef117a23040de81271dc9249e0d9889f113622b409381bd1e162b6c78243898026) (q (ReplayFast.packedGroup 6 0xbd427acb33080e10ba17ac39706fa0e841d2839d15c6057c58e814b1526025459185a302862cbc5a1815d07a22ca415784fd167616ac25f83e50aae054c079815503521c7c27a8b4513621a84576833307660f620a9c04905ea054a27ec71f035212fc2c4881910be0df41ed86f30d921b2c38b8b4487a312fc0d48b430e3e130c2fd85590aae27bc5a0833d07a22cec2c48819108e114630d86be87a3130c2fd845109fa1904314858282bb168c2d385cf05e62ca426185fb0aae1e945a0885b1035050e1cb815f163a0e945a1839d15c6050c0ae89ee84272ccc2d98a2c82870cf4024812502861d9c8fe884082bb0e5c1d08a930296025459185a3074a2d0c2c6815f163a12fc0d4871f042620642d382f302ba2ca459984c30aa617ea109c397074a2d0c1ce8ae310be21020aec5b30b52084a0a5c39702be2c741d28b43073a2b8c0a5875d23fa061c1e8815d10822cba1e8c3e50a6e15240a789ee82bb052c3af8bc1072e057c58e839d15c61e541cb83a516860df41d0839d15c6057c58e814b0ebe1d748fe81870f6e162459d8159145a05742c88b230b9e1e5c3ad84f715260abc4b383e507b6054c45a8865165202f40cc8adf07a20ec45588aed137e0c9452b81d719d91ede37a8b428f4b2f043cac55913de01242efc33d0281054e021804902a627ba2edc5911645052e0c3839702be2c7425f83a115260abc07a804913de010c1f2814a82bf0e841d2815f0c8d16ae05e8159145913d61f289d485eb04bc4f742f38b6e16ac109ca2d02b22cea0f5c5e10bc6177c3a287a5168a1b2c59d41bd900e15a20afc15f07f60e943e885e1073a0f9425a415f872e2d040af85430bb5057e1cb8b41072e176c1cb839d15c60cfc1d28b430fa207ac59d85890bc20e8454983e506fa0f6c27a883f0f2a1aec34481bd05ea27bc3dc885b0f6e057c179811d059a31940a98a5700860ab410981d7062e0c9c57647b9872e0e945a1839d10822b8a17ac12505ea1ee440184fa837b0cfc1f283e7037606f452b822b00c227bc092884489eb16248fe91950de61b2c5a285c51666136c27a47d18996168c1d0839715260e945a1839d15c617ec29b855d0ab615544f78b41165e0cf4092858d0fa2057c0dd81bd14ae21148ca84fa908b0f941f387670286010c11547d18f72485c09f41eb872e1f4459983a516860e741f285a70bc216fc2e085bd168a28b459481a307720fec597858d03d62d0425ac6c70cbe1a120f5c1eb072e0e945a1871f07422a4c1ce8ae306fa0cfc345884d108e212440c87cf096a0ab44e78a5700be21122edc3fb165d1496334852509e107ae1d0839715260e7457183e506fa14dc2ed85390a7614fc5978b1d13de04bc0a9806100ba010c52b89cf055a06f445e8b23012a07aa45ec5390a762cbc1fd8b1c916b130c3d248af9d2a485480348a787260ef41fc48a5808218440fe83f503a6074444dc3c3151d225641d8b690ed22712448c4fd0bf5222e3198cdf0b020de45004887a24629c459e488380f22d5a440c50114f921de28d8a6890c3159c08783611506137c3fa90c7109e460c11e47ff8ffe353a42ec55b098a17ea025c881009621c23ffc1b9172a357a325c925130a192c4c5476b81823a423b1c95103b2249237fc8bd11411b1629484288d871ffc0cc46938026018c26980688baf227402388788bab40841088fc48ba702fc74845d1899e162e26983fe8a57133426883fe888b21d4009806311fa005c46780e1017a34721c5c1b9036e0dec36f86c9088a240a09ac31701a33e0428d8f84809b17ac30380190c0a06e40db8357069a0d641f283dd0d8a1b0c09a804d0dfe0e2c47a889901a214ac2fd85bd0b96170c48184f1119e24043488f7d1f163ea41af84db11ee23fc1bd86770dc114ae26484c509c721d4246c04911f103461ab835907162264026813501a21b0c36285eb069a138c2fd84af09921234262854911f1138e47a85c312021a446af448d87160d5c43a835311e60d6444c81350c0a06cc0db833107ca0fb426384c3120a0ad41d482730c7e023c33b923b024a23fa1d4c6050c850e2e09a80d10d861b141ab834d06b20fb4608838b070e22821c5c5eb0bf60e1c1588047118a21f422084a102090ac60da81b30562356a1c3c1b5036606945a782b19a9a082c6a741a5836a06e40d9837f034a3d2c107c2111ed106961048386809b04d406886c30d8a0d5c1a68359034a083c2f58607003206d42fd87450b7a170c45b895f09e2265c1588441122a25dc0268bc7062e357a158c5cb11da06d40db83ed07ba128414c81051266224c0ec80bb008e3482107cc11026906962f5890b18221d1209ac6c30d8a17ac30380130c020d5c1a983dd034a169c2fd813511fa16d42d785ab1216240448187150dae1a1427186e70a5504d636285eb034a169c2fd85d70baa173c3618607002618041a9834d06620f7409a8935127a16d42d785ab129225044a1871515361b5c36489370d0a251c1d4838509c61bcc2958861084a1f3c26982b110f504d61ee833106b20d341a983570d8603440d2820f0d8a17ac2d385fb0ec604d42da838a826b2f1c00c8951059e162c4b1813502c6055c4c185ad11bd0e2e068834d06ae1b0c0d286c50bd6169c2fd83dd06620d641a9820f0ec62f1c2e985d1002e18140d981b707ca) (ReplayFast.packedGroup 6 0xfe2353c57f173e2af41bb91eb0cfa1b941e386a7140d29be23791bf1389295e237883b165a295a536c0110b86109a30dc61b050649443ce4a698cd213c252bc40307fe13145464a4da1c2023436a872516d22cb441d83e90b2a290202cc07d149a06cc00d882900b22ff2098c35102612936414847f2315291e04081b317fa329c5788aaa9463002c004827f219a2d52516c0351379280613e8b37006245324f7c0410c2207f24e7c577167926fe017801d0e7126f65aa90c105b526c618b81e2892b126c24a8a8d0bb6203c2014239892600cc036862b138a11bc215823915511a5637b83ff06de1a5431f497b8da2194a4bbc51b225925b600a8b12928f008458740d9836e02241bc84e5003605ec06c83c914611d4610482111e2914de77685371ded17a62f085e90ea124fe93a82228a6f146c778417d82fa05d2271c70b0d8e0fb432e4445876a14da090c55b0801047e08f8121127d04f609e84e3088924ee1638222924f19dc55a84009207232477548ff9a8a306469b48c58c6e22f633b8402916b08241058d8a913709fc1438e6a8bab221c2ea8d7e910f08241058dba90bf044c17447078e3a0eb4383833a87730ee4382485b822e01aa424c5e30be214b2422c4cd0bf5210e23b85fa87d711841f548418046342241fc4690bf5117631787731596448c262845c9063155c33d90d505c9206e3308629198d17e62809242892f17e40438a1f092e20ea40cc6b10d5a0f048bd4813a4e6080457488a6900709bc23d836e8d8b183436247df898a134c07047d18b96037464b47c58b8e28aa292c5730a49035e06b8b1713e91ef628d84dc8f730c0c58447b78ac6214a3d2c03d22011e5e30789ea8f2b0014001877186c22ea23b3c4cf0c851d7e8a390df149d1d7621486e7110d1d6e03b8a4c818701bc01580ed01861cba17cc66b05f200e4642860f064249e417488a7040107a63de836281e303c40f482128deb0cdc09f425f8c5a097a361c3bd13791a861c98a468d3f16f426185fa8b87170c3e045758aae479222ec62f143e0fec2ba845c8c3701d48c345df8ce2225223ac17b02e60e5c53b4359869a1a7c55a415b8cca1a0c0dc89d3022604e4432813b06b2015c0ad441d96ea124c5b9877085bb2ecc87b85bd08ea271460884030aaa46f42fd42db84fe43c20fac2db05ba2eb20f9c1f303ea226a1fac61107e9098e044824b8c5a098c8c7824d0496075453782b9114d0c1618b841c8257043c0958f9b08de043c0858b991de104ae085810f1de204ac2308b988257042c0878ef1060a182c7aa85df1f22356421681b3021204ac73981b1007a0c34630851104d2074c09c822986aa08a22efc10f0c163d5408485df1ce6020c01b88428bbf042c0878ef1060a3e4408486a109163e6c04586f11ece186c085810f1de2182c7aa800b0012177a350c10b021e3bc41828f9100121a84206842b13a51a86087860b1eaa1f6489a86a104a2074435182031ece1e7c7d346a18216043c778800b1f4e1f4c8638b750c350c16085810f1de20c1430dcf770c16480c7aa4305821e0c147b3810b1de2002c0048fa704fe182c8a88f548bbf09f48a843058216043c77881090c22182c7aa89d30a220a04182830d02a204e22edc3ff0802130c54645cf82e628ac0bc45b984a20d6c54045058a0a2e7a2dac42916c61d122d5c11705ce2cfc02845a78cde02248f586591571168e15d8aae83d716c40f5414b8b62052a2cfc831075616cc13d87648a87480413945418e3e0eac3e2421d8072087229bc5b90182193c8b244b3896603041da86c289fb012419b8549028112a62de84a889eb2324773445187961c521d1c63f0746190a217c02d04120f4618b8be2867f0c5c583433d87320fe2035c06b24fd0bd63eb807921e50bce1638a6c84270eac0cc41eb8d161c120b4c3370281057e2a1884c82bb0d642af917080af015c0a84153899617ea0a5c6910e09050e39183ad0c921b342da8be48193057c200859f072e050c4e783e70192169c0c482f31652132461b85fb01a6153410940c98312052c1cb8143139e0e945a1839d15c605744f780c9145a05a40f540c9872e050c4e783e7074a2d0c0a5815d13de054c08180c9020e00dc4b38af682a7069c0a9885f05e905761f2815c83d7217c1f3833d05ea041c02181ea85eb0df42678b230b221bd20f5c3e7020602e40a0876509ee064a0b4c1a302960e5c0a189cf074a2d0c1ce8ae307ca0f9c90b8153020e010c0ae85df13dd05760978c1682a71c7c25784cf0bb620620a5c39702be2c741f2853b0a92052a0a1c39702be2c741f281430a8214ec2a48b2f02972ccc2b589ee82870e5c1d08a9302960254591815f163a12fc15781a9074a2d0c38f839d15c60f941be8143165e05740a982f5067e162440c881310be05a43ef80f307a22ca40f586f287a312fc05e8a2d0b8e13d219fc5e1164612fc59d85bb116a17045998b29145a101c05e80f30ebe1f7421742f587ca0e5c0af8b1d02862cbc0a9839d15c60e945a1814b07422a4c04a8b2302ba168c15783d105ea2ca45a084fd167616ac19f41538092054c2ac89ee867f0cfc25f80f30ebe467c22842f5872e0e841d2839d15c6057c58e814b1526025459185a302862cbc5a1815d07a22ca415784fd167616ac25f83e50aae054c079875f0fba))) (q (ReplayFast.packedGroup 6 0xc0647181250dbe263c36c8995060225541d885ad0b121b240ca86ef0ef50c0636c8607036a06e41958c150d361a8434042139e9606f63058f68824b181c00c81b50c0a06e41098301066604944cb832b12aa0c5c3468993037a250433c86e30dc20d6c2b1867b09da3d9c0878ccd16dd06f60dc81b5065625540d983171e96181c17582f109ea1bdc28886848263146c7b9412586660c040988c01042606d40dc832b0dea1b0c29b864b0d221c1c3b786dd0cee255c4a9853909b616140de87fd09f20474092882b114106f636481bc8edf06e40da832b0dea1b0c32586910e0e0bac02686070c0a1b24370868512ba155c288814f02c62284461881d0ede2142383c6910e3a1bd4361804d1802068c2f58607003218140dc81b30d9224d433c867b07261b844ae8953061e163429c87070f9612bc54747078b1a1bbe8fe86ee8c9706e40da832b0dea1b0c30380190c0a257c18b864b129219e433d86e109da0c9c48a464b836606d47a5804d00320bac17884f515ea1b1a29bc301042606e40da832b0dea1b0c19986070c0a1b8c33c853712be25ac16789488a6f0c0410981b9036a0cac37a86c30c0a181c37583270dc619e402680190d2219dc27689530d8e06e40da832b126a00642af8af51142049429b433386020ccc383864a8f8710f492d47078a3606e461d8f848c970ccc18082130c0e06d430281b90656192c37a86c3064e331a37ac68b0d1e257a361c9a70d22256a325c1b91f01163e0268ab4864f004c30084270ab60c9a199c9970602084c19981b503720cac4aa868d1532264a27dc07700ea409a1dcc56321b50cce1098301132e06d40dc832b12aa1a344c9804d0d8d0c061098bc284a706d40dc832a8263084c0da81b903661b2447188ed0656235c1d98691029621a45e08301077204c444b853f066e1bd40a08f6d1eb6047410482f1119e23541a7815f87260c3a098c21311da057c47083010772238c36481b9036a0cac46b83b3029621bc348871d026223540dc81b50656235c19981b3036e319c7b68f5b05de1f3c7be827704a6081446988d1119e0d5436143b991c606e40da832b11ae1a447c5430191c623b410981b9036a0cac46b869102be2384303860506021b8a193c5eb002618045b18b2708510c0600c8017002623640dc81b50656235c7c582cf0cfa23520afc8ed11c6084c3038019036a06e427984ed0602057c47284db0656238c46b86911f510c0647688e30426181c30286c90dc60c04026832711ae0ecc0a5886710d247f45e0832711ae23ac29c84f30c0e06e40d986850726207418788b9023a04b437a8896864f06d40dc8326860313cc0f5c6070cfd057e00c88e30a7223b400980170d921b7446c83ad060223a434581eb10ce21a48ca919f02be23541dc8ad9112d0ee6279839f023a04b445c858f09f50c0647688e3042606d40dc83010d220cac46b4301837219e446a8019002e004c36e88d904260c0446b82cf1f150c060dc8213036a0caa176c85d0801084e3008213234e17ac30286070d6a06d402681b9064a0eec37585bd10ba47240098601234e17ac30286070dd616f442e84270602128a109c601234e013430386b50c0a084c1eb86ea8427180400991a70c9619e430386b50d1200640da8017036e1b2436e8ae9074e0f7c1e180e90426236447188ed11be235446985b10c9e0bb446782a70e0e311460e827d19250bb602682ad836a06cc1114213809a06d40d982231802068c33c82ad12d6262c4a4890b12660a9c06082ed067613dc10942ed8366070c60142ad834606d40dc81b30e3a0ee443688630f022bb415680c10c9e2bc47448e991d6a24dc47b82ef040a0bb43e142ad923623c446382b3055a24b431c890c95e303041094aed92c624f447e8925054e0cea574c601234e0134303926d0d69231e48f833b11e1192e30091a7009a181c35a86050dc60f5e1dd926c8737192c1eb864f0c9a268a1a9c289054105b68f8816d118e198437b867f06a60e6c4d74ae387960ef43714adf8b8a4512557c4c30d3e1d1440d49b5834606a44da4aa983ea2eb4193c3bb064d2a4e1de805091ff012c15848c78dee231c9208400919b373c01e8e18918f198437b867f0d8218a431f847d08ee2a042fd47518c1637522a2c8ff0ea2151245fc0bb1db1111646688bf088a231a53ec2c30cb926be31486f70cc20b0c3d483f90dc61c3432e85f10d8d26b62cb85bb0bf526ae3d486e290b31ad436344e390b226bc4d580c1135905b61b786290dee190426686610cfe17ac0b6881b09c617ec360914889c71784271416d8cc218a40b685eb235a0dbc37b8641099a19fc8f8835314fa1b8c1c98aa9151f15e40b185fb0abe04da53ec6610c520dbc37b8641099a19fc2df81210bf51a5e305907a82db18a437b86610cfe05b437486e30d2e29f20b6c6610dee19fc314864106de13340b6855f24521a5c547881a82db2abc8f886610dee19fc314835302da2a4c40d4aaf86ee2aba558c60b1f492abe1b791f10cc21bdc33f86290c820e4c1a9830f099a495432e4aa98c52198487d860903720c3a549c6970d8e17848a44a8f8b2e15e42fd4a818e1615e440d416d82da058c09b4a7d8c522a6c8dd45ab976e152c09fd21b027d0dce2b985fa849b02241b984850b56093218dc32306360fe2503c2fb05fa) (q (ReplayFast.packedGroup 6 0x3df45f38f6c87a70ed40da81b705350ed606881250782178c15d839d8c0e06d40dc81b70c021c6414c8c150d610aee009801701be13240744193836a06dc14d8133032616a40688605002e049436f8b5d0c0e0f0436c80f90c02004c5b185e3095e0aec1da84c3099613341ce87190b121ac4936834906961a4c1078899176a0fda1dac53d0e4216a44bf88dd124616240d183b505420f4c0608978857704cc29e8721032603443028017024a1b7c5ae8607078203e4300801316c6161c5e186b1054249b41a4834b0d26083c46788fd0f0623c20c9c1250dbe1b6407c80d1095e04cc00c801711ca266c4ce81a30b661c8429e82bb12fa16442ee88110e8e467c426894302e606540c98383076a0ec405c8347215a247215dc133024a1b7c47285b3133603441e084c30996133409088e5130625bc4cc82bb12550e7647589a512ea26244d089310577188425940f9987603e2158c60b1f0d04c630284c3098e18fa07cc689037206d41958601002603445b18133024a005c30281b3036e245409a88d70562146c098839d12a20aec07080e9099e135407c83a2857706d40db8e6f04fa02f448e887d07960aec14b439d837206d41958013002e2a44264891d01be09f473742b1836a24540dc832b0026005c0db8f771f220ac44a6840712a22a44264891d01be0e1e13e8e728563235c00980170fbe134c2628e7310fa02f44a840d181a20e1c51782b0869f1a0c0a3839e8563004c3008387084e006409981250bd6181c0da85fb0e1616fc27889150bd604942fd870b1786006430381250bd617ec2df84f10e8a004c3008387084e0ac409981b9026a254400b85eb024a1d1400985fb0e1e048407486050b7e29fc3008387084e0ac40dc8a9d062e0d3a1c3c0d100260ac409981250bd606d400b86050c02157421f85b50bf61d1438585bf0e1e29fc09080e9070e235c4a8891d01820d3c7484387836a06e448a813517850d3e2f585fb0e8a0d3a1b1cfa9062e3e121a7c95111ae004c00b81b70e1e048448e80e90182226c73b4121802606d400b81b705320a6c15d80e081a30ac409285eb0c0e1804068834f0e1617ec2ba8120869f013493e427b802606d40d991b081a304cc15881b503660d8c068822511ea233c48383b10a7a1a3c19c827b107a1aea13dc5b304f503460da81b30426180430382b10d6203447d783630c160e72068c04306c6180430382b10d6204cc09281b9069e10fc21d80d1062e235c450895b11ea16cc29f83450282017c4d98386887717ac0098601087616d221fc01917222f542b6434f85620d8c1ce81330032004c0928607036a06e40d98601084e01a403282c504460d3c21f8f810a363e1429c8b90887f0c5c450895b129a24d417888390c4249244ac439d8086180430386b1026600640098125036a06e40d98f5b1e9e0c5c46b88a112b623d42d9853f068a05043b284f7070e0b1402f8223084e0d3c56d86811eaa1b5c5c8438791ae004c0da8017036e21f4570891d07962a4415c80e1052d0d8e300860705621ac40998013037206cc101820f00c601a41b183871eb63d3c7ab831712b6188c4ac82c9156d0e1e10780430c02181c35881b90416081c7d78f87062e22844ad853f0282485c42386be86c700640098133024a17ac0da860106c616d42fd89150b7e2e421b1c1b508762f5448a42b1824a17ac0da81b9036e0f1c1b183ed066201341a4834706960cac344870b0bf60a64009865d070e083c21f8068841f06d41ce82b10412083a1cec1b503660ac47a5820d1ead0e1e0da81b3036e23c41c38f4d1eb209fc7a54387913223cc483860703720e1c5da85550d050e1e7c382f10b550d8e09283c724d90c9e8da85fa860306d40d98301041a084473e431384fa0a0c8104301836a06cc74382091d2d069618081b5037206947474301836a06e413e828320210a8e0dc81b70546402215ec013002e0af20c8c1b5036e064414c42bd81fa037a151d2131d39069613f8eb4832303fc00981b5002e06dc14d82b90fbe019a099c1a5024a0644386926d12aa238c1808965075606d40dc81b3036e04cc7b88f4f1ec23e2413f892905322e2415c82bb057a245c48088891322095419a820b0ce904ce300860703220694092870d24da1ac4180896512aa0b3c4a08679132a238c00c8017036e1b24151813320110a8e18089650c02181c0c881a5024a1c3493686b112aa0b3c4a08679132a1814374832705a6238c00c81b5002e1b241b18133862605c40d181b903660e7418783f902660a8c4c6858d0a810d8e2b18f631ed630ec2c08f671eca138403c8489170906460d2830112ca00640da8017037206cc195895503220b3c4a08171073a0c3c099816c83230c041c38993024a2fcc36b8965132a0e1419381b911c63e042b183ab0d920d8c2c087bf1f061e044298190870f1adc0d28301024a006400b8bf30dae0e1c35b9220870f05c41c1c607037206cc1ce920d061d0696471830112ca0eac3038013036606dc30083dd07da0f9402689930c9622b42c28941068e0d3c4aa86b112021a440d283830702232c48b8273014e018c1c34691836a06dc15382991251069639081a517d11616175804d0602049430385848c97013418081250c0e0d442c2cbf30a731b5c34045378f8e13e6097868489b73d34199c60b1ef1) (ReplayFast.packedGroup 6 0x138a2c6c04d06960fb41ee85eb0b1a164e51785fa8b1b180430386b1036a06cc0db85cb0b9a067419782970cba0e6c2ea8ffe82471804303804d02620d2c358835511ea241c0918900891b012c43a848d113104c6023805b0bd604c437b816d0d7215542e685fa8b0b17ec2e684c08ae309f447845438c6e0ffa098c04d07da011c02d85eb0ae217342fd85610cba150c0988a8d105216922a1c3e507da181c30281b70c02190431f847f0a8515c602d856d8dee1ae22a0c6b10e3112e630386050b8217343754127824e12e4455453d8d560caa29cc1b50372250449a84f7826a2452271c6010026109c30386b1065e0e6c15e44c1865e2f0a023c52b008d12ce68385711a0904961068ff8808f016c09286b9096622f402344b380b6049402384cb0d7211e633b84008877181c302863d0d5d064630291d282a3181c302815902ae1baa023c12500b6180430386ab008e0ebc19781b5036e17440c88c1107360f2414c83ed087610f40a8443b80b6049430086070d56011c1d7832f0ba20644608839b01f206dc1e481b505320fb400985f107a7019c8b843b584ae28b20c8c3b5182206421dac1b5204606cc7ff81b707920a6c5c480f90172428c1058875120a2ed447784cb012a23ea0c8c013002e038c0c843af836a06e41e28cd2832318040098b63036a005c30281b71dbe412c842902304fa24a44928407091624840c89094865f0cbc3618992857b06e40d9906f1ffe42147a4813385e224e2023c5d10c02181c09286ab0bc6016c0d98047057a03e409981a107ba0f7c49f432f8dea265c3468954857b0f1460340f9836a06dc1e482bc808f04943648693076a13141d78047121621d4482890111fa16c434586490e0603e44354047824a1a4c1da84c5075e180430386ab036a06cc1e989a313222234458868b008e0cbc6b9820b1b010f4e0928693076a13141d786010856181c355862308f20cbc45b843b07a622a2197c047065d11e6449888907121a2c1e9c64921450ebe4d3899f111e22cc4838987008e19241d743b58d2604941da83d3087f10fc4cf862512e510fe311862712e10f4e0928693076a012c1e9443b915a22dc34588b287a7180430381250d560cbe0da8dbd169e06e4197860100262d8c6d2851b187636d21dac6010c0e1aac485890710ea240444c8bb511f21a2c0248dbc875f06d40d98d71110e35fa099c013036a005c0d980e3098a04ca198cad500b504c600c8017026104962e8812500b60f341d784c306610ebe1e683ff098a0cc6198926c82631b5c36c8178824b006400b81310dae1b64092817886a721f4167887e86730a840dc898512b2259c4a282cf153904963008607024a1ac409883a50bd619dc19c818d08f2100a19cc6010c0e04943588131003219dc33c81390c02181c09286b1009a17c48b8812f087a1002168c6070c0a0b42098c52b00b60f3400980170c0a04c431f8641099e2e241894331879a004c0da8017036e0fb414c831381c62b5204ac09517e1096600981b503660962168c15902ae1ba212cc35502670194112412580b6178c8d941238d1e2f0a07fc20f10e903e641784c081df0c5439640d1903a164c077405b81a217c407c804d0d8e03e40268601002603445b18133024a06d40db870d0d36048c07f805b04b20af615c829884b3130c15d8352834706d40db81a280b706d40db812105760af446f8925130a1c8c155805b110a02ec0d1ce6b1cd209fc73b405b92a224941d781a3036603ac162838904560fe429d804300b60df44548169066e096215ec121057606cc30082bd017a0b1449f40bd817a234c05f8872857b06d400b8605036e39bc7348e77080e122444d8e7112420646265845a81ff0344300801316c603e4092870d0d36048c0da80170c0a06cc1898191057a03fc03384c509960ce422d82d106620ed41e980bd1cce082c73a40bd818202f443c43d39eca122c73443b5836a22144928763017639a207fc0f901a218040098b63024a1a6c38681230626013430284cf01fe0fe437c863e866306d40d98f631ea2082c7c9431382ba174400981b5002e18140db83130fbe1314265829b08b60ce41ce83b50662011c2eb88850c9a2232198c1b51a9e35541988d56876b06d437f84e31cd10e760da81b31ed6221c7ac4339836a06dc14d88cf10ea241447e88f10c9a02f473b431391fe472409e4123836a005c30284c7099a1354268812108b60c4c0ae8123027a012c6a78d551aae3574198c4890ec504f609e8898824701340914313809a06d40d9893b03250b460da80170c0a235c46981d905a2134c26284cb10e6237c22d85d285a3239c0db9009036a236c31283131d2d064e00984d509a2019a091c1b5036624ea07cc0d10bc6049407c82bb07960e7207cc1b5036e0a6c0c980f90c02004c0688b630be204cc00c81b5002e06e40d981b702463df41958f8b1eb63e5c7b68e7907ee01d448e891f11a624bc1d8833905a60b3c2d9853d177a246c0ca81710efa1f1c5e081411139048e0c980d10266049430381b70c021c34358926d06920cc41a3834b0d26083c467889911ee23cc47881232012226c7bd4123836a06cc0d2822f05a2167c17881231e96335c733419381f2034409286070c020f041da819307a624bc1fb86b124da0d241a589070d26083a1fbc1b5036e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x348205dc047151602ea0a0c43f176904de0d282a2826301e40cb4127806a2c3207cc1b910f60e241a98a9c81771bdc091808f009217ac00981b5002e06dc36481310bf6049c2668cab098e134405880e107420a6c0a0814907ba096409b8ab701de26d448488fb120e23e447e80bb0e3e151c1c540ef836a06dc00b801301c20a6c0d9839d01f20c040778d1f0416348205dc8cf10ea23c448488fb11ee0aa405d83850975052609381230bd604c42fd8013098e13443008425008e181c302826b075e0f0438686e90afe280a0a0c04d135d049e09881230c0a120431f40938126004c033801701be03e40a088f1120a193447e4123824618f40988126828310fc07741378c0e181439386e08263011c30386050b76303a093c127024617ac4214127808e15340b64123836e06cc0c882c31756499c0248b60817b02f446f88850176249207cc0bd05922492077c3011a59024e0098067036a06cc049843f0baa3fe2049c013002e037c467887511e22ed445f4049808e01242a785c70be21f02024c049008e171c2f585d10bf5012602385c70bd6004c00b81270092154c2fd809301de472407140ef80260cb407c83ed07a5024e04980470092154c0a485c70c0e18041df8ad50d5a14ba057c3df0445024e0238049024e154c04986b90cf220ac00c81510cee04ea049c5c7079a024c34c85328127171c2f585fb02620682024c6f70091012e44c8093120d012616880470b8e181c00b80490162012c0578685008e17ac07740af802e0124057863d0161012e00b8049015e02c431e80470b8e17ac02581eb01df153423d85fa8127152c0914091808e17ac30286f702da0dbc320854d10890126024856d008e154402689d48097011c02685c7037206cc09b8679061e1ae41ed84a48093004c093806502921b2402581411772004c03284b9120e23d447c889910ea22ec3908345009212fc048809311dd02460da81b9071a0abc04880f51a0e03bc68540938c7218ec48488fb0b220e4440e809303010506009812700ca23fa025c013024e01940a481b5036606dc1ff84fd009610fc5e384b31afa362c6b7820704ae150421d865b028220b445988a1233e0c5c35e443b836a35f40a4894d1226076421d8539124115060da8d7d0292256448c81d9087624b429cc3cd171105062a4865b1066485c0a044fd836a004c03281b3044a23d447c889910ea2ed44828aa71066485c27e44b3836a06cc259433185560ad443c4137803219ec33c82d1026d049e02385c70bd6153c2fd84cb06621dfc1ef81a1058213441d4411f824e047c46044a58d321c621e4c12f02990efe02385c70c0e181456a8a2b18710cc602385c70bd6153c2fd877f0c0e004c00b8605065a038c56a8a2b0dd615fc2198848865b06d40db83c90531052602385c70bd6004c0da8017037206dc51983c5182a05243bf854f0bf6134c14c80e28293011c2e385eb14662b0c2fd81310a5a04fe2808b9e8263004c30084990849048e1a2813f15b1016e4a8891d0c9e257a023c05b008e1bdc16840478292011c2f581310bf6048c3038019037206cc19683310ab6155409b8b5f0d050cc60238131143e0cb402385eb026217ec54c8560865b011c2f581310bf615741df4149808e17ac09885fb0026180456280470bd604c42fd81230c0e06e40d981490aba156c2aa8539065a0c3c37c867e865b181c3414149836a06e4091805b066212940cd8325008e17ac09885fb0c0e18040a4857508010526198814900b6129406980470bd604c42fd8a97065912960a48131008e006400b84a50b02173a196c05b0a821ae40918297065e0efc29c8331002e06e40d980af17be1bec1878e071eb63e2c1968ef68a8304c48d9805a8a730cc402385eb026217ec271c0190a1604da1dfc0470bd604c42c94331808e17ac09885fb236a011c2f581310bf60cc42ad805b02a20f340918607077d12e60d485388663016c0a883cd024612e41688149008e17ac09885fb036a06e419883250a82158433c84e28a830f3430386010aea1c62271c0470bd604c42fd80190ac204e40c6861f118a06d402d83cd02460fe40d9822509c514e60d3887089c7034c06e82ca8293011c2f581310bf62a640a444b9874a0b42160c013002e0b0415b80e28293016c2b681310c0e016c0a4819b02460efe30081b503720c942a043af8c0e181431c82c313550b260db8287050640220a4c33102910af616492488293180402385eb026217ec0a48a99234d047e093811f113d05260a4805b02a2011c2f581310bf6048c3038605052e068451583db07be0f2437191b5057a19f402385eb026217ec2aa855700b605448dc854309c50af62f585fb0c0e00640dc81b3026e0c3c15e855b0d050af600c81370c02004c21482bd06a319741cd4297836a06e4919414980b6054461d80470262048c30381b50c0a06e4344814902d61b8c91985eb0bf60a5c3448601002610a400c832f034219e42ab8af507be0f2429c81270cba0e6c77a42978d12157c1d7832e8293006400b85ce8263048c02d8607036a18140dc86010b82173425c86e1077e0c9435a8bc3124e0cba091c04700b617ac3038601009a04c41a586b1024615742c2412382620d441a5804d07da0f74023805b0bd606d40db81230b1a05240a285fb0b9617340ce82970cba) (ReplayFast.packedGroup 6 0x34c3a58b1702aa03cc02680ff24da0f0c15d40f3962e006430380dd09da034c1eb87470bd603ca0aacb170032181c06e84ed01a60f5c3a381b503721d2c2f5819b064a0134079c4c71121037606983d7036a06e4195874b002601a43008b170c0e0064079815523c203740cd8325009a1aac35d872c82ab011c25283fe81e71d1c30080470bd6181c24684c90bf62a5c86c40d38e9602e400980690c022c5c2f5860701e61324069820f113223d4467853f02d2055435886b50eb20bb43a24155962e240447c86010026109c0da81b902aa1a3c48380ff09ed05567d7842d1f2d03fe2f5860700321c3c38340f3891a1d2c05c801300d22c5c0238607002e180407f862501be066c0798a5f0d6903ce24684b9002601a402381b9036e1c9c5a488f5123a25344af88a1178e0a9c1a084bf0e3a0edc079815507b20df41bd894b129e0d7445a871e8c4b004c0348b17008e181c300911713fa18923a5c1b5036e0a6c3a546258d6a1c9c3128d5a8e97004c034874b0ae11d7654b85fa8ae312340098069036a06dc47f8d511a9e15c468e4759809a181c30085e10b921d1c36383d70d691d2e3008013162e109c02381b9036e132408283df07ce0dec25587478032005c2de85cb02f51cb60a08d5a898f004c03484c7099205042468d5a8c4b253447a862512b11aee02386bb0cba0f7c52f4545836a06e40d9854511ee23d4481871e8e4f06d43ff471f8e3e06dc8048047036a0d847b7471f836a06e47b043d78e420f5a0b4c3b1165605a206ec0dd00321c7c8f04721808e06e40db87208e470ae4111472187ba0f941bd471f808e03745904649920a242c32488fc8247048c4a446bb8026005c26386ba85db17ac30386010aea0bb435842ad87be0f74156471983922a92387c60700322942386cbd912a11c1e93b85fa8d9b258c4c586cd131104d60da81b9122a0cac5e1813512ad054e2f584010806153c0a947038c1640aa37fc60b20d919a633484ef150a29a237cc035085a44c404846f5850606aa1c6c81b0b920e32377c03319711b7e12b8a008dbb35ec6da820b1ad91b661e087168daf12dc28e46c389a2271235fc3ff08060a042aa84408d7b22bc1438c7a8d771354071459781022252275c43507f90dce08c859709960fec21a837309d5165e2cb859b09d516b601f8422854b06e415244e98a02198c27440db81a6036c0324241831e09022d0c3e124dd11ce33191370b422e4a236c433080111ae4b68b93148a2e5a209c46d107d0eae04583ab0c56022c51b845a875718ac239846b135a27b20f4c62b07d211bc3928a7108ae104c4e24161806201dc13e888316b2281441183810f220eac86f873922fe1f5c2d68587032a05843bd810f03d11ae608789c68d6f2b5416846afa26a1cf431b469f886e274a34ec06f1c4d1a6e3c880908d33008c012801d1a6d1a468158d830122400a345c60b213d19c613e80908cb70f0c1dd924a8c9f085c10c83f88c9718b450c463b88de125c201429386062192064c0c914150a2e18b915e80a30a2c1498051114e47fa2a5c07509210d9e020854a84bf0d9c042825f07f118e603b873882b70c0c0ad4637a2822d2c5ac4627891612b2311c58702c1188628d876c8bdf48fc2fc85130f6d17a62bf8bd28abb157417243c98ab20f2219ec3bd06791526478801a833316dc0cc40ab81562f1229fc5490a7e29822eec08301d1175e26781008a5b153c29645d580fa481a2e9c07504fa43b43974455891e0a0c30a43e180220054238912315961154400851907c22b24219849d0936205c2fd4455802228742fe84550eb9173e01780351ac5127e63c8555093e17ea22cc0110a42005421286c5101e11642fd45c58c5e470a2e1c4350a3e109a2dac20d16a916ce00f8d628b631d641f1459f8b3e39a40168d1c8b3f00c42cf45ab806239c2290c4350a4116961aa8aea8b3f00ac6a7459987ba08aa2cac06f00461cd22c8d1112349163603c90ae8b0b08343cf456d80ee0a1c877455d90260ba22a8c55514f5152e2ca8ac90975151e02086110a871d8421b85410b8610922a0cc110dcd14e603c8860870b01c45dd4143870a050a0d4c1a910110546150815081b315fc06c445d81021172061c01d018514ce03b8a288a5f127434e44fd8bc617ba1c8c08516050e36314838c868b0d140ea40d18722034220ec0750839139e03984e682b714440ad44bb80822d1a259c10f05a912962f483d2890301d45ba42f982260be21d9c117163d052e1d9814a830727440c1447b810e19c221fc303181510ee3358c8087a7165c34f43bf8b9a46ca1d7c60d197d0e36330914887171ac42e286ac871301e457c40e788fe09bc1a280e680bf134c02f91ce86a72aec4f7434583a2100c1ff867d05e6191a180c02f0e9631aa151c011002a03a407082a3100a3242168c6b50d5a32d442485c7058715442fd42af8c661dca154c4d302010a8e00880150fbe328a0d2c2f11d11024601690ba809306d40db83bd18dd011e02380490b76171440d4049809202420c8c01300ca2ee20c0c4ef2499048e49e864f123502ee26a87668093012402385eb0032005c09180bb014e06442a784d30301065e18b8f6a8183235c4a880c11239064609180bb01560ffa0a8c1b902a106062cc85fa82a32a7409b8924829306d40db8d2304fe)) (q (ReplayFast.packedGroup 6 0x5c435580dd14e9036e02586010c0e00640da8017037206cc06d83d7065648b40b840db809601740f58013013a180421485eb0c0e006400b81b903661ac408f81710e422a6c06d832f0bf63e5c77b8f8b1eb61554178815f1271047e303804b00ba07ac02381b90366058c0c481010b7e1c5c1ee830f0d01040630086070d62004c04e84290096011c2f581b9036e036c19785fb1f2e3df47db8f8b0aaa0d843668961080e259206ec3c707ca0c9202ec04b0c0e19fc02e811f0bd61554538855101b617ea02ec05d023e05640c2804b013a181c009801701ba01a408080e1091a04dc05e90ad02730e0c34041378366347c099c60b1a59040604e8013020232442ee40dd80ba047c0ac80dd030a061c025809d0c0e004c0d981b703220b1493281030bba04cc538867e8267011c30381b90c021f843588133065e16fc228411f808e047c00c80dd002e05ec2e683cd0e2d047e00c80dd002e05ec2f586070c02047c35585c7151617ea08fc01901ba005c0bd811f00ba06140c3809d0bd606d40dc832b025e17ec0d08137065e04e41608132827306cc0db8273026504de04e86070032004c300854d030104ce02381b9036606dc7db8f7d1f163d6c703836104ae2442097c1b503720cac00c801702f6171c260411f80ba012c2f5801907ba067c1c185fb0a1204e206ec05d030a061c04e80470c0e004c00b81b9036e18040ab816306f62c841ef83c1077603a435680dc80bb011c2f591b909c617ec02d80af16ce0f04099405b8032005c90c404b808e0174025805b0e2d03ce2f58a6f0bf5016e2e685bf00b5017608f813700ba171c0a9405d81e60174097413781e6017408f8137025d03ce08f804b00ba181c0da81b90c0249b4079853d026f171c54340f38c0e03ca08fc04b023e01742f581370bf604ec543811f02a604ee04e80470c0e006400981b5002e06e40db86010d56094c19791b51f6e3df47c58f6d06c225a44518965129623644b18ad90b5e0c541388194826f012c02d805d026716ec06d412384a6130208fc047037206dc4ed405b808e006400b81b9036e05cc0bd83a506f5012e02e809d0bd6181c00c8013002e18041ee83df0276012c2fd80c100b6036c2dd817b067a0eec074838b01bb040c05e8bc30346037206dc607036a06e430086ab0656036a060c019002e16fc1e0817a80b70f7c1ee83db0c0e00640da80170372180402d83bb02f616ec29e405b813a181c00c8013036a005c0dc81b30c020e2c06d85bb02f6488c19e830f01d22f0c06e813700b613d418b8f4b1ed60bc4091405b8026027400b80e9036624d402d80c102f10376499892f0d1a247206dc6010c0e0e2c260404b827617ac02383df07ba017404e86070032004c00b81b30c0217840258ac90aaa1534285867d09fe036c87b858302f60cf41dd83c101d205442ba832f1eb63e5c0998ef681b704ec009804b0a9a17ac1ed850b07be0f7402e809d0c0e006400b8601031a05c419e83bb078203a42ba832f020602f473c404b8bc204ec08f83db07ba01743038019037206cc341830f023a48d402587c10ac1012e04e8607002618045ea854f055a036c2ee83c307961ad419780dd0095036e009809d0c0210a41ef80470c0e00640da8017037206dc0818ceb01b60f2c1e383c1017a1ac40bd8e7b1cde39a473c8e6b1ce639b42b18361094d036e30381b503721804355832b065e036c025413b879a067c1e2805d025e2a1c0a9412f8c0e18040d2411f8bd6047c0cf8326823f17ac1ee805d023e04ec2fd8259182e09643038019002e1804097817102e60eec107425987be181c00c80170c021a0c1cf812d02e205cc350820f878216ec0d2c6b1098104ee3038559069d047e2f5832707ba17848b8405d809a11e455a81b30cf219dc08f85eb08f206942ad85fb118a013404e8013036a06dc3628441080618f423f820f00ba04ec14d82cb07f2067c38880bd07363b643058e88841f027402380190026005c0dc81b70272018c53b8baf13c20f7c1bd9218834b17ac2ad85fb009a011c00c81b5002e06e40d981b71772088c03083df080604e423f837b14ee48620bcc1a51cc105a604e80170c0a44fa09dc09d0026005c0ce80e0814f181405480a70c85047e33b8679009a17ac00c8017074a0e6409d817102f217042fd855b0abe1b0408f829704f62ee42a241558b82053654c85fa81eb0d0c07a40ff87be0f9c1bd40af808e06e40db839306f502762f580af0c0206d40dc832b0c0e02743bf83d70e8e217435583c724da13142fd855501e70d1c34140af8bd602743bf86070c0202bc35a86b10b922172057c09d0bd61dfc0238bc3015e17842ad8713065d02be2f5809d098a1d143bf80ae81bb06d40d98f6d1eb6082c7d740db836a06cc7b68f5b0412357a057cbc30b1e0cba04ec3ff01b6037404e8355008e17ac00c81b5002e06e40d981b7098603cc2fd83d30b9605cc1cb80af06f503ce517809c81bb0ffc3a3809d0bd6130c2c940db813a28bc06d9171029a1c843a385da81b7027451785eb0032004c00b8067099217ec2de85cb0e8e05cc39091c5029d034e1a5926c813b06d40d980d3013a46bc0c880d2813b2c5c390874701a6036c3008013084e06d40d982250956176c04e40db8992096204ec72107ca17ac00c80170c3e036c04e40d381ba) (q (ReplayFast.packedGroup 6 0x4c00b8313073502be2e8804880b7012404e8013002e09d402d85d101c5024e1b090fc80b7016c04980a98092004c0da81b309a213540c9806506aa24ea049c05b04ea01242f1809d002606d40d980a90996133c032806706aa088c1ef81a1012502a604e805b009201a4053c43d09ad01a62c5804880b709d4024809d00d2134c02d8093817a068a02dc04900d2132c2698275009617c42f1809d0c0a068456a83dd073645c402d864280d309d4034804b036606d411280490be2178c04e83ff099e12348b8815d07ba068404940699aba0b240a4405b836e06d414d809d0032004c00b81b300b60194112839d091a21d447e8549017e34ba02dc1b7036a0a6c04e80190026005c0d9805b044a0e7443a88fd0a9202fc0d1405b802e027430280490996116c21584af036a06cc0db80430d2610e41568729057e088c1f28721069209cc19c80f9011e0ad407a8656809b2fe4026908f09164202026c493091e41ca025c52b0093013402485eb009601a456a80a700b617ea053c5e1221202d2034c0690c02181c0548049009620ac0d2405ba36a0122025c04d036a06dc14d85eb014e01240a385fb02d202a404e80130c0201a4214804d0c0e00640da8017015e016c0b985bf0ae61ad40258915130224a43b588e2809702a430380690c0217ac0538049028e17ec00b80af0032016c0b985bf0d6a02740b48013085201340a8811d0096035404e88c311720c5c222405b8bd6029c02481470bf602bc02d8169028a0474054809d002618040348429009a011c3038019036a05ac2e6810109e22e2c0a8837d0182245406e804b01fe1b2c2c480d10de6230c42a8863029503fe04e80130c0201a421480190c0e13c409a40d3862e3e82025c0a9009a012c4ae80d312610376054804d12be24cc069c31707ed0306034804b132a232c4cb898f0d960342057c0490096181c05740b5808e006400b81b9036e03042df91de815301a4024804b0c0e00640da8017037218041a580a906560f5c93686ab078a20ac0b880af825a13e2054c049078e034a053c0490bd6029c2ac85fb0ab20f248b8872100b5029e303804b0092057433f4069803217ac02485530bf6171c00b85bb02f61c840b9839717fe012c303856b0d090136024809d008e17ac00c8013002e01342a985fb0b8e16ec5f685dc809b012402585eb0c0e0134034855f0bf6016c29b882a80d3012430381b50372180403486b10d560d2c8a54069813a004c00b8069014e066c07440a780d20f0c1e584c080d3013409180470032005c5a48bf70e290176031809d077a0cb4090404d8c02181c02683d70d62130404e804700262d2454d8b210bb9013602485eb0abe02bc2fd4049836a06cc02e804d015201241118063808e06e40db80fe809301742f580630eba017402685e10d8e02a4057805d009a0404009806300d202a404e80a7009227e424680bd026d029e02e804d020202a402580470c0a06e40db80a706f60e5432040a78026018c034809d07be0414077813c80c7017403180a6815f0274009819d0bba0ef409040a78bd6156c2fd804d013a004c36386c50881018e2f5805d0ab617ec054804d0096181c00c8013002e180403186c70202037405783df07820eec4f086b50cba16ec0538172815f011c3038017037206dc1bd80af07ce0e5c1ca868513c20fec05a40dd80ba01342f5855b0bf61b1c08080a90096027430380130c0a177407b80fb114e2eac34283fb0c8902a602e804d0bd6006400b80a902f6037408f85fb02021b1a08fc04d0ab609ea06ec1b50366089400c8017015205ec302809d08be0174026804b008e17ac009860101ba17ec0cf819d0b9a171c080926d0852047c55a89f9091a1c9c4af895712961c343688da8823f02740da81b7053605441cd8bc3032e2544450895d12be252c47a8959123a069c1a082ab0285037654c805c815301742f581550bd60174009804d023e005c00c8171013a011c302812101d204bc2fd855b0aae03742c1845b04f62ee42b880a90bad04be08f85eb00ba04bc026926d0c02181c2f085bf10b1047e00985eb00ba04bc04e8601009a181c08f85dd07860f2c35a81390bc21b1a09cc5eb029a017208fc5eb00ba047c2df814c823f004c2f5805d025e02743008429036a06dc14d811e825f16ec161411f87be005c00c817100960274302811f017a498c08180a90c89047e04e83df0372047c1a88eb4823f027430283df002e047c22d8e7713e20e6a08fc3cf013a0f7c1d3804b008e006400981b5002e06e40db811f1d4e3b847608ecb06c21b3424388d912d606643c0886d22c21a24195411f813a0d42080c11f013a004c36286070c02040208fc0190a4904060cf819d24da1ada06ec5eb0c0e00642778573058613b202ec04b0c0e06d40dc805d01ba0f1419283470d01037602e80dd0b82012c50f81ea81bb0174025860701ba19fc50f86070c02067c2e6838b015e04ba06ec04b2441017602586070032005c02e817302f61c8409c405d80ba036e53889c280bb0174025809d0c0e004c0da81b9036606dc300842903d6036c06e86b1023e0cbc0808f971dee381c7be8f6d1f163d6c1ad802500e200d40a9c10b02770bc43a6411f8c02181c35880470032005c54d85bf02e21c5c1ed8a7481bb181c00c81b5002e06e430083d70656) (ReplayFast.packedGroup 6 0xd40728c30882f123c8f344158c1639d2208c60b1f59103e12391071b5910262b1875a820b1cbc85f8317020a26c2203d1a11ef90c963058f37064a42421fbd075220e41ca1ced077073a41ca1d4c3a920660a9c71b43e780623c6c87f8f2686b3182c79741138cde10fc08987b913a60d640a043d98ebe1e421ebc75f065d06fe245827d037d0f4e3058f9c879f182c81d43cd8392071450043c98c163cda1e3c7d3218e12020dfc13122fe06fc3f290bf14210f06111832e8777182c6d643b98c1639021dbc60b21210ec6305905c875b0c5c63b912481f319bc07c43a9806241cc10581e70ba609d43599032874f075c10486dc874b182c72f43a38c163b221cfc6670c1a047a1cec20b13610e6e30590728733182c8444397803a439a1cac031003a03b4216820d009d095628d840e840f09fc018807519ae0d248ce85d30e5e441c03182550762209c103875516e219d41f1438b88621f743be4383821e3d3a1bec11706f90e06087810d1dd50df62c08cdf010e0ddc8f1826086f7182c7c943758c163aca1b6c46f05110d2e045858119be18bc1a5435d8b020a241bc84e50bee18f444583cb0dc90d56305903486a30a2466f849b101e130c50f8400869f04440a6434b822e19bc1bb834b0b921baa1a5d1eb06ee2bcc0bd434980ea00c413e8756868701d437a43418856176219ece1300463c2219cc6991a0a007c6ef43379c1600746b2416b84fe05ac0d540af880610ac05743319c1e008c780432f8f221e8c31b426b8906158c4bb40b384d602ca196c035225e33e2195c0271be10ca62378b691076158c24185f4864f182c6f6432585e20cfa189c60b1e790bb63058f2085a3182c72242598af60962165c60b1d490b2610486de8587285c0e08cd68583182c82042bb84ae443215cc60b1b150ad601282a6855b00b469342ab806e3692153c25719ad0a963058e3a852f1e8c5aa81c1221909ee0188cd70382174a139c27304f50a4e3059052851700c42e9427b959611c43b9876917c109ce0408acb22461dcc5fa849e812309d404842718c16426a12fc60b20c900de01b801a84bb1ce4145425988d613a2129c60b1d7d091e104894723b109163058ed084570a1c2994223a1be45fa10ec073004a058a107c51102d907ae30c8650837311fc34a41a5a47e06942fc41b7a17e2d5205bc10d016d06d612b841e83670c840d980390402105410e8247106906ce190866b0366004493c81ff01ba0d5c11541b386424a040bcc1790cf6100420184cb0ab611020d8cb79148602141a4865b065106b613a85328353146c29a41a78a22274c201842b08c2112a0d2c5130771068e2448ccb09e61cc20d0c03d026906662b38af8832f10245314193817e298a0c8c36100f22bf456981aa83131fac8bf40f981f2288a089c1130a220c0c36d8292830f2a0c22784f30fca272c200418184fe01e412e41798cd62064174417180f21fdc8e8416b86b606b20b4c2f105a9058e5b28cf68027004c2d0415f802617120aec0130489056600981b082af004c8614155802627320a8c01321b9053600987928297004c6264149802643420a3c0131375051600991d68287004c5b541418026470a09ec0130ce504e60098814826f004c20b41358026433a00dc013003504be0098608825b095c4de4123891212b2090c03b0a85019e39b89b080cb0194033411f802645e2082c1c3160d04061ad912a81ff19943a440f986ea196417340f5888e1042078c0310c7103be50987d881c70c3463085111351037630786b10716212429687c081a3004c88540c18cd60c842ae40bf890632c2030c30d13a601848e340b58c1a10dc01d80b4817b183400880b5884e150429487c0815f13cc20740a9942a0db412f40a796fe2d344f1409d862e2c1c39c82eb0f22074c10189b0812b086c01c86a3152607e2034c88112da0a92033c88109d22e4c2e183d30851019629385230a3e1404239846d0bf5018e01891a880bb004c937405b8802118421589b68097122413f86f8809300b42da404795a2212a00ccc4300c9005e2ac855500c9004e00b80130032012402584cb099e019c266805d00b6178c04e806307be0ae40d0892d10f2011c05e8bf080c7012402580130032132c2678065171a019a00bc0130032012402584cb099e01940338355013a06d400b81b30e46038a025c0690095011e02d892d066221e404e892500ba01242f184af008e0e6c05a86d911a602f448f85b701e1012e024801900960274053405d8032016c02485e3013a011c00981b5002e06e40d981b70152017426584cf00ca019c1aa822307be018c15c891f01c6068438b80bd07363ad477083611d4d017602e808f00b618140d981b70746248a02ec461013a006402480a708c201a200cc0490a5606cc0da822500b601242f885e3013a011c00c8013002e06e40db80af017e0e742a4887511fa241414d805d191a02e4070819b11ee242c1968b89075a0fb460a88ef22e223d404a8381113223ec19b84cb035212340cb8d9a817f06cc0da822500b601242f1809d008e00640098017017e15246468648817f02bc0d981b5044a01242f885e3013a011c30380130372180407780b5065a32341f68c1522e202fc2658425091a356c0a086c7172e0b4205fc09d036e06d405a829b065a0b041d440b5813a)))) (q (q (ReplayFast.packedGroup 6 0x9d412882d283eb014c0f3808503e90816305805303ce021401b820f05b6081401380211a890b6e02981e7010a00dc01682da840b014c0f38085006e044c16d8209040a0bc427285f704ea094415cc2b903c108161028f2e85b73694102c39f088d079e30581e70042014c04181f5806e356a0f3c60b08a2079c01a8113021e014c7bc8079052e08bc04180371b75079e305805303ea014c0f381511f25079e029811306da0c941ce810f040a00b46c58d1304ae05b46dd851105b6079c1d4420580a6044c1b68325073a043c10783a905e20edc03c8297040a392a1dbce27206a01cc1cf810517b90ea66f68f2103c635121cec36500a50c96087903b20e600fc09a8e4100e2095c0b6839f0a22423c79b832505b6079e17881e6855700fc51041f5804207d403d8151055507d60108027004a38ec689869f1bd9044e3058053022605847c341138c1607d42288f870c1600d420280531ef201e404191eb006e0c446ad820900422e1c3c8873902260434779438b9bfa05246aa41f583ea0e7c1bd41f583ea0ac21b2c083006d07d6337862902da1bdc418868103ea47aa1a4d14721be0bba19fcce119790a5e3978739217e0a5a193c25106b610e2177c48907d631fa176c02700423502065c48901950b4e63582b9a27a073215bc10b1dd108be0108209021e08ba153c10f014d08be5de87390f0e1e443d187b3221e08bc0e382cf04750a7e0398df8850b043477a41e3805a01e439c87a30f22082412b820503c608ea117c1cd045e2dba103c03f0035078e16781e283cf1e6c3d0878521ea079c0e6420584ae07620f3c1dd0965076639c8b070f0e0e140ec81cc83cb043479241bf821a3ba20b5c73702d506163708adf0dd105ee0168d5682c3021407c4053882a014c0c28161079a009c088838f05d9058602981e500620db4029810902f601d413e873902c21e4410381e71f5905ee1b6818502f601dc1c783ce830b014c0888185004a009c193418586da014c0df818503cb046455841bf80ee065603783b8830b014c01881090e721e440bd827d054e079c701417b83ae05ec27285f7056e10f414f417b86da014c0a681090062058439d87ed0fb2293c177416182123e7c8838f9c829b045c15840d9804a009c6f540b1804a009c6f2405381b20084029813301b2014c0a68027016239520a6c05301b201f6012875080a7014c1e680d880a703640a6838f01b205340a18021004e0ae403e80531dd10536012860b1c05036620a814d06da1b240c280d902c205ec0ca810b067d065603a827d037d03660c2814d06da06540f280d906c907961a4807703ae14d45b285130fda30ec0f2860b0896102484d41e5a082441c8214195830a00c40a6810f08a201dc24585e70c7214d4397853b0f22145c3aa81e5032a0a1c3059044832b00c40f3819483cb00c4397875509ca182c13a819580622ef40f280c7018a0c540ca84bf071506160a6836d040a0614169839d050a042c1d4866d0bd2045477b43a985a62ac2142c2d3073a09f403a80310e721e44142439d80ea00c48fb87910e72042c3058fa50cda0454779433f873219b408a8eee85a709f403a8031021e1ce43c891f7050b079c1cf8fae830b0614169810f02160a14333833f022a3bb219fc10f0d2d0b4e13e8075045a00c439c879103ce0ea41039080830b09f403a803123ee1e443c68739218e043c08582d309ce182c71d907b030a3cba169d0710a0a3caa142d07d0a0a3cca103c48f040d08160a682d3067e081406cc0d915610816142820506cb042c77485050581081603b80f10f221ecc102433f85a60534177833b8c620de4272860b1f262c2c333845a85df01dc08780f10f221ecc102828586aa0e7c5ee420580621b2418b833f136244940f282ef040a082c13a828509ca0d946228caf0f760cea169c14d06da0b4c03783cf0c160e3c72042d385a60d261cc80d91ee90b4e018839b021e0b4c1db8667069240f422d4349881e02d41fb42d38e721e4434489b1073a0c9410582090d3e36b2161c02d1a55058613e848b02f6058418a82c305a60bfc30a862316210b0e01883890692188c17a41bf942e082c7ce4185830a01f42bf8c3b0e561f144ee417b84fa01d408782c281b3036461d417395ce05ea0a6c45f06ea0db4213845f0042009c012846d029a0f64235814302e60f9c01d8afe82e7061403e827d0002122c0df856302e627721f3d05304162804128847f07e10f667178d95016301f40a18053830a20a423f8053016105361168f251bca34f403e814d1e460f641f3446d804e3bac23582411ee111ae0128dfa84830de427289dd08d617520b9c17306b6090222fc42708da182c1bb91eb004e00946ea845f1cbd11b630591eb0622109c01380250e320ddc8f585a71e42117c713446b8af2325a22fcb8f0baa15e45794453821a3c9a1b7c62906de44a42308655141110e65ad8b9b06dd109e1588451084e1052098c2570261109e8f583110c16169c364842708723de2213d1eb0622182c2d3866f0c521b242298f79084e420422dc60d025d114e8f58abd0c521bdc0fa445186da0f4a225c08906f2139490485f6888f1bdc330862906f2114c272444596b62b7c40d443f8caa2dc221ec6290cc21bdc571443989160582218c03b0285109e2478160883f118459c8b9c81cb) (ReplayFast.packedGroup 6 0xe8606980a123f20284069860b2235079e050843701ae47ec069c1210076050c3a184ce814300ec05e82d9086e035c20083ff016a166c13183a1081e043c05080150222005c27880d308421de40f344218b56116a050c0bd05b20e84207810f007610dc1ff84010b3604842fe82630bfe13cc05a801b0e8601b405085591eea108476690950062123420c835b06c21fe484c84dd09be1f0c289856308461d143754421817a0b6401d812104c60e8420787431eea006c036810f01f6121c765440f80ca3e6a1d0c437017a035c7b2436380621cdc8fb42ff874205d216cc0bd1ea602f41e94265821e0ee415a83a281f709fc0878362817b02f4090843708020ffc2cd8461016a0bfc0eb803b01f6099411682d900f2043c2078e77090e3eca207c079021e09fc2738e7906c70c5c611878e84cb048421b840107fe166c05a81d70076098c7bd82d9086e0ffc23080b51cd63df4207916d082d03ee05e8065016a0bfc0eb8363025603ec132822d024210dc20083ff0b3602d40eb803b05b31de404181590e8613c40f3c1e701d10996132925904a2220c552827f1da509960188e7281f7098c0328f76817b108417f84d7007610dc041801b0802005c07d83ff09e2166c0ac81e7017a075c074826514ea00ec041801b086e100427983ff09e2166c0ac80bd021e141c50f8a25033a108c28988570f1605d43fd835b0f6a0b648928b6f11920bc47ad44f581223d5a210c12109ae1d0c14cd0ab0c1642ca0a5c0890842005e00b814a81d3020c2838a1f144a067421180e910ae0a641ed83bd14ea05d226bc4a1099d0bfe05a82ff09ae151c039808f086e00ec267840107fe166c230810f0a0e28942118513088a18d47b744cf886e0b162008519003310dc01d869f0a0e0064267810307da0b1460b87da89af151c6fb84a1886e20a217fc4370076019426b807901ae10041ff80b5024217f42ff87c305fe020c0958363143e0614250819d203e03a41b085f285ff019480d8461045a3a54457848f05fe0d840c2901e89af10dc03284d701ae098c80344f18be2133c0a544d780ca151c26b44ef8c1a27aa1d6c7390f221ecc1d644ed95a2298a243c03123ee121c39b44bf8f461ecc25f858c89d3159c299412b82563e92214c08300ca10a4070819d249906162cd8507155e1bdc50f84230b760612273c4170062437c20c44e3a0ca182c7ee44d79f82182c80c436386c63d9a222c44502d913565af864685cb0bec17244d184ea44820d8c6110361133603c83610b1a31c452c4181805a0602222c857088913260388dfe898f18ac5604205807e0812246c0310919130e2d29170898306ac3d984bf84ea164225cc60b212512d60208154895f0d841a1449f9ea6014c7b243f5a4e60fd42cc90b488db127c00f80231a2911a62368468895b007c77244a7894e007c0118d0a894f34f400e8de48227044c69e80211dfd044e0138112894b007c6a6449f9bde00746a344999bc2007469c433986721a6401080271a01123613e8236890f0c5c0028001154a094492c44859b9e008c72c447988f2347c0138d1a88f3008400f8e5688e711cc010802519fd11ce68f801d1b9511b600f80231a0511a669a801d1bb9117e6a7801d1bed116e055925888b3198c2808119158d114621c8d170046352221cc01d003e37c20e2c00500020c5c0e281cb244e26c2213ce15003a35d220cc7910f46455a050c03b086e14643ba801b099e0284862440fa34247dc7bd4407880e3dea204ccd7166a0a2a1fbc62d04990fc61ba8e8087d701cc6e5437380e601dc03c8dcc80cb01942808b93080210641b943b78f661e8c1db43e78c16403a1ecc60b1e950f0e1b08454876f0d845514241822209021cac06f07290ece3068458872318b41c843a9822248d21cec4690805030630780c080c30184907409b88de026a1b3c61106cd0e3e306852086fb18a4894434b86fa0d2a1abc4c50b390cfe1ab84b486770d1c55443258c521a52184c3091ec109361d9824d07861212179c2f306a50c260858ee685df2b345d88480840f020c10342db8912334437c42d384fe122401a8791104a07ac5aa425588fe20a4201842b09e60952048c0532232014c0488023037237d2102c4990dcd044e00f8d66812302441b680fd80a63d4a048c0910226081407e805305a6042405a8f5b1eb20c5c0318e6681fb004400a80b516ee146421b859b0a0e052c51280fd0846287c2dd844485a701dc733420580a60814169807900e63d341c78df485a7042401a8b650fda1f6402982ef1eb108160298f5083cf004419f409183ce014c6a6820d005a04240298e670ba618e47a68791012213920f3c0531a9a014c0f38f511eb2122402586f919a23d320f3c0110c5205b40dc869508fa141c23b8a2509fa17ea089c0532235015e1848056816711fc05940e5807e0982029c13f1562044c02981e7040a0de4305863119fa0bc40728faf0cce05b437b86950a0e14346098842840b0cec029c60b08a2044c02980351ef201e4102405388a2044c00880531f263de403c8205005a356c5bb84370a3202d42cd85070f8617ec5128579088a108a102ccfd004e04240fac2971f59079e0a68112837318a40dc41138c16014c0f38085006e044c0108d5a8227044c0fa8209040a0bc41078ef2840b08140f384e50bee)) (q (ReplayFast.packedGroup 6 0x16c2d380cb1e9d05be02d816f1e9e19ac1fb42db88060ffc0c3c4f3085631d48e8416f8a5a016c31984c31e9d032e065816f00b6061c31882db15660c5627a8f4a85b7111c02d4187a166016c316852d030e00d47a58a350815061e02d81091eba3d4c2448567030e01cc03b8df5019a399a0b7c4f10195040600e8e1081970404065831505b605bc02d8e671ea63d5c3a08f4b050e1d7c3c8882503d61e7a16dc05b062a18c451a805b010a00dc24f8f571a9a0b6c7a54315859a0c540b78f5505c23d7473383d51ea5125e23f882904ce1acc2d184bc87ab01dc2a94315859a3d541708f5300b6021401b85051a9a12247ae8567035203346fa41a980e6007457c410182020d7402d41019eaa032c02d808d020222520bfc06f023504067ae81a91e96055c6a685cf021e016c18a83d50ac6197c7ab86f9085a103413a87d502fe125c08043d5811a2da218ac08d249d06a602d863314b905be24484931d09032e0b781a900b60d747aa8f5b00b6139413a8f4b01963d4a0d4c05b02de0d74318808906f20f547aa86f1062a043c0d480031eb612947a941a99eb63d4c0d48e668aa72a0c2a8c4f302cd05be0b7852d8a5a3d52153c51b054d14b67ad852d1eb91536244819882df016c0b78f550a523d6a209ca65151215dc2094549a40a031a2a3c4930c35151601c80c08a87281c584453d8066124c53941478c56051a27fc08b0512160423a42e187063d52169c50b1fba043477f41a5891614fa048c0911ff1016e7ac8f4d05a60464169806900b613f47ed82d3034a05742f78e80834b0b4c26e80790a0a0692169c05b2236137402d82d305c23d5219ac7d90fda293a170c3351e9e13fc1b282e11eb619ac7a583d71ccd0cd637880390286020c205833505c203047ad433580f212247068e8100660cd40d38efe866b1224086833485a73d5426e82d30a8514ce0868ee485a7137402d8f4f05a63b94282850305c23d6c3358ba50642217c1ad8e671eba159c22a42e180f2146c09190bd21b61f542b182e11eba18a430e4503807a0562169c10d0a0a0b4a252c51b03450856249828315ad016e7a684dd00f2085408c805b02ba0694205c0331ccd016e03c850500b63b94282810b05a712941694335804614fa18ac033005e347a169c4890a7d016e281805b08050ace01e81448237007408d42159eaa3d34087853d0a8a010c26e848900f213fc7a5840b04fe068c7ad91810a2e3d7410a86290cce399c0978f5701221d0a10ac27f091214cc3af8791104a0b4c5088b590ca60cd415983150e0a1e6410a45458a7a13742a1cf4b1a9a012c7ab453d8a7a3d3229fc07905ea279467c453d9eaa043c26e853d07e63d6c205c0790912146c39884f30f7a1fcc3fa90c9224e1794205453d89ba122403c810f0a7a3d6c32f8f5d06c2159c29c844f09e644ac3f4453d82463d7229bc0711c2114ce244875f104a2dc2296c1231ea514ae00f8f0c8a53146c2378b148a4f022c1944525803a02f2291c10f1ea91486087802f003a147e28d80a68a17042c0878f048a1342fc02441158cc60452282c02f1a9913fe01a8f4a89fb110c26e44f989261bba27bc49316e113c600a818889db0434135cb6904d620ea273c10d0046029a18cc02319d10b9618c82e489bb0e847a944d581162252261c6650499108e2378b92881f003c41d8a6f232627121d0c08b031318ec44a40bd805e10b44f14047808e01e403b860b1cea192c7bc4047817a108c0c882cd0c1a01041c780d3008e0ebc10284d50bf5011e26e80210082183408780470e721cec39985670f461fb48b3860b23320e842078189073e4292207c39f1db906262478417031212041418461081e09441f1845b81d6472a05ec04102b2108c0c882cd017a1834020838f0986034c08181390222116c26ec02b0829116e01080410c1a043c02385670c16103c1d0845b05d6497226ac65f14ba287c37e847d07fa180c34282f309a9135e8e884cf8ace0e4627981ae83232efc0c880d30722133c01f8414899f034c0c88391062e043c2118209005a2f8c082860b00da01cc03c84cf01ee3c840668dec899f375409c8e5e890f182c6ad4391821e01dc018810483232efc0c88041037906460c881bc8363095c5d441afa2ea100a0c8c611090e108c069810f03220bc430581af036201e47d8856706c22dbc3d990df0ff213b422741b1859a39d40d88f78835f184401080d3021e096c2b38fb08323064424380d30c1606bc1c88f47017e3d0a1c8c4cf02b2095c76e856706c214445d08a78835f184416681af1cbe0e4479041af8206056475241918c22121c211802101a6043c01584d70322182c7a385110272100c7278461035d135e069810f0846121c010861104b6182c2b383a102063d1a267c13902b23752243cc250379116e087838522262c1a211c60b059a02f46ad44218a222f4212dc0770056011e0238af8817f043c1b080be83130a0c0158384817f159c380825b017e0622207c0d11c9d0e86612904883cf01cc03c8d08838b00ac31c4105838a0412081c08901ef044400d40e9959e1c6a069c0651eaa02ae30580651f4902860188594802f079c1d080d3014200ec21b83ff002a13c42008017022208b42cd80b503ae02ac07b877901d102ae05581d1043e039c08140a181a60e84050826322b1) (q (ReplayFast.packedGroup 6 0x88e28281b10c760e6a0d8c505032e18ec05181b104460ec48b7812322e6092630791988447456c05141b187a608ac2b3816522ba048c8b5862d1469059600a82f103620d6c0b28b6f0d9e106c3d984f30906437c1f7840283630bc40138291049e09242fe825114862de4188820300c643e40e641978a0a065c1aa8197093e18ec28280a3052606c47c741af96de1b3c3d984f321be06ba0d8c36102123e548ee853905e213cc0d8840308fe37f20cbc197066614120cbc49f0a0a0ac405181110c76028c1b0810907a601e42b38223032e3bd429c84f317a1065e2b3802705e22dbc3d990df0ff21ce40cb844e8447042425682f123e63bd4130848904461e8a256c1b116de38143d984890445127e1158504893700940138de688b700940138df28897146c70343fd86c20ff221bc36104c11096038913904c10bce65d82f287fb0bc40d8c07103610f3e02383ce87ef182c79343e385e20d845d1858c87ab0d547e643938c16420a1b1c60b214d0d2e0868ef8861f01c41dc426180e22a52115c60b1f6106b60868f22817f00f4628406385e212ca024c05b036e018c02485a70359012628280bf00c619bc115804904c20c3c21b803b0c1a1d842a08c9f08490c3e21b803b0c521f0c200818507fd01267a68f550a660c3c130859f0456018c05f8f530092102c03c866f022e05aa024cf531df6358c0868048861f0c3c05f43158c2219bc08f42a380f214da115c063069602fa0d6c0bf02aa018a05fc0bf1ea9060601d8012817f09840d6850509ba02fc77e8fd71cfe3ee4086856700ee123c018822b15f23f5405a8180817f018c08b8505017e159c7a582a31cae123c11583c10cd63c2a151c0630a0a02fc7a58567022e0a8c0118315091e19941e0431588f210c46e542a3821a018c28280bf1e96159c733848f00620e2205fc1171e1a3f2408680bf004612b42188e14817f3a34018848f017e30bc17a42618a0a00fc1308062835b141415181ad1e9a018c08b804101823d6c7338f5d060b0a0c27442a39ea6018c08b84b50a0906b628281ad00c5071624e850100260a8a0d6c04104c1055633283f6812f00e408b815480c7018c09f809680c7018c282817f9842005a031c39300c63a046b3802b02260b4c04b81ad06da3f6c24784e504ea05fc24b8e0c835b3a046b3802b1f960a0c03a8a130e5e1ccc3f68755218e120412881ad091e105c0bf83e308c2116c70641ad86da3f6a031c50506c607141c982d3012e0f540d68077060a358c1cf849f00c60c5c6b94305835a127c5a88563062a112a0d6c4791a3e39f474381ad060a447c74543059a3e0c143c88739092e05ba1eac505012e0d4c0e24363838a025c1ae8f5286a718c43088140838b0f541c9850505a6025c18c83531aca060473f8fb91fa20714143869a86a7012403c8d631a3e0e7c6b9836303720ce2024c40b035a01e439c873b0f221e8c41287ed0092123c240841716e2094423086552311012673e80491d0d0b1e020861106a60b1c55f43d587261414169809700b630941b68e851ad63efc7e784af1fde0eb6106828a87270c642828097062a081a18cc097061f309428242c58522139204bc05b012e06de0328f50835b00ac0168e7c812f025c0d68505002e18cc0f484370e4a14bc20041ad88163d3c0db8505012e0b4c0d680cd819a125a0d6cd4d035a18b45778f4b005a0f5404483ad1eb506b606980891eba159c162864b15de18b468f8d73035a1f32162c0d30ace2d443258e66836f025c02d81b7095e0ce41c982c484bb00ac0bf41b78a0a025c16984c304ba3bfc7ed8d671d0206dc7dd83931c1a0c643c8837f0f3d09762618505012e0b4c1878f5304ba0e4e3198a1c84bb167c12e860d149909767ad8e671e9637d4037825c861f06dc7a942f38b7a160a0dbc0410c221c9400987e3101a126c3e881b70ade289c2fd8a4109d506de24d8725011230d423a880f14d903ce13a848302fd03261578c110955025e02d80f30192102c04b41819dfa007c6b240c98886005c7a84097812e03cc16980c91f96359c7dd8079005a1cbc1bf81b6819303247a68d4d03023d2a064cfd71f9235d403c802d0e5e14247fe40978a0a03cc16986110082025c0648fdd1fc6359c08d8e808193010430880d301923f5c6b28e7f0237159c12d40c981a602fc1b0856708aa399a05fc0791d1a35d4015848f05060714397811b05ea1e8c3aa8e1508c212043c480c4812f3d3c7a680f30a0a034c1698f5d0a7213cc5e880d30a7213cc02080790ace02fc1b08611040a37d47ad8a5d0cbe0ebc1c7912b0bf61fa43d0847d0dfa11348bf858d04760ff43018685012e1934179830f07260322282c05b1ea103ce02d80f3095e141420581e905ba0cc2282c40b1ea2140621b812116ee1c9428044af9fca3c0c00b801f1ad50b16780801f1ad103ce169805b098603cc1b341e9807610dc00982c481e7016c16981e9095e1c940458b2d01e512be7ec8fed1f9a3ef44e48e8286cf3f947e78fdb1d0a3fcc00b84af005635aa0f4c08b00b63d440f48b6906ce0fa2261c4c31ea514062fe852e8987016c23d8f50849b3fc4319824c895b14ac6ba441f8a02107c5c9449f892e0ce2205c4ad1a990fae2d98efa87ab01cc6fa416f80ee0faa02dc45900b5032e08c857d0cd1016e7ac80cb02de) (ReplayFast.packedGroup 6 0x159c079c489035103a676e8ed102463b6206ac047001a0324099802f0c161274752807907e603cc76d8ed9021e1292064c00d0192182c2118ec88193003402380c90c163b24305808b0532035476b8d2b06c200bc2cb8a571ba6397408583b281ab022c08780d5005e18ac1358a5d1db5035604582990b2e295c6998cff07fa346a064c00d0192043c73940c98c163a943058ec90c16011c696802f1da218cc52e80890c1609ac76d40c3823217ba006c45900190266216908e801b011c06480d501d20034085848b00ea00cc0d38ef0801b122c03a8033001a0bd41c483910bce14d43a785630b0e0d6c1b0853b096e16a42b4880b100e1fbc148846704ae03b40618099031e05f2074c033021e069206ac0c9038a0d7c087810b01aa36ac8468f351732108423080e91c7d0356087810b00ea022c12d8fab06c2165c5b48a570ac637ac12b843701da1e8c3d087530486026406a86d286bf0714087810b0532083c79a42998b02337c1f9838c838b011c064807500660714305839106b60d8484f8b5b0b0242220e2c03314261fec3ec8075018e182c1c88361038a149c84941c58ff605b41f984f303721ef47288dc1038a428a064c0470c160324005810b021e3ddc019829909160d4e0d38f3c853302247cd8a571e790326023834f0192182c26a903a8193011c01982990192022430588952111032602380c9069f00cc14c40c9808e0324124834f00de125c6ff434f8c1600cc39790c9212213e484740c98c1600cc1a7806f0c66297420280c90a5239321a7c033080a1cd488a839c868701bc711429980ee09e639787332192449c527419980ee122c0cc425b821e3562120c03309260a0c2d88480838b10b40e242118b2e11ca0f4c59719fd0716108804e832733145a687bc818f00cc08780750e5e1d5450988270fb2124c141834309f2194c1af80c682df00bc68e411b806600bc69940f38c1604fc7684047808e3d4402380f30082019408d8fdb1fba09047f18567002e359c3088e8102de0e0c12d416f9ace044c00e81391c19046e02380f31fc2010404581c481e70104079811b0026005a08dc0f3008e090402086110236034c08781390092102c13c8ff082370d4c079c0f302360d3c00b411b80ca011c291829901e6011c12080410c2207a41d480d3032605bc1b38e131fe2007408d416f9cfe05bc742436786ce040400e85670786382a1b3d17d06cd064e6b58d6502df05bc0c984be8753044425a41e983d203ca14cc0f3008e09047468e151aea40040328ff7021e07a47eb828304ba120c24789f514ce3fcc2a783aa83d3010408140f381e607a400b40f380ca011c285804904820104308833901e609e406941938ace437c3fc8193089d09e68008e89023635c2079c04704820194285804920023fc474484ad1ae2384c01580f30b2a3f4c87a82992349015e28889d304f2015c1d443cf8f461ecc16b81c7047503a621b825701d1017e02f91ca87231ce461f87b3106d0abe1c891d0808f011c1bd40c98c6611c41578be10b7a03221cec46f011a299461a8b2d0ac612ac26f84f307390e6e0468894808f011c15843538082004a079c02b008218440794047808e0e6a16cc07923190a661888298832f182c76e4047827a01940238399032e090409e83cf06c201d408782d9004200ac4a384c085b304f416c8352879f011c25c434f81160d3a0cbc197073704f402383a2858f043c8be404f805601bc027419781a604f41e7810f05b201041a980210c16011c31684971c8201bc4a387870f66065c0818f36832f01043088b1b0b72065a12cc497058904f630882c7027903ce3f180f3101904f631583e9027a089a120c259048230947ec4259984a0a4c120c241184a09641cd8fe51d063fac1b7c629091e0a0c03a836f04a212045d3879d08c2207c21f91d28737309412981b904b23094120860b1c76095c305907321020c942308ba684b3309412c837984a63a0a12ccc2504b2083c1be4259984a0de431782590d2d0de61208c2506f21f0c37b809a86f3043c1bc404f81da013a1bcc07508ba0a9412b8531128e1e8c305848121010d7627f8b5d24210d4e02383ba8533010430883f514b509061208c2507350906120849f184a0a62120c49f048230947e6424186a609045898fe684830d4c1ae837d07de043c7f58e831fca35a4081800f06f200741208e0e86f313941bc8275005601dc399916716a2123c2b18548820304046b544ad80923c2224fc49d184a0d5224ec63114ba111a212c10b021e3cb220dc10f1f210fbe01c810287670094212439b85263f62159c2b301c10df60248fea86d700940138de8858b00940108d0e829b01247ac40e1829a0b14070432b804a008468842bd804e00846a1419d804a0caa070c0a3029a00f40b6801503720c94283850d08ee17ec5578393033a0dac0709265057a0df21c9c6290cc205b437b8c13143d0c6627880a285333fac024811d21c50a465e58bcd0f91088e93881f8838b03dc024419785e22c94031409b813629f4113416580923fd20a6c0a30532028c08b80a302ca07140cb80470299065e0e280a302ca065c1e941c58a060c647ac41b1809240020cbc611040a00f424e8a53038a27d41d9854f17d5059605181170a0a06c414981b10a0a065c05183930446159c08881651dd9))))) (q (q (q (ReplayFast.packedGroup 6 0x1fb43fd84d682f301dc01883830e761fb4858844c8183005c060803101e21cec3c887fb0fda05e42b38fd71aea19c47fe4179949211320b3d1db0f4103b60768d66827b0dfc6b3413988fa143c201412f810211c41f083ff224604dc27989e7167903fe024840b13923f4a077c117065d03a61ad80d58f860e4a061c567078101f603b807c818301d403b8fce813338440808ce8812f01dc24580330bce14d439d8af90b5214ec3f685650dae08fa026c05b036d0036006804d1eb2056c024404d809a01a400640558cca0c0c55c404d8182013404b8055004e00340ad831280ab026401380050006000400682cd00aa030c8bb85448187030c0068add1cb639842528e6280ab026401c8405001a0354307866b06420be493c80550402037414e83bd05c619ec201816708fe0daa06ac099001a03540748195105210ac0ad80270c1607241248f451e863cdc1778f2081d30094002800300020ee4245844b0346295472940d58372090a04bc0c1009a025c04cc0210006000404c82bd1a5603546d5848b034d035604c85970655026601080030002026423c82111a5234bc24481a68133003404c866b0c1e0084002800301d203bc3a480d503920cd403e873d1b8612046c840ef974a0032074c0990c1e04ba04cc021000a000c00080e901de03fc04c81391b6201f46e241398a36011c6d781b31b6503fe24b817d04b103be0108025073603bc2cb889504723452077c021004a165c68440e9804200141b68d5f008e0eea04ccd8d1b1e12946c3404d95620264060800d027203fc026809701d2030a026c00d01fe00cc04b8405001a182c02680ef17ba42440ad853f021a3d12077c033001a045c378806d0a3e04340cc40e9801a1f0c1bb8392812f025c00640c38c1603a476d409981820264307800d0642101408b8ba502f210ea04cc139018204f404c8bc917ba003430590a32122056c1b78f45214e0434061409981320b2c28d8405001a182c0268d2d1d92056c017807901de397a04cc09903c906ce0198214813301d428d800d036602620f2c51b001a182c81d815b037e14d209ec139018204f45e4800d03ca0434305815b1e8907962cb818f00ea01bc714413d882a04e4060800d025e17f4139813d036704340cec60b0333056c779413d8066147c30580750d3904be006862b0cca04ba09cc0c1080a003402a839b02722efc060813d0c1603a60748ec8827b08ac31383d28273169c0064099806614f429a89e3013236ba07fc1170a89015630780550365030620a837b00820034060813d027203fc5588bbf0c163eb47ce8fb1060a3de207fc61101fe0032060c117018104e61b6800d02720664305907306de42020ccc5a706a904e618a800c8137089c361809a81db007470640c38066066203ec48b0aa5011e24580330a361544665400d808e016c00680c301da009c03e803902720e9203ec0c300fa03b2061c19d0186003401c8138818703b401380c307ed06563e18194833b030c23580ec8187011c0f280c3033907960ce84d501da009c08a83c8833b096c26a80ed001a011c0128291000a000c0ce81e509161f0c23f8829080601fc21584f31506092630581c92092107485241e5833a1f0c23f807f0c16072c0e490930f2a40ea0cec19d004a09240f2419d804a0674148c2d10f8611fc03f860b039607248208795213d0676148848b000a00040ce847f05b62f5c1b1419d8522122c0018001034e116c313819c852300941dc8027000211fc20185111e722f5c79a425b837203b4121c027004a182c1078dec83cb182c0e581c91c4e1e54727414b8a363e82076c0ed02960dd20e2cb531c6106a61c08f8482971164076800d09aa011c0a584fb0352097c08683b102ce182c2888f26835300cc39d860b066a41720a5c4d50f8600e420280890c5a2a74378814b032b11fc03f414b82120da41a0814b080103b622c8415008e03b40ca848b00ee00cc1a7810b0c160d4a0cac0770066043c13c40ed81da13541d1407f80fe0652076c0ed0b2e0f4a0cac2670c5a1ddc32140ed808e13541cc84d5032a135401980ed0c16423c063903a81db043c39d80ec831f00cc39d87fb0fb22714315846f0856100c27984df0ac6286c22b40ed8c1618b41cd9089034a2974848400d801a03b4239842108f103b60068021004e011c076848b031e108469a418f800600040d3833882fb00840128005000600041958d15094a345a076c00d09aa0356162842105d900360068375008e003406a80c301d903be0868a7281db03b412f848b00ee00cc30581a720da159c2298af881db0fcc223860b20d20dbc81540d5801a035421183b081ab003406a860f028e0ec206ac047001a035420280ef13a62e6421082a908de38bc6ca905b1542417c150906120c603b428d870113ae47044ec40ef8066063c0be905b20be4184064902701de13e20bec08b0c1605f20c7c0330112125c305817d20b6417c83080c906d2063a0bed06520d613b479340d58066101414c816d041e0fcc0be905b20c213cc06a8cd4834b1f643fd8192831f146c29e417d8906337c55040d582120324045845d0b02337c317835c8193079482d400d88b2182c064800d008e04cc01780d502fa01e4122810f07220d8476e417d8266182c752802f0c5a125c52e80e91daa3b8c76f8dd9021e) (ReplayFast.packedGroup 6 0x6a20d6c1ad20a1062e02b80f3094e062c7108e2d08120ab46e742b399de2c4a156c63b1c5e01e41268e348317116402b80f3094e00b41569031204a40a4157902d0a9a409c315818a855f01b40398189204d0ab602b80f3094e00b403882a78e7210647c440f3854e03ca14dc06d00f201c414d42a988da10e407d8dea854f075c31482a18282184c14ec16d064a11dc5408a1e81e7015c079829d02122c4c13b429d9bf20a440368079053706246ff4291805a015c23482118e720edc70440f3842203cc039806d052103ce22c82111efe00b402b8211056e3de47b98395072e03cc31d8e6a81e7015c15b829b1eea159c079429ba0721224821418b88de27145378441098a062a108c21105330424589812a84fb0d84132c2650e99084600e802d00e21ce41db840908323b8431d802d0e720edc20c827d0422425a148c1891ee909f639c83b71f3109de0878c0c84e3042c39c87b306c2321c132ca9f187d0986087810d1a79096e12d8f1b021a40a212dc10f02163c7a065c62b019508fe018802d1a65081601a820483c700d40168da0836b159c03c810f06c20b5c5d487b30f5e437c863884f045e45fc2c686d3096209dc3f840cf806206d400b8eba80bb078c653805d21ee033c555422b80620b0a114c07700e63752113cf7500ea39c2112c22500ea01c46e44225a33639aa10ec7390f22087420c8fb323ee39da10ec4071cd508368238d8f1d521614825420580623af20f2c9f703a1078e87b8aab155a2eca0acc191047d047608784de80af083c02b411583c63a72081c031005a34c202bc11503ae085408e8057011a295a02bc05707a6089a02bc11d044e05645cc846113a610ac13880ab0c163e4401a89b700e6040c02b8e4482b32e6423089d30856056434f84110456159c0f24159973211844e9842b082208342b3815903cb182c7c98035043905660ad860b02b2089430582051b320794759420d88222e6423089d3085608347cc8035136e01cc08180571c110876244840d21ae1122106c15b0c1641b4102caef02f1079603b8246836b00c40168d2882b3043c7c341398062083208ec0670742047409c81e51732108423082c10e06043c0ac860b207640d4713821d2089056638180170c1641240ac822882730e840f28ab1023a0794102842107a601e45cc8461027208bc30587ed21be1cf41489069057638ca09ccb9908c204e412d819d0c16429472781b52105096e03c86ff02f2182c7279083214e009413e4205823a07945cc84610842099412d822f0fda1cf4305820504c1096e305906d1c9e096c76e426584ca0ec2148c361021e0f3a145c025051509f601a82a6840b1fb439e87e5217e00c413e8b37038207820cec3af007e18341c782050bf504760f2811d0339098613982611ba90a2e087836100e20e42139cedd06c23aca12dc10f056903ce6fc8f7b01e6354212cc079049b00d420c8489228e437c2f6421180f200d47da84191c1208446b0424980f200d47c68f890832437c07142438ace0edc86f87f9055d038e2b390b880cf144463089d3241e2e6418680e30c7a019a11fc37306863a82117c56721d108a6752903b1b16389c822801d058d089e282804503ca089601f810283cb011431d8f5d03ca3d347aa84210546056c1708b9908c2144411285671ea508967a987e7089a2b6c3f48f4f1eb60d848ed421580c20402108c073137d083601a82ac83cb01140acc03f02b10406630920f02020afc11441e383ae484c34841b984fa00c419a91350e7a078459a8b36836f00fc214404f803a013a0d5c49b0661064603a82d88303016c1be40bf810602fa0bcc1bb032104f632f82e48197022c065412b821e04aa080c30d238d0296052800c81ff03847e040ef85660032076c443002d0386070800c81a715541ab40c5804a078a060c02f045d019e2ad833e808b0114733404d821e019a022c04d008a016c0698fe6808b01140068f4a813309f403b8031233a06ac66b87ed064d024651e91d0808b016c7a88031008a0db404c80491e123fc4086807701223f4c7fc85a7002e3f842058d710e7208343c889b1073e3ffa048c36d00923c240868091002e102c6b88125051502461b680491fe23c24086866101220cbc078840b08620cf204cc20f008b01140a640558302005a022c045018201544e9869f070610d406280991fe1031624a8412813335ac7f785850f22108404c40458886030402a801700ee00c45cc846101da03bc143848f082e15b43f28755217e03143cf8619008a35ba077cd71003a108470940ed97321184060817900ab1994076805500920932076c03100ee0154076840b00761e9a076c0491e1204340cc81b08183013400680c101da03bc02481b105a63fc47f08c2101fd03be5cc869f070606dc077846f08420402077c13d01dd06de2378fce827b272409e828a81df3f5c6ba83ad1ff903b60ad80491e123fc47e9810d00921994076840b03020cf2076c07500621ce407740c1888606dc00b81b90182102c2108443002e03b419b842706c2159c22a8f588183110c0db80c08373110c0db8017001a0a6c026810f05a63f8c6b392131fc22e644e9856706fe123c2658225147e12a451d41b7836e056c024840b09420cf20dbc1b70cca03c40ad804901de3f4a0dbc10d02b612b20ccc73b02fb)) (q (ReplayFast.packedGroup 6 0x15c074885b1e463c6c6f28073049a3ca2074c26301ce03a442d8017013109be7d883611ef108be131809881d3039c074421f8c521bdc5fe826f1006190410f865c827f01e43b84091812208ba08ac9f722860452074c26301d2216c09f80d5209d04fe42d803501aa409c717828f004604fc0868c7320bd04fe82d90b7162503a6131885b01aa04fc154885b204a136404c8259060e1f0c07442a9827e043442d809901aa0c1c3e182a9004601cc1538b650fb21fb45278eb5055a05b41c9832507f61de43d442ad90b6035481684d901f50aa642d80990f860c1c06a84d91c4203ec074c39301d2497c3d4413f84c6216c06a813e853f216c06a413f90b604fc22c9050827f216c02b82b5053e008c039885b006a1cec154813f1f090aa642d82a901f640a2154c7ed0fb2198c20f429f90b60acc71842918c760abc0c78e9c80bf2ff4137847f00be20a2143c10b021e3cd212cc85b01f5092600f80231a190176523805c847b0a7c69d801f108102ee01a80ba84430434777404b850a3bb40258ef283730aa40dc8d42829f17c40a7421d9822128a02ecca700b902ee0168d8480bb01745558bfd04de18ac0a880bb239d084603a8dda83d734fc00e8de683730aa40118d10828700d4644403b8076045c0a140df8336037a0dac02d023906be0168d5a823b043403c801f160a047209cc0230271059e0388e3682bb27dc1a24145803e344a09cc01f1a1d04a61288344822b0fe44fb925e81f7035407d8dfb00ae008c77540fb81aa015c07d81a9022a102431d8dce822b015c06a80fb035201c409480350e72106431d81148253015c0d484090c763ab208ec1710fda13cc5d0822e81f703ec06a828f057600d439c841920be00d439c84190492419a07dc0d51f0103c6229906481ab02640bf80d51bf2015c06a80f100463ba2078c3a101aa015c15b80fb01aa03c40ac80d51eea2d943f687d9013a293c75340f1a06640d474f80f10f22209481b879f091e0a1c0f540fb8132035402b815d04b63dcc0c58f75013a3dea06ac09902fe03ec1b6809901f6035409c800500ae1f0c08e802302520964777412980ae3bd208ece0523d20d6c1c940e98f8609a43d4839281ab03541b680fa81ab0264079805701aa03a401a829102120d940a280571ca903a602b8eec81ab026408580f301f6035401a80e904c9035607480f302163e5413f823d0f4243d416b82eb03a6088410f87a901a903ee1d080fb013204e408e80571df2008c704411d800a015c1b0848d023a39540118dc8823b000c00283b70ff2437c02b81bb02ba0d940948cf319f647cc6138c2b0ace08bc270811d08c6119428a8517232d04a60118dff1c0206d42b38129023904e602b8eed004637f207dc13901f505160dc8eee8273015c085810f02122c4c77840fb8742026420480f301f60afc01a8f9504fe059c0a28139019e3b1418b84cc82cf00d47ca8e6f04fe05747c78f911f32159c29c858d06c213cc0b341399d8604e47db414582ba051418b8211006a3e3c7c88f990ace0d848758a9f035d084613e873b1f3206947d541459f6e3e5c09cc03504f903ee10880351bf9026604c8d530132354409c813f0272026402b82371a0603ec02b80231a6903ee0a28d5900e2357407d839f1abd05160388d55006a1ce420c8d5c827302646a8809900ae087409c810b1a6904e6681805708d235840388065076e1ce401481450271087604c8057043a08de130810b1a85087602b82ad043a00041608023046e3462160c00100ae352c11bc361046e09fc236421d9a0635844e48d5900e2347410e8d5f01f63572156c2ad00ae11a2156c2ad1a1a34641b091e91a290ab60388d55006a1ce41db8d608553007c00e8dea854f01cc04e429ba09e147c830409d891202740b1429180ae1ce420c8ef4822b102475a40d39c5601bc755409d88c20cb204cc0570132019408a809d1ee202740698099052201d403c80711b9e482c7174291813a00b4148409d8132034c14d809d06a2062a04ec02d00ae0a7c04e839f1ef90a6e14d8065005a015c1cf82a7003e007415442a78e72027420c8fb281a70264032805701a604560d4805700ca043c0858ef081a7026406982a71c420454039806f204e11ec74e411580ca40a402b84a7005a1cec39c87fb0fda1e44156847b02290ab681884d7204d0a9e04c80d3055a00b404c80d30523015c25382a6843b17ac0ce40d3843a0a44069820d80da0622069c02d00ae0a7c04e82910e721e44392863b0bd618ac2378a6f07d21b544e285fb01a61b1410642918316015c14f802d052201947158e250332388a148c057005a0a7c04e85eb052201940eb82c11efe06647ba42c1a0863a8c81c86bd04bb123c12e4291833a3df210ec02d00ae0a44315846f138a062431d872507d21b540368a1f01a61b14234821c85230b0414880791bfd0b06016801d00e20afe39c83b708323ed215dc05703510ab60388dfa851f01e4147429f803e00746f1418b853e3dd2079c0790991026602b80f3094e0aec0c586f70132388481282af064a026c816846102c6409a04cc13f057e0b0471882ad1b9e01d404c818f1c5d0b060b684f3027e00b403889bf0e7610643fd8f850a3e137c2b1881b20de1c2c1928477143d0afe0168e2d00e21ce420c90548577015c15ac1091626) (q (ReplayFast.packedGroup 6 0x2bc34f802102023d2a072cdf708be008c34f8ee681ab01d487240b380ea01dc802407f84ce11fc414807f09a612f2058c1bb01de06f2057c69f1a9d021e74d802b1b01020602b82bc80f714046dd404b80ae34d201dc07900ea3b1a009c03b009602c402a80130096015c05880af010e020403d40138096015c05880af00f6026401f8013002e044c0598079076102c6025817f01aa021c02b807b00960194058810d038a09841648e588163035403d8057016209ec1ba40d580960354280801681ab015c02580650352012c23d807b00ae02c414780b3816600b457f40b3810e01ec029860b20ba066483640af80ca06a2043c07b0096019412f403b809601ec08e8087007603940408057021a02ca040c057015e09ec305805700a634b476e8e5f010206d476440af81320f3423c4087823a01ec025808700ae039430581210a3217fc23080d500e2009412b80af1842049a057c0531dba02bc7a34127822e049c13d86af021a1fb47a184171e6d049e76c8ec90e7e443206ac0d5079a3752043c09900ae0ce43058127005a08240438131025a1b7c76c413180ae03566f680af1ba9021e093802d0c16026402b833901aa0824016812d00e2015c0298f43214a11ec0868b05211e1fb404340d58132015c19c80571c9637b4086847b01aa0a5a093c60b0132015c19c80e51a8a02bc696411d80f6012c08e84a1009601ec08e807b0c16012c03280e50456049c0408065070e0824029813103c21e34410879121be427c768908902ee123c4bd875a823b182c09b811d04ae182c02980650a3202d484d909f08de427484482ef01ca3b4209bc60b00ca02641d38137026204b408e413780ca00b46da413180ca426a093c0651b6904760328e4480f7026403d805701e701247f040f18132015c0d8408f80ae012203dc04b01320394022406984c2365a025c0990096011403d80c30212182c02b8069162603c203dc04b00d202641f8406980f6012c047806901320114061860b00ae3bcc0868fa4811f02640228253084600d402b8099008a182c7688e5f1db20b74086827f070a375203dc117009601ec589808e815f043413d408f811e015c04c804506b2015c04c8045004e04dc13d408f81320de203dc04b162601ec03a8099008a182c03c8ec880f70264022808f00f6030c305805700a602bc0868f3b0cca0f5a057c053213d023e04c8045011e199405740c3879a09ea057c3cd0c16015c1978491015e03cc79b848b018503ce02b83d71e6902be08683d72111023e02b8099008a0e9401a8099008a009c3058ed1021a2d943f68ec9010f133c0b8407b8132011402981968097012c278807b010e0a4c03d808708b2015c05780271dd5021e0258099223501ee08b804b88b2012c03d82930132015c04780f302ae047404380570352049c03882dd1bf5049e01a8b650fb2049a08ed0671b2e08241da82dd1c6103ce04c8057011e02be02b81a9015e01e47c140af806a0a5c7c4408f82260524058407b809602647a7404b88b2012c0c4807b15620b740a4808f00a6015c057838b1dda3e3c0da8f98815f015c07980b300a6043412a810d023a052c23f80af105104760da8fb681e7015c69a8d5f021a095203dc05700f62ac408e8137156204746fe860b00e2015c04c815706722e0c079411d80ae055c0438053006a0474098813d04fe04b41048d491a96146c9278ad6827b182c02b8f4282630474038803500ae055c04c8339010e04346548b652192049e3fd8328823b015c0ab8087023a34046f882090a3620ec2418def04fe049a08ec03502ae021c086811d04fe09ac01a8d17041207843c891470ff20ca208ec03504d6394203dc3651562015c03d835901f6026419c810d054a2e0c30580f38cca08bc1048da480f7015c03d80b38c163bca03dc0f30cca00d402b8ab1021a075c03d83b306b60ba417382fb05fa020c5fd817280f700d402b80990672112c053404b8c7611640c4811d00f604d40a480290166012c075c07907a5012e029866b00ae03ac0988ef51dde34d4025816a826304340b58f9f1f6a06d46ae40eb8042009c69a40b3827a19ac02b82bd1f3601e40598137026102ce414842b00ae0af43358d59041204c47d3827f14620c041ad80eb05d20c7c059413182d63e9a08ec057026204dc34b836501f6026402b81ab00a619ac5c1816b1b4e41d4798811d210d04c61b2823901aa015c04c8339006a19ac098822102d63e7a098c099067200d4029824d050a0d2c086827f0912159c0988ddc849b19ac0b58410847335641048e01076a3e9a117c3b3169626e20c4c0990307015c0c0416781323d5209bcf91021a3bb207dc07902cd03a604c8f5a81ab02641518079061d0206040912315960f843928137139e287a04cc09900ba03a2065c10f1e81026607481830196216c0748c210131032e42d80d510b6015c0658f231e3603ec0d48f29006a015c42d8de500e203a420c8739031218ec11c8484822b0c1c08a40cb8196075c07d822f04b2184c068422f80ae216c07d81a901964094710902f205200d401182af0a3d03ee21180e8819703a41b680e910b6015c06581a901f64094710902900460a42065c0cb01d1006628c8b770a020062074c0e701d208bc02b885b1e4a098c06a422f81ce216c1268017045d0936131829f04c6) (ReplayFast.packedGroup 6 0xf4c02b8099029a005404b860b0075025e0bc837a807700545778f92802b005402d803b021202c409d807f01fa009c3058fad054e380a01dc01500b613c41e98117002a03bc096805b007e13c4084803b1ebe3dec7bf8057006a1224774802708b202747bb818b17a2061c414403b802a03bc02d803f021201e401d8f6f1ed60d8422c8f6701c6437c1e7403b80f2042402b803500760d841e7815306923bd201dc1091f6a04c4013809c802b00fc2788117007600547c18f891f1a048c67a401580761a2400a824b007e03c42788097018e02fc0208159023203dc7cf8f9b1eea052c0d940f782121d7c02383b71eed031e00a824b007e05dc07840bf8232004400a824b007e039c078840509e203dc1ef83dd07b6004493480df017e304410e82f3020e067c04a9230812f00ec00a824b007e039c07884f102123e8c7da8e091efe3ec42448073072e358410d8a6b18ba0d6c088811924d23eac023851b00821ae40bb819b15f500ee00a824b007e039c078811902ee019c0b280971f563edc7da8e091efe3be43d28023018e00ea04bc165007e019c00a824b01ce03c40bb811909e2042404b8eef1f423dd46ff87a500e2008c01d8491076d025e01f8067002a092c07380f102ee046408481411de2316c62b8fa91c021e940118097007505060b28015049600fc07881770212044c03e81411ef9059600a824b007e03c40bb811909e2045c0848f831f1a3e147c5807d02831e94020413b89e20f4a096cf6100263dc2078c09909e2045c7b28f611ebe3dbc08980f0825313c47c7801504963dcc08b8f811f32044c88e405980b23d82092c0270275047e22c8f9a8107020c0b740fd8c1633f2078c1191ecd03b60e4879480d701ac0094083806600ac6aa404d81ce0482024cfdb1ace03b47ec403f853a00fc00780ef06da01247b2804d02f204a47b1404d807e047c00780ef00920f9a01fc0490252003c07780451f7a020c01f80f70361012614e8459001e0db408f805700a6012407e80e9030205947f0812d002e03c42058d7100f200b4092804c82530a7400780ef0c5210143098140801f083c1218629001e0a82053c499036a04a2007c171064a13bc073816d143e029c2bc800f0022206c1df8474831b283c0db4185849207aa0b4c1a508a1032682d80c9094e0a6a06fc083052a037a08fc1170cde047c0b4831d0d4e065c07041718866496a0b4cabd23d618a41bb866f023e1bdc19d86a50dc504de087827c8253008c683411ba0e6182c7f240bd9ac63f0c05e8fbc822b04dc0b88dc507a2367a06dc099026e37146ba810b062e05a2053c66102da18a40c2832481170a0c12e406b821e030a020c00d08b201aa006c00d0082184406b805f00ce05dc2f58541086a0f6c64c85fb24d2067c06d84ba80d739bc01dc1a9001a022c3078147233209340358ed31dae3a8c6958ed11d8e00ec017842d091226dc20684610fa6431c42d8eb106c204a411d406b811600340bb83230c1e051c0ac806700be10148cc865f035201ac084801104020f2c1de86b513d2144c08d80a708da068c09c8e5a80d706a400680670116183c02f818d233201ac00d812b0052045208dc02f023608bc69281131a510636006805f01160034202860f001e197c580806702ee17ac1ed8323031a080451c80dd07960ef454c86b516fa05d2045c00d04c6003402f8405035205bc00681a9049a088c1278225043e18ac739808b00ce11bc5eb84508117043c39d825304fa3b8c045862084a7147c754421f880a019c10f812b04a600bc08d822f022634aa129c2531dae3a8c0dc827c84a7094c399851f224e3b7c77180e31d51094e22884a508d9093e42d800c844b093475c8eb51d623adc09184d51d5d088e006805f044906a6006803904361a8c5e78bfd0351056602f806d02b1087e6e88d291d8e1484766419f833e05d20acc24b02b1045611284691cda39ec13e8e6a814b003433086f7043e045401c821b246202941ef843d012a088a126c00d048705dc1b8820a830b0fec23b818484730fe49158542845f3a7c0178d2282df05bc73741e58132014c022419785ee065c0f24221805e147a108c6bf0019082e192847707250716017802b1d7506ee14380c8836b010c00f849882a7009c0a940cf806a033a054c0571a7d014604280a9049e014417341b180923f120d5c63b073506a6907814f996e2b940a78a0c832f085c4fb864f0df627ca0c4c28101c102563508094825704ac0d44177960227dc0e881d50616193a0b9c0e11f7104b604c805309ea026402982ab008903c60298099011e3f4a069c2cd0025023610880d2803303c430580f105ba00640b88dbf214a393c016812d209202342ef4171841608246df413d804e04f20b5c0571cc904f60298021026f015c6a5413180ae3be2093c0991ea1048680a811d8c163ef2089c079021e090a080c85b201503960738e1a815f0264271406581323fa4029908280bb405c74b81571af901667b483d91ec601947b3810f00b23d940738df700e6098c7af805d04863dba048d0df0ff2024202ec0591eca3d8c1318f5f073e11140b685eb064a3dac2838aaf07f60dbc2d68e6880b33d8c057805900ca3d9c087826300ba11ec1b68f5f044a167c13e8f6e80b3016400c40af81ca02bc773801f004e353c02c8f4a815f)))) (q (q (ReplayFast.packedGroup 6 0xeec077810f020a0c5c0bc80150a3602a4031c06302c102a63d687b321921fe407a40a5804603bc0458035002a06ac0bc801702f5023e22c839881170554011407782760052032c03b008901760b881f8804711647bb845900ba005426d809900ca01dc734803307423d94059848b034e216c787825b01ce09e40118e1680ef017400a84db00ee022c05284d51d423c7481f80330a36023a052c0770c1e051c7ba4095960249f2047c05f02b2139c71140778116136c02e80150082116442d825b006601dc13c807d008e017c11e82810c1e0294826408b80ce136a032c4db0132003c7af405d8666019402e8fd280cb02647af806510b63dc2032d1631aa2017c08788a50406035c215800f1bf2013c735405d88b20ccc0478172809b01cc2a640498392072c5d4401588b2012400a80e1024101260938459009a0124029805d0026019405480b720f2078c145907080cb1164026804900ba095c009805300ae1094032907f1e5a0bc409f406588b201740098057084a182c03280910025017602e8354809b017402683550129013622c804d012a015c045801300f2109405d8361018a024475e8f2d0206050c0a9409186c201e404883ce8177013404a80531f31025600a8f508117022c026c459002a0384026408b816e3e3a024c015054a383a00ac45901ce005471c885b1c5a0e8471b80bb007e061200ac09900920054080404988b2005405d809510b6414404582810086183c024905520ae3ab401f830520b1025600a83a110b6413a00ac2cd01be0054054808a802b025406f810f059a02ec1d080e701f6022c01c821b24620a0435180150bfa09441348361156e00fc843810700822e9c23084030cfa18fa06fc3a101323d9401f80f8812b11641d0907108b2026480982cd0176022c0338177160248c435180df07be0bac1288095027e082c83f408b81fa022c22c83a1209e414400e80bb01ce03ec01f800f20b23ab40158187142605f2045c0fd003a02ec1d080e701f60464045803f001e41e40e281368233116405d83a101ce03ec01f800f20fe01041b0802b04ca019c212408b81fa02ec0878113007e003c020808b210d03f622c80bb074236846c98da30226062a07cc459017602640c69012813f32dc04f86a2817701747b940b78152026405b81830026182c07c80bb06c2019207cc45900ae109205dc531005a0ecc16e82a4816f017404c83d4815301740548099016e0f5422c8099002602ec83d8fe900ca043c06281171d7d02ee04c860b022e011205bc0a90132046a054c45900ba02a483890331eca038401c801b00da02dc827810f002a0d841219078816f11640548f6510b6038204dc46f13fe026a054c11709a901761bd812701dd012622c804900ba02a4070811d00ba02a4305805a81530124007804b032501760258d5a80a300fc7b7404988b2004c024805100963622028c04901fa11646ac404980ba046405b8049010a00dc6ab404980ba046405b80850092055402880370132359c0298d9e80a3021409180371b35012602e8119016e021401b811900ba02dc04280490152364c6d4810d0ace0142024c09901f2014c02440b7802602dc0818d8500ae06fc12a40b78026026405b80530096359205bc0130132012c6c280bb1aca36446c380570a36159c0f380b71a750466025801300ba36746c78db10232371402b85671a920434028405d80ba0c6422181970c1613720cbc1170132064e42d8d7680bb017408b81ab1b15017622180b900260c6402e418d82263dba065c4590216032a08cc11903c9062622c81888317116407082431b51061e22c841b170241420c2c1131c7906060178d568253090466c841c818b0f34062405f8252017a0a2c181028a37b20c0c023003a35120b8c28d052a0fe20b7cf791ed2380c137809907663d5a0b6cf83044e3bbc1388fa282d700b44874165827606020b0cef301de026430584ac82bb1a844e041578e12279402740ef84c603ba0a8c1b9094a11420a6c1510299004633f86870bfe00420a8cf91066a3e6a0a6ce6f1ce6064c73c414988da061443b845081df03bc13182128283008c09ac2151e25028e70f84211e2d0146316866500a20f741f683e5167e0bec09a814106b60d34376868309e62cc2007c00f01450506007823880a3003c028405d801e017209dc00f055504d600785428253003c0d04119801e058201bc00f006d03e600780f8822f003c0ab4111801e1bc2084c00f02a1041e00787428207003c0a440fd801e0b7a07bc00f0269006e007801a810f040c04340f183ca05aa06fc4250359031e1668236818b272400940c183ca08fa05fc0991ec902c60628012813b030400940979cd2012e00783648077003c103401584363172008c1cf03fe07cc0fe400f822e005401d8059001e039c08c80e0801f045c00a803b00b203bc0078797025217ac0ce800c801f045c00a803b00b203bc08b80150076016400884f1001e04a400b8611114a150410c8e93001a18440c680df08fa057201dc01509e2045c04c8057029a00ec09d804b012e01e426d404b804e008477680170095025e08b81d7007604b402b8099029a014c00a8109012e3e547768f991ee609fc1f14097822e015c04c814d09e2042400b860b1ef206bc0fa403b80ae02640a681170562026402b814d09e2) (q (ReplayFast.packedGroup 6 0x9c002812d001e02640028b6d013200146a78099000a3db40118099000a08845eb807900e202fc2388df6801f1164006c0991ece001602984590046001403c804301c2017c007803c800b116402180e100be003400a807f000a1a8c0e8821703aa216c0dd811f0302052c00889f303e219f400d840100da10ac02089e2802311640118027001a0054008807f01c200143518b0100be216c0dd811f0086052c0c081d5061600e40688159008205b2021c459001a038400880050d46075432f80dd068a2a6433d84772275010609c81451a8214946f4403d88b2003407080050d46020c03f885b00de005401e815108d900f622c8023001a038400286a3010601fc42d806f002a14fc244848b1ced00e601e81710401003622c80e1000a07541858b010022296c0b8800c800b116400280150022296c0708039160209b40b84039800a003400a400588b201fc070885b00de116403f80e11602025405c80770046116404a8033007201c400280730112094403f8043011636dc236851e80731164002808901c22c0400880470072003c67f403980720174020404788b2022407080730c1e0014128807f008634547238e512462011c04d8e4280871164011803301c20354240841d0f3a207c27b8617028a00e410d8062800b116401180730c1e022403f80e110b6075c021802f000a013c037806100da01c403a88cd0035018622c840500fe038442d87330e76449c3ec80530192018424490670a3e41ba029c31909a9013e22c807f01c2216c095800f08b2008c029807101c200bc002827d04a201cc027851f0082008c01780710e761f6439991270c1e03543848a4f215211841449094809f008c22c800504a200bc02980710e761f64399912701c209f402783970906010406a8a4f2142337c845405380461164128802f000a022403f827700a6391c06a808e80a7008c002802f00e6183c0448251001e010403a80d50a3e3942002c459005e010c039860f0112094403f8003000a06e400e801f08da114402984a51b8e0c646f44073811201fc0c4846908b2008c04f809500660224128807f01c2216c008806f00e6035413a81fb0406055c702409f88b20624070885b1aa6062403f8095011211a422c802301c2216c0c4807f00d200cc03a8a1304fa1f643f68a4f1aae277c6b04095801e0102047c00f1ba5022e3078dc080c3008c206842b07fe11843eb905d085a365202ec45901c2086c535805c8023003c006845900220384918834700c201de22c80e10d46086c01c8077029d004622c80e110b6022c0088459002a337403f806f1cda3e14011807504f2063c7c1408b88b20044070885b00fe017c25340118022022622c805f01c101de22c80e1022200e410d809e8023116403f80e116020a6400a83110022074c17582d50f66022403b80408113116407081d305d60c440e880010006022c30781f7029e0222045c18908d101de2a58022809f11640118ed101aa426a008c45903de004410885e301c2085c0ae821b00fe0a6400a84690416008c22c80e107fe10ac0f6801b00da085c10d8203011609f403b8e491dae013c6dc408b8066010203bc4590046038420184f302ba0c4413e8b0717ae306c175856303aa3edc18d8af305fd004622c80e103da006c036821702ba086c03f8b0105320054230808b03aa0944056863d008227dc2378033078a0c8c0ba80950ac600442798077029206e203bc45900461cec03b8c1b0fda43a476382832115022622c80888117116407081ed003601b410b821b00fe0a6400a831105d60c2c18d808301130b5458387b502d206e2042c01d0a7d01fe22c806701c101a622c80c700d101de619802280e7008c03a8491163101be22c812a80c704a4011405380460f1c27c404d891210b4017840c804f08b4011c0770046182c077805702c2009c031806f021a06ac0528015006a014c045906d20ba41a403f804d1c6501be22c808b20c9018e0118063014a01dc03780a100e6022401b860b019a380a039c60b00e6065470140738c1603bc08780cd0452375472582471a2501be30581ab002a01bc047808500e63e72042c089006e03bc02b816105e2009c0d5810f006a014c092835b010a35746b0804d1aad023e077805702c2009c0d5810f006a014c73b8e7b009a39c2037c60b01de015c0b080270356043c0378b65066a3e72031c08f00ee008c077805700c60584013810b014a0054344807f08b203bc01a80530c16426c6738ce51c8a427c244807315f233e453981630b52159429d84630a39023e01181ab011e01da052c02315de018a050c02300ee06ac1e94077804603bc04c804500ee008c077809900b5018e01180ef00ae018a042c0ef006a1ce43c38209177a13440e64063810a018c5df408580c6008c07480ee80c7018c04284590116008c05780ee810b018c052808508b20c4a042c02301de029418b806302160bc4217860b05aa1eb43d990f50f6a43243fc80850142116401180ef011606ac00b82050299028622c810b01de08ac69586a901423442042c459010a00dc6da40a588b2008c077816700c7018c052808b05610296045802301de026407940638046018c077809902ca0112031c0230356043c0778317011602940548017002a06943da80628153008c07780a9085e0582054c0230356) (ReplayFast.packedGroup 6 0x4c3058035002a00c40168009234a0b5406d82f1038e005c078910d00f5004e0008023001e000c006803f0022002c3058035002a00c401680090f3a1e8485f90f503be469413f80db1dc201ec00b400b801a00040038023001e00240ee81db0382070c3d840078046003400780030016004c03a807100f2001c00d801900560c5c6ec82dd1d9900660118001001a006c00c807500e201e41048cff05ba34a200dc00f0002003422c80190016004c305800700360c5c01582091b6a003c0118001001a182c00983610036292c13f800b000e0c5c0158209003a01ec00a91250f6a01b43158620803b000407580228037008c0018079041a3e8200cc06d006e008c0368019112a064200cc0010046182c03a801e80270004006803f0026182c02b8f468027000401f80030c16006c00c8013214d006e0118027007e01d403c8ecf0b2e023200cc06d006d004e0078001001a004401f8003000e10bc08a40038002003c006802308b2015c00d82090032000c0098081003a00841b0839102a628c479f4021800200fc22c80030d1500760008459007e000c305909f001a116402b80031de21164007800d0002008c1b0801b0412000c009808105e22c6c3d687ab217e1e14017816a803700fc0068011001e000401184590026000c6dc83610032015c6a1806902a60ecc03c8d1105ba36aa009c013003300340008003006a02ac00a40138022003422c803f001e000401180130006015c06c80190256182c7d5836107660e4403c801a80330004007802308b2003400183cd04f6042c3058018802700fc22c800300263eac0008023001e003422c860b00060314085801980ae3cf2009c00108b2040c1224003803a000c0068035002a02d400680010c1600d400a860d006200b400c84c71b59000e006802300020074001801300d6182c00fc1031ce9004e0068001004601ac305801f00460004006860b00d6004c00d401f80e2006e6ff81171ba9000e001800f0002043c3058027007e003c002816e802700940094003801e008c0068001003a000c00a801b027a007c04e820900420bc401c8b6f046a08cc15c4021801a00fc098401b8002007c0108023001e0004087801d06c20e4403680391636006c006800100ae182c0194039801a008c000806d003a007c10487ad0f5642fc3c2816b04620734007800d00020bc43058057003600ce2078f368057003c01180930019007e2438000803304cc0004003801a003c0008023021e030c00c8001001e00340118361021e030c00182f10386071c00f827f13f62d5200fc00d00ae04247304003801e00340008023021e0d8400f800305ae1eb43d987ab217e1fe43c2802b03c200be11881cc8057008c0078001001a043c0618209025e0424694401f801a0004011800f021e030c00c8361072200ac0764019801a00fc00c81091d9d00760068001001e004401f8023021e01e400e801f012200bc061813d0c160e440198015021209ca019c0230002003401f809d1ac100be011803f0002003c006810f003a0244081806b1cf5007e00e80110002008c007800d006a005402a8029021e03dc04880c0803b00340008011003a110c00f8035005a005430580171a25007e00780230002007c03c810f005e0d8409f81c9072100be0078023001a000401f810f003a01e402b845b052e394a00fc001001e008c01f800d003a01e4178801f00560d8402b8df28057003c0118001021e072c1c8401f8022003c006800105e2110c01a802d002a005c02b8d00803b003c0118001001a01e400e82f1004a015c00f40258046003c000800d004a043c1c882cf038626e200fc00f00460004008800d021e02c43058443006a005400b8d44803b0004011800f0022003401f810f00f202c43058257088604fc0098035002a005c6df40138046003c0068001004a095c08781d8802300340698022801f00340098022801b00140de8001801e216c000800f000a026410a83088003008c008801d0002003c05a800d000a0e8405f8099007e3dbc42d81131aed0046011801f003a000400780b50c1a00440068005074202fc03c8099042a197c053819924023dba00fc00f000a02640158e69007600760118011001e00141d080bf0132005400e801f091200cc6be8e1d005e0212019c023001a003c00283a1017e005400f801d013200fc7b780e30fca353c864804c803f003c04c80051ed50076006800f000a0e8405f8099003e003c0028099012d003622c800d001d0046073800f80ca1412000c001002a01940008099000a216c02c4001800a003c04c8011000200740258e6900660e8405f403380220264002801f80fa014200ec099000a025c0118459000a026480e885b201a00442028613003a02fc0af8f6f06c2151c80d401d8046116401980750132001413c814101c9004604c800500ce216c184400f800a003c7a5802308b2004c02b850a801f011402580018046001400080d3001e216c0ad83ea801f000442d802308b200040698405000a03fc7e3851b09fa3d9403c80bc80031164002805b0132003c00880011af6007c09a40018006000404c8005003a36046bf8bd7094a02fc2388215014d007600180010132001400e801f0072085478c4039813200145eb80a3094a02fc23882151bc1004604c80051aee007c10a8f10801f))) (q (ReplayFast.packedGroup 3 0x8c000800500920e42004c001000a001c007801108b200340958104800b00340088035002a05fc000800f001a00140018009062e00d400a8179005a021c23d8db08013003400780230002002c305802d0052004c00487ad217e077c13f8019086e005c00d80f71a25006e00180010046003c0068011002e004c00580090f5a42fc0ef827f003210dc01a801502f200c401681e9019d005e00680010046003c0088013001600243d690bf03be09fc00c84370c1600d400a8031005a005c02a807b1bad0066000800f0006003401f8035002a05e4018802d212e370c2808ee0801300fc001800f000200440118007001a) (q (ReplayFast.packedGroup 1 0xc00390a68003182c0004007800e008c1b0800e800f002400540058012001c002800f0002041400640098006003400780570012032a005c00f000e) (ReplayFast.packedGroup 0 0x8005007e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36751 : (runProg 6 (evenMask 217) (s36751,get4 s36751 0) p36751).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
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
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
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
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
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
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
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
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 10] [15] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [63] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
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
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6631 := (m.poolC false [40, 51] [63] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h11 h50 h66 h75 h77 h98 h116 h118 h119 h122
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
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
  have u58 := (R u122 Z2946 122)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s36751 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3710,(R Z7563 u119 119),(R u1 Z3 1)⟩,⟨Z988,Z5097,Z988,Z988⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R Z6108 u11 11) u75 75),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2514 113),(R (R Z6925 u11 11) u75 75),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4010,(R (R Z7783 u116 116) u119 119),(R u65 Z227 65)⟩,⟨Z1163,Z5408,Z1163,Z1163⟩,⟨(R u118 Z1970 118),Z6400,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u122 (R Z2994 u114 114) 122),Z7084,(R u122 (R Z2994 u114 114) 122),(R u122 (R Z2994 u114 114) 122)⟩⟩,⟨⟨Z401,Z4290,Z401,Z401⟩,⟨(R u122 Z1342 122),Z5692,(R u122 Z1342 122),(R u122 Z1342 122)⟩,⟨(R u122 (R u98 Z2170 98) 122),Z6714,(R u122 (R u98 Z2170 98) 122),(R u122 (R u98 Z2170 98) 122)⟩,⟨Z3222,Z7206,Z3222,Z3222⟩⟩,⟨⟨(R Z695 u13 13),Z4626,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u32 Z1521 32),Z5831,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u77 Z2341 77),Z6816,(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3465,(R (R Z7344 u11 11) u75 75),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3821,(R (R Z7619 u116 116) u119 119),(R u1 Z38 1)⟩,⟨Z1029,Z5213,Z1029,Z1029⟩,⟨(R Z1812 u97 97),(R Z6156 u119 119),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2645,Z6971,Z2645,Z2645⟩⟩,⟨⟨Z277,Z4074,(R Z7829 u119 119),Z277⟩,⟨(R Z1200 u119 119),Z5507,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨Z2021,Z6458,Z2021,Z2021⟩,⟨Z3035,Z7110,Z3035,Z3035⟩⟩,⟨⟨Z472,Z4382,Z472,Z472⟩,⟨Z1401,Z5716,Z1401,Z1401⟩,⟨Z2223,Z6735,Z2223,Z2223⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7232 u116 116),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z775 u75 75),Z4714,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1559 96),Z5864,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2388 112),Z6848,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3522,(R (R Z7375 u11 11) u75 75),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,(R Z7667 u116 116),(R u65 Z130 65)⟩,⟨Z1071,Z5336,Z1071,Z1071⟩,⟨(R Z1869 u116 116),(R (R Z6242 u11 11) u75 75),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u118 (R Z2782 u114 114) 118),(R Z7010 u116 116),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨Z320,Z4138,Z320,Z320⟩,⟨(R u96 Z1241 96),Z5558,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2050 48),(R Z6512 u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u122 Z3081 122),(R Z7141 u119 119),(R u122 Z3081 122),(R u122 Z3081 122)⟩⟩,⟨⟨(R Z590 u11 11),Z4446,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1430 32),Z5747,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2253 48),Z6756,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3333,Z7276,Z3333,Z3333⟩⟩,⟨⟨(R u50 Z896 50),Z4816,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u96 Z1602 96),(R (R Z5968 u11 11) u75 75),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2431 112),(R Z6879 u119 119),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3613,Z7494,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z187,Z3879,Z7710,Z187⟩,⟨Z1127,Z5376,Z1127,Z1127⟩,⟨Z1924,(R (R (R Z6272 u11 11) u75 75) u116 116),Z1924,Z1924⟩,⟨(R u122 (R u113 Z2924 113) 122),(R Z7049 u119 119),(R u122 (R u113 Z2924 113) 122),(R u122 (R u113 Z2924 113) 122)⟩⟩,⟨⟨Z348,Z4226,Z348,Z348⟩,⟨Z1292,Z5597,Z1292,Z1292⟩,⟨(R (R Z2109 u33 33) u57 57),Z6624,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z3152,(R Z7169 u119 119),Z3152,Z3152⟩⟩,⟨⟨(R u77 Z653 77),Z4514,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨Z1484,Z5785,Z1484,Z1484⟩,⟨Z2292,(R (R Z6778 u11 11) u75 75),Z2292,Z2292⟩,⟨Z3395,(R (R Z7321 u11 11) u75 75),Z3395,Z3395⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z4920,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u96 Z1646 96),Z6048,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2473 112),Z6904,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3658,(R Z7518 u119 119),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3735,(R Z7572 u116 116),(R u1 Z9 1)⟩,⟨Z992,Z5137,Z992,Z992⟩,⟨Z1783,Z6122,Z1783,Z1783⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R Z6931 u11 11) u75 75),(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R u113 (R Z2521 u97 97) 113) u114 114)⟩⟩,⟨⟨(R u77 (R u65 Z237 65) 77),Z4026,(R Z7797 u116 116),(R u77 (R u65 Z237 65) 77)⟩,⟨Z1175,Z5413,Z1175,Z1175⟩,⟨Z1989,Z6416,Z1989,Z1989⟩,⟨Z2999,(R Z7091 u119 119),Z2999,Z2999⟩⟩,⟨⟨Z406,Z4306,Z406,Z406⟩,⟨(R u122 Z1349 122),Z5698,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨(R u98 Z2177 98),Z6719,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3236,(R Z7211 u119 119),Z3236,Z3236⟩⟩,⟨⟨(R u77 Z705 77),Z4642,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u32 Z1531 32),Z5836,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2351 48),Z6822,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3498,(R (R (R Z7349 u11 11) u75 75) u119 119),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3826,Z7636,Z88⟩,⟨(R Z1040 u116 116),Z5231,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1817 u97 97),(R (R Z6170 u11 11) u75 75),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u118 (R u113 Z2712 113) 118),Z6980,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z288,Z4090,(R Z7851 u119 119),Z288⟩,⟨(R u32 Z1209 32),Z5528,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2027 u119 119),Z6466,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z3045,Z7116,Z3045,Z3045⟩⟩,⟨⟨Z479,Z4398,Z479,Z479⟩,⟨(R Z1409 u75 75),Z5728,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2232,Z6740,Z2232,Z2232⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7244 u119 119),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4730,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1573 32),Z5868,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2402 48),Z6855,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3533,(R (R Z7381 u11 11) u75 75),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z159,Z3864,(R Z7677 u116 116),Z159⟩,⟨Z1089,Z5353,Z1089,Z1089⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R Z6248 u11 11) u75 75),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2795,Z7021,Z2795,Z2795⟩⟩,⟨⟨Z328,Z4162,Z328,Z328⟩,⟨(R u96 Z1247 96),Z5563,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2065 112),Z6570,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3105,(R Z7146 u116 116),Z3105,Z3105⟩⟩,⟨⟨Z611,Z4466,Z611,Z611⟩,⟨(R u96 Z1444 96),Z5751,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2260 48),Z6762,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3341,(R Z7288 u119 119),Z3341,Z3341⟩⟩,⟨⟨(R u50 Z902 50),Z4822,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u96 Z1606 96),Z6000,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2435 112),(R (R Z6885 u11 11) u75 75),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3617,Z7500,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3883,(R (R Z7719 u116 116) u119 119),(R Z191 u66 66)⟩,⟨(R u118 Z1134 118),Z5380,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u98 Z1951 98),(R (R Z6286 u11 11) u75 75),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u113 Z2933 113),(R (R Z7055 u11 11) u75 75),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z352,Z4242,Z352,Z352⟩,⟨Z1306,Z5652,Z1306,Z1306⟩,⟨(R Z2130 u97 97),(R Z6632 u116 116),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3156,(R (R Z7176 u11 11) u75 75),Z3156,Z3156⟩⟩,⟨⟨(R u77 Z659 77),Z4542,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨(R u77 Z1500 77),Z5795,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R Z2318 u13 13),Z6797,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3434,(R (R (R Z7326 u11 11) u75 75) u116 116),Z3434,Z3434⟩⟩,⟨⟨Z968,Z4965,Z968,Z968⟩,⟨(R u96 Z1650 96),Z6056,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2477 112),Z6909,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3666,(R Z7533 u116 116),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,(R Z7584 u119 119),(R u65 Z25 65)⟩,⟨Z1005,Z5156,Z1005,Z1005⟩,⟨(R (R Z1791 u33 33) u51 51),Z6136,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u113 Z2617 113),Z6951,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z261,Z4042,(R Z7806 u116 116),Z261⟩,⟨Z1186,Z5417,Z1186,Z1186⟩,⟨Z1994,(R Z6428 u116 116),Z1994,Z1994⟩,⟨Z3018,Z7098,Z3018,Z3018⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z4326,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨Z1360,Z5702,Z1360,Z1360⟩,⟨(R u122 (R u98 Z2182 98) 122),Z6724,(R u122 (R u98 Z2182 98) 122),(R u122 (R u98 Z2182 98) 122)⟩,⟨Z3256,Z7216,Z3256,Z3256⟩⟩,⟨⟨(R (R Z745 u11 11) u13 13),Z4678,(R (R Z745 u11 11) u13 13),(R (R Z745 u11 11) u13 13)⟩,⟨(R u32 Z1535 32),Z5851,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2362 48),Z6828,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3505,(R (R Z7363 u11 11) u75 75),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,Z7642,(R u1 Z100 1)⟩,⟨Z1045,Z5309,Z1045,Z1045⟩,⟨(R Z1844 u34 34),Z6200,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u113 Z2725 113),Z6985,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z295 u66 66),Z4106,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1218 32),Z5538,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2032 48),(R Z6472 u116 116),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3049,Z7121,Z3049,Z3049⟩⟩,⟨⟨Z501,Z4414,Z501,Z501⟩,⟨Z1413,Z5738,Z1413,Z1413⟩,⟨(R Z2239 u75 75),Z6746,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3320,(R Z7261 u119 119),Z3320,Z3320⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4750,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1578 32),Z5872,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2407 48),Z6861,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3559,(R (R (R Z7387 u11 11) u75 75) u116 116),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z173,Z3870,Z7698,Z173⟩,⟨Z1095,Z5362,Z1095,Z1095⟩,⟨Z1899,(R (R Z6260 u11 11) u75 75),Z1899,Z1899⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7032 u119 119),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z334,Z4194,Z334,Z334⟩,⟨Z1260,Z5574,Z1260,Z1260⟩,⟨(R u112 Z2073 112),(R Z6588 u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3121,(R Z7152 u116 116),Z3121,Z3121⟩⟩,⟨⟨(R Z616 u75 75),Z4482,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1451 96),Z5767,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2274 112),(R (R Z6767 u11 11) u75 75),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3375,(R (R Z7311 u11 11) u75 75),Z3375,Z3375⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4860,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R u32 Z1628 32),(R Z6014 u119 119),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2457 48),Z6893,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3644,(R Z7506 u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3974,Z7769,(R u1 Z200 1)⟩,⟨(R u118 Z1141 118),Z5393,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u98 Z1957 98),Z6352,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u113 Z2939 113),(R (R Z7060 u11 11) u75 75),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z377,Z4258,Z377,Z377⟩,⟨Z1315,Z5662,Z1315,Z1315⟩,⟨(R Z2135 u97 97),(R (R Z6658 u116 116) u119 119),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R Z3181 u58 58),(R (R Z7181 u11 11) u75 75),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨(R u77 Z665 77),Z4574,(R u77 Z665 77),(R u77 Z665 77)⟩,⟨(R u77 Z1508 77),Z5816,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨Z2333,(R Z6802 u119 119),Z2333,Z2333⟩,⟨Z3451,(R (R Z7332 u11 11) u75 75),Z3451,Z3451⟩⟩,⟨⟨Z972,Z5028,Z972,Z972⟩,⟨(R u96 Z1654 96),Z6072,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2481 112),Z6915,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3677,(R Z7542 u119 119),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3762,(R Z7612 u116 116),(R u65 Z31 65)⟩,⟨Z1017,Z5189,Z1017,Z1017⟩,⟨Z1799,(R Z6146 u116 116),Z1799,Z1799⟩,⟨(R u50 Z2641 50),Z6960,(R u50 Z2641 50),(R u50 Z2641 50)⟩⟩,⟨⟨Z268,Z4058,Z7817,Z268⟩,⟨(R Z1196 u119 119),Z5487,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨Z2010,Z6444,Z2010,Z2010⟩,⟨Z3031,(R Z7103 u119 119),Z3031,Z3031⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z4354,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨Z1390,Z5707,Z1390,Z1390⟩,⟨Z2201,Z6730,Z2201,Z2201⟩,⟨(R Z3262 u119 119),Z7225,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R Z749 u11 11),Z4694,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1549 96),Z5857,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2378 112),(R Z6833 u116 116),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3515,(R (R Z7369 u11 11) u75 75),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,Z7660,(R u65 Z117 65)⟩,⟨(R (R Z1065 u17 17) u53 53),Z5330,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨Z1851,(R Z6220 u119 119),Z1851,Z1851⟩,⟨(R u118 Z2775 118),Z7002,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z300,Z4122,Z300,Z300⟩,⟨(R u96 Z1232 96),Z5545,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2044 48),Z6492,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3074 u58 58),Z7127,(R Z3074 u58 58),(R Z3074 u58 58)⟩⟩,⟨⟨(R Z509 u66 66),Z4430,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u32 Z1420 32),Z5742,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2243 48),Z6751,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3326,Z7270,Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4778,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u32 Z1582 32),Z5956,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2411 48),Z6868,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3569,Z7489,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z177,Z3875,Z7704,Z177⟩,⟨Z1116,Z5370,Z1116,Z1116⟩,⟨(R Z1919 u97 97),(R (R Z6266 u11 11) u75 75),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2865,Z7042,Z2865,Z2865⟩⟩,⟨⟨Z343,Z4210,Z343,Z343⟩,⟨(R (R Z1280 u17 17) u57 57),Z5581,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨Z2083,Z6604,Z2083,Z2083⟩,⟨Z3135,(R (R Z7159 u116 116) u119 119),Z3135,Z3135⟩⟩,⟨⟨(R u77 Z648 77),Z4498,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u96 Z1458 96),Z5778,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2281 112),(R (R Z6772 u11 11) u75 75),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3388,(R (R (R Z7316 u11 11) u75 75) u119 119),Z3388,Z3388⟩⟩,⟨⟨Z941,Z4882,Z941,Z941⟩,⟨(R u32 Z1642 32),Z6030,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2461 48),Z6899,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3651,Z7513,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3994,Z7775,(R u1 Z213 1)⟩,⟨Z1152,Z5402,Z1152,Z1152⟩,⟨(R u98 Z1963 98),(R Z6380 u116 116),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u122 Z2985 122),(R (R Z7066 u11 11) u75 75),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z383,Z4274,Z383,Z383⟩,⟨Z1336,Z5679,Z1336,Z1336⟩,⟨(R Z2159 u58 58),(R Z6696 u119 119),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u122 Z3191 122),(R (R Z7187 u11 11) u75 75),(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨(R u77 Z669 77),Z4590,(R u77 Z669 77),(R u77 Z669 77)⟩,⟨(R u77 Z1512 77),Z5826,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u77 Z2337 77),Z6809,(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3460,(R (R (R Z7337 u11 11) u75 75) u116 116),Z3460,Z3460⟩⟩,⟨⟨Z983,Z5053,Z983,Z983⟩,⟨(R u96 Z1658 96),(R Z6088 u119 119),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2485 112),(R (R Z6920 u11 11) u75 75),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3704,(R (R Z7553 u116 116) u119 119),Z3704,Z3704⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3713,Z7567,(R u1 Z4 1)⟩,⟨Z989,Z5101,Z989,Z989⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z6115,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2515 113),(R (R (R Z6926 u11 11) u75 75) u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u77 (R u65 Z231 65) 77),Z4014,(R Z7786 u116 116),(R u77 (R u65 Z231 65) 77)⟩,⟨Z1164,Z5410,Z1164,Z1164⟩,⟨Z1977,Z6402,Z1977,Z1977⟩,⟨(R u122 (R Z2996 u114 114) 122),Z7086,(R u122 (R Z2996 u114 114) 122),(R u122 (R Z2996 u114 114) 122)⟩⟩,⟨⟨Z403,Z4294,Z403,Z403⟩,⟨(R u122 Z1343 122),Z5694,(R u122 Z1343 122),(R u122 Z1343 122)⟩,⟨(R u98 Z2171 98),(R (R Z6715 u11 11) u75 75),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3232,Z7207,Z3232,Z3232⟩⟩,⟨⟨Z697,Z4630,Z697,Z697⟩,⟨(R u32 Z1522 32),Z5832,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2342,Z6818,Z2342,Z2342⟩,⟨Z3467,(R (R Z7345 u11 11) u75 75),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R Z7628 u119 119),(R u1 Z40 1)⟩,⟨(R Z1037 u116 116),Z5214,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R Z1813 u97 97),Z6164,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2646,Z6974,Z2646,Z2646⟩⟩,⟨⟨Z281,Z4078,(R (R Z7838 u116 116) u119 119),Z281⟩,⟨Z1201,Z5521,Z1201,Z1201⟩,⟨(R Z2024 u119 119),Z6460,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3041,Z7111,Z3041,Z3041⟩⟩,⟨⟨Z473,Z4386,Z473,Z473⟩,⟨Z1404,Z5721,Z1404,Z1404⟩,⟨Z2226,Z6736,Z2226,Z2226⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7239,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4718,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1560 96),Z5865,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2389 112),Z6849,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3524,(R (R Z7376 u11 11) u75 75),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z141,Z3861,(R Z7669 u119 119),Z141⟩,⟨Z1076,Z5337,Z1076,Z1076⟩,⟨Z1871,(R (R Z6244 u11 11) u75 75),Z1871,Z1871⟩,⟨(R u118 (R Z2783 u114 114) 118),(R Z7012 u119 119),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨Z322,Z4142,Z322,Z322⟩,⟨(R u96 Z1242 96),Z5560,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2058 112),(R Z6520 u119 119),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u122 Z3082 122),Z7143,(R u122 Z3082 122),(R u122 Z3082 122)⟩⟩,⟨⟨Z591,Z4450,Z591,Z591⟩,⟨(R u32 Z1431 32),Z5748,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2254 48),Z6757,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3335,(R (R Z7279 u116 116) u119 119),Z3335,Z3335⟩⟩,⟨⟨(R u50 Z898 50),Z4817,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u96 Z1603 96),Z5982,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2432 112),(R Z6880 u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3614,(R Z7495 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3880,Z7711,(R Z188 u66 66)⟩,⟨(R u118 Z1128 118),Z5377,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1928,(R (R (R Z6278 u11 11) u75 75) u119 119),Z1928,Z1928⟩,⟨(R u122 (R u113 Z2927 113) 122),Z7051,(R u122 (R u113 Z2927 113) 122),(R u122 (R u113 Z2927 113) 122)⟩⟩,⟨⟨Z349,Z4230,Z349,Z349⟩,⟨Z1302,Z5604,Z1302,Z1302⟩,⟨Z2110,Z6628,Z2110,Z2110⟩,⟨Z3153,Z7172,Z3153,Z3153⟩⟩,⟨⟨(R u77 Z654 77),Z4522,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R Z1489 u13 13),Z5786,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2295,Z6793,Z2295,Z2295⟩,⟨Z3397,(R (R Z7323 u11 11) u75 75),Z3397,Z3397⟩⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z4923,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u96 Z1647 96),Z6050,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2474 112),Z6905,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3661,Z7521,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3738,Z7579,(R u1 Z12 1)⟩,⟨Z993,Z5144,Z993,Z993⟩,⟨(R (R Z1786 u33 33) u51 51),Z6124,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u50 (R u49 Z2526 49) 50),Z6947,(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩⟩,⟨⟨(R u77 (R u65 Z238 65) 77),Z4030,(R Z7799 u119 119),(R u77 (R u65 Z238 65) 77)⟩,⟨Z1177,Z5414,Z1177,Z1177⟩,⟨Z1990,Z6418,Z1990,Z1990⟩,⟨Z3005,Z7093,Z3005,Z3005⟩⟩,⟨⟨(R u1 Z414 1),Z4310,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u122 Z1351 122),Z5699,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u122 Z2178 122),Z6720,(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨Z3249,Z7213,Z3249,Z3249⟩⟩,⟨⟨(R u77 Z706 77),Z4646,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u32 Z1532 32),Z5837,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2359 48),(R Z6823 u116 116),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3500,(R (R Z7351 u11 11) u75 75),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3827,(R Z7637 u116 116),(R u1 Z89 1)⟩,⟨(R Z1041 u116 116),Z5234,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1818,(R (R Z6171 u11 11) u75 75),Z1818,Z1818⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6981,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z289,Z4094,Z289,Z289⟩,⟨(R u32 Z1210 32),Z5529,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2028 u119 119),Z6468,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3046,Z7117,Z3046,Z3046⟩⟩,⟨⟨Z491,Z4402,Z491,Z491⟩,⟨(R Z1410 u75 75),Z5730,(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨Z2236,Z6741,Z2236,Z2236⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7257,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4734,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1575 32),Z5869,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2403 48),Z6856,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3553,(R (R Z7382 u11 11) u75 75),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z160,Z3866,(R Z7683 u119 119),Z160⟩,⟨Z1091,Z5357,Z1091,Z1091⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R Z6250 u11 11) u75 75),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2796,(R (R Z7023 u116 116) u119 119),Z2796,Z2796⟩⟩,⟨⟨Z330,Z4166,Z330,Z330⟩,⟨Z1250,Z5564,Z1250,Z1250⟩,⟨(R u112 Z2067 112),Z6572,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3108,(R Z7148 u119 119),Z3108,Z3108⟩⟩,⟨⟨(R Z612 u75 75),Z4470,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u96 Z1445 96),Z5752,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2261 48),Z6763,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3351,(R (R Z7307 u11 11) u75 75),Z3351,Z3351⟩⟩,⟨⟨(R u50 Z903 50),Z4825,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u96 Z1607 96),Z6001,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2436 112),Z6887,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3618,Z7501,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3884,(R Z7721 u116 116),(R Z193 u66 66)⟩,⟨(R u118 Z1137 118),Z5381,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u118 Z1953 118),(R (R Z6288 u11 11) u75 75),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u113 Z2934 113),(R (R Z7056 u11 11) u75 75),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z353,Z4246,Z353,Z353⟩,⟨Z1307,Z5658,Z1307,Z1307⟩,⟨(R Z2131 u97 97),(R Z6640 u119 119),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3157,(R (R Z7177 u11 11) u75 75),Z3157,Z3157⟩⟩,⟨⟨(R u77 Z660 77),Z4550,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u77 Z1502 77),Z5801,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R Z2319 u13 13),Z6798,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3436,(R (R (R Z7328 u11 11) u75 75) u119 119),Z3436,Z3436⟩⟩,⟨⟨Z969,Z4971,Z969,Z969⟩,⟨(R u96 Z1651 96),Z6060,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2478 112),Z6910,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3668,(R Z7535 u119 119),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3759,Z7598,(R u65 Z26 65)⟩,⟨Z1010,Z5164,Z1010,Z1010⟩,⟨Z1796,Z6138,Z1796,Z1796⟩,⟨(R (R Z2626 u116 116) u119 119),(R Z6955 u119 119),(R (R Z2626 u116 116) u119 119),(R (R Z2626 u116 116) u119 119)⟩⟩,⟨⟨Z262,Z4046,(R Z7807 u116 116),Z262⟩,⟨Z1188,Z5460,Z1188,Z1188⟩,⟨Z1996,(R Z6433 u119 119),Z1996,Z1996⟩,⟨(R (R Z3023 u51 51) u57 57),Z7099,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u65 Z440 65),Z4330,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1362,Z5703,Z1362,Z1362⟩,⟨Z2189,(R Z6725 u116 116),Z2189,Z2189⟩,⟨(R Z3258 u119 119),Z7220,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R (R Z746 u11 11) u13 13),Z4682,(R (R Z746 u11 11) u13 13),(R (R Z746 u11 11) u13 13)⟩,⟨(R u96 Z1546 96),Z5852,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2364 48),Z6830,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3506,(R (R (R Z7364 u11 11) u75 75) u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3831,Z7652,(R u1 Z101 1)⟩,⟨Z1050,Z5311,Z1050,Z1050⟩,⟨(R u98 Z1845 98),Z6204,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u113 Z2726 113),(R Z6986 u116 116),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z296 u66 66),Z4110,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1219 32),Z5539,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2038 48),(R Z6478 u119 119),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3050,(R Z7122 u116 116),Z3050,Z3050⟩⟩,⟨⟨Z504,Z4418,Z504,Z504⟩,⟨(R u32 Z1414 32),Z5739,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2240 u75 75),Z6747,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3321,Z7263,Z3321,Z3321⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4767,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u32 Z1579 32),(R Z5930 u116 116),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2408 48),Z6862,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3560,(R (R (R Z7393 u11 11) u75 75) u119 119),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z174,Z3871,(R Z7699 u116 116),Z174⟩,⟨Z1096,Z5363,Z1096,Z1096⟩,⟨Z1905,(R (R Z6262 u11 11) u75 75),Z1905,Z1905⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7033 u119 119),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z335,Z4198,Z335,Z335⟩,⟨Z1266,Z5576,Z1266,Z1266⟩,⟨(R u112 Z2074 112),Z6596,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7154 u119 119),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z617,Z4486,Z617,Z617⟩,⟨(R u96 Z1452 96),Z5774,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2275 112),(R (R Z6768 u11 11) u75 75),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3378,(R (R Z7312 u11 11) u75 75),Z3378,Z3378⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4867,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R u32 Z1632 32),(R Z6016 u119 119),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2458 48),Z6894,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3645,(R Z7508 u119 119),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3982,(R Z7770 u116 116),(R u1 Z201 1)⟩,⟨Z1142,Z5394,Z1142,Z1142⟩,⟨(R u118 Z1958 118),Z6368,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u122 Z2978 122),(R (R Z7061 u11 11) u75 75),(R u122 Z2978 122),(R u122 Z2978 122)⟩⟩,⟨⟨Z378,Z4262,Z378,Z378⟩,⟨(R Z1329 u58 58),Z5668,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨Z2136,(R (R Z6660 u116 116) u119 119),Z2136,Z2136⟩,⟨(R Z3182 u54 54),(R (R (R Z7182 u11 11) u75 75) u116 116),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u77 Z666 77),Z4578,(R u77 Z666 77),(R u77 Z666 77)⟩,⟨(R u77 Z1509 77),Z5823,(R u77 Z1509 77),(R u77 Z1509 77)⟩,⟨(R u77 Z2334 77),Z6804,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3452,(R (R Z7334 u11 11) u75 75),Z3452,Z3452⟩⟩,⟨⟨Z979,Z5035,Z979,Z979⟩,⟨(R u96 Z1655 96),Z6076,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2482 112),Z6916,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3699,Z7545,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3763,(R Z7614 u119 119),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1018,Z5191,Z1018,Z1018⟩,⟨Z1801,(R Z6148 u116 116),Z1801,Z1801⟩,⟨(R u50 Z2642 50),Z6964,(R u50 Z2642 50),(R u50 Z2642 50)⟩⟩,⟨⟨Z270,Z4062,(R (R Z7819 u116 116) u119 119),Z270⟩,⟨(R Z1197 u119 119),Z5493,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨Z2014,Z6448,Z2014,Z2014⟩,⟨Z3032,Z7105,Z3032,Z3032⟩⟩,⟨⟨(R u65 Z452 65),Z4370,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1395,Z5712,Z1395,Z1395⟩,⟨Z2203,Z6731,Z2203,Z2203⟩,⟨Z3264,Z7227,Z3264,Z3264⟩⟩,⟨⟨(R u77 Z764 77),Z4698,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u96 Z1556 96),Z5859,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2385 112),(R Z6835 u119 119),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3517,(R (R Z7370 u11 11) u75 75),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3855,(R Z7661 u116 116),(R u65 Z118 65)⟩,⟨(R (R Z1067 u17 17) u53 53),Z5332,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z1853,Z6232,Z1853,Z1853⟩,⟨(R u118 Z2776 118),(R Z7003 u116 116),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z308,Z4126,Z308,Z308⟩,⟨(R u96 Z1235 96),Z5547,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2045 48),Z6500,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3075 u58 58),Z7137,(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨(R Z510 u66 66),Z4434,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u32 Z1424 32),Z5743,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2247 48),Z6752,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3327,Z7271,Z3327,Z3327⟩⟩,⟨⟨Z883,Z4798,Z883,Z883⟩,⟨(R u96 Z1599 96),Z5958,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2428 112),(R (R Z6870 u116 116) u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3589,Z7490,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z184,Z3876,Z7705,Z184⟩,⟨(R Z1120 u54 54),Z5371,(R Z1120 u54 54),(R Z1120 u54 54)⟩,⟨(R Z1920 u97 97),(R (R Z6267 u11 11) u75 75),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R Z2866 u54 54),Z7045,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z344,Z4214,Z344,Z344⟩,⟨Z1281,Z5582,Z1281,Z1281⟩,⟨Z2084,(R Z6606 u116 116),Z2084,Z2084⟩,⟨Z3140,(R Z7161 u116 116),Z3140,Z3140⟩⟩,⟨⟨(R u77 Z650 77),Z4502,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨Z1466,Z5779,Z1466,Z1466⟩,⟨(R u112 Z2285 112),(R (R (R Z6773 u11 11) u75 75) u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3392,(R (R Z7318 u11 11) u75 75),Z3392,Z3392⟩⟩,⟨⟨Z942,Z4900,Z942,Z942⟩,⟨(R u96 Z1643 96),Z6035,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2465 48),Z6900,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3653,Z7514,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3998,(R Z7776 u116 116),(R u65 Z221 65)⟩,⟨Z1159,Z5404,Z1159,Z1159⟩,⟨(R u118 Z1966 118),(R Z6388 u119 119),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u122 Z2988 122),(R (R Z7067 u11 11) u75 75),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z385,Z4278,Z385,Z385⟩,⟨(R u122 Z1337 122),Z5681,(R u122 Z1337 122),(R u122 Z1337 122)⟩,⟨(R (R Z2162 u34 34) u58 58),(R Z6700 u119 119),(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,⟨(R u118 Z3193 118),Z7202,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R u77 Z670 77),Z4598,(R u77 Z670 77),(R u77 Z670 77)⟩,⟨Z1514,Z5827,Z1514,Z1514⟩,⟨Z2338,Z6811,Z2338,Z2338⟩,⟨Z3462,(R (R (R Z7339 u11 11) u75 75) u119 119),Z3462,Z3462⟩⟩,⟨⟨Z984,Z5055,Z984,Z984⟩,⟨(R u98 Z1749 98),Z6096,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2487 112),(R (R Z6921 u11 11) u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3706,(R Z7555 u116 116),Z3706,Z3706⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,Z7570,(R u1 Z5 1)⟩,⟨Z990,Z5107,Z990,Z990⟩,⟨Z1765,Z6118,Z1765,Z1765⟩,⟨(R u113 Z2517 113),(R (R (R Z6928 u11 11) u75 75) u119 119),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4018,(R Z7792 u119 119),(R u65 Z232 65)⟩,⟨Z1165,Z5411,Z1165,Z1165⟩,⟨Z1978,Z6404,Z1978,Z1978⟩,⟨(R u122 (R Z2997 u114 114) 122),Z7087,(R u122 (R Z2997 u114 114) 122),(R u122 (R Z2997 u114 114) 122)⟩⟩,⟨⟨Z404,Z4298,Z404,Z404⟩,⟨Z1347,Z5695,Z1347,Z1347⟩,⟨(R u122 Z2172 122),Z6717,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨Z3234,Z7208,Z3234,Z3234⟩⟩,⟨⟨(R u77 Z702 77),Z4634,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u32 Z1523 32),Z5833,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2349 48),Z6820,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3488,(R (R Z7346 u11 11) u75 75),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3824,Z7634,(R u1 Z41 1)⟩,⟨(R Z1038 u116 116),Z5225,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R Z1814 u97 97),Z6168,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2647,Z6975,Z2647,Z2647⟩⟩,⟨⟨Z282,Z4082,(R (R Z7839 u116 116) u119 119),Z282⟩,⟨(R u32 Z1203 32),Z5524,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2025,Z6462,Z2025,Z2025⟩,⟨Z3043,(R Z7112 u116 116),Z3043,Z3043⟩⟩,⟨⟨Z475,Z4390,Z475,Z475⟩,⟨(R Z1407 u75 75),Z5724,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨Z2227,Z6737,Z2227,Z2227⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7240,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4722,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1561 96),Z5866,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2390 112),(R Z6850 u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3525,(R (R (R Z7377 u11 11) u75 75) u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z153,Z3862,(R (R Z7674 u116 116) u119 119),Z153⟩,⟨Z1077,Z5338,Z1077,Z1077⟩,⟨Z1873,(R (R Z6245 u11 11) u75 75),Z1873,Z1873⟩,⟨(R u118 (R Z2785 u114 114) 118),(R Z7016 u116 116),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨Z323,Z4154,Z323,Z323⟩,⟨(R u96 Z1244 96),Z5561,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2061 112),Z6528,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u122 Z3094 122),Z7144,(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨Z605,Z4454,Z605,Z605⟩,⟨(R u32 Z1432 32),Z5749,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2255 48),(R Z6758 u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3337,(R Z7281 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u50 Z899 50),Z4818,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u96 Z1604 96),Z5996,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2433 112),Z6883,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3615,(R Z7497 u119 119),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3881,(R Z7712 u116 116),(R Z189 u66 66)⟩,⟨(R u118 Z1130 118),Z5378,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1933,(R (R (R Z6280 u11 11) u75 75) u119 119),Z1933,Z1933⟩,⟨(R u122 (R u113 Z2928 113) 122),Z7052,(R u122 (R u113 Z2928 113) 122),(R u122 (R u113 Z2928 113) 122)⟩⟩,⟨⟨Z350,Z4234,Z350,Z350⟩,⟨Z1304,Z5631,Z1304,Z1304⟩,⟨Z2113,(R Z6629 u116 116),Z2113,Z2113⟩,⟨Z3154,(R (R Z7174 u11 11) u75 75),Z3154,Z3154⟩⟩,⟨⟨(R u77 Z656 77),Z4530,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R Z1490 u13 13),Z5787,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨Z2303,Z6794,Z2303,Z2303⟩,⟨Z3432,(R (R Z7324 u11 11) u75 75),Z3432,Z3432⟩⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z4929,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u96 Z1648 96),Z6052,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2475 112),Z6906,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3663,Z7531,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3741,Z7581,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z999,Z5147,Z999,Z999⟩,⟨(R (R Z1788 u33 33) u51 51),Z6128,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u113 Z2615 113),Z6948,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4034,Z7802,(R u65 Z239 65)⟩,⟨Z1180,Z5415,Z1180,Z1180⟩,⟨Z1992,Z6420,Z1992,Z1992⟩,⟨Z3006,Z7094,Z3006,Z3006⟩⟩,⟨⟨(R u1 Z415 1),Z4314,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u122 Z1353 122),Z5700,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u122 (R u98 Z2179 98) 122),Z6722,(R u122 (R u98 Z2179 98) 122),(R u122 (R u98 Z2179 98) 122)⟩,⟨Z3250,Z7214,Z3250,Z3250⟩⟩,⟨⟨Z723,Z4650,Z723,Z723⟩,⟨(R u32 Z1533 32),Z5842,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2360 48),(R Z6825 u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3501,(R (R Z7352 u11 11) u75 75),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3828,(R Z7639 u119 119),(R u1 Z91 1)⟩,⟨Z1042,Z5264,Z1042,Z1042⟩,⟨Z1828,(R (R Z6172 u11 11) u75 75),Z1828,Z1828⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6983,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z293,Z4098,Z293,Z293⟩,⟨(R u32 Z1212 32),Z5534,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2029 u119 119),(R Z6470 u116 116),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z3047,Z7119,Z3047,Z3047⟩⟩,⟨⟨Z497,Z4406,Z497,Z497⟩,⟨(R Z1411 u75 75),Z5731,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R Z2237 u75 75),(R Z6742 u116 116),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3317,Z7258,Z3317,Z3317⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4737,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1576 32),Z5870,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2405 48),(R Z6857 u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3555,(R (R (R (R Z7384 u11 11) u75 75) u116 116) u119 119),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z161,Z3868,Z7687,Z161⟩,⟨Z1093,Z5359,Z1093,Z1093⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R Z6252 u11 11) u75 75),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2797,(R Z7025 u116 116),Z2797,Z2797⟩⟩,⟨⟨Z332,Z4186,Z332,Z332⟩,⟨Z1254,Z5565,Z1254,Z1254⟩,⟨(R u112 Z2070 112),(R Z6580 u116 116),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3109,Z7150,Z3109,Z3109⟩⟩,⟨⟨(R Z613 u75 75),Z4474,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R u96 Z1446 96),Z5764,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2269 112),(R (R Z6765 u11 11) u75 75),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3352,(R (R Z7308 u11 11) u75 75),Z3352,Z3352⟩⟩,⟨⟨(R Z904 u17 17),Z4848,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u96 Z1608 96),Z6003,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2437 112),Z6889,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3619,Z7503,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z194,Z3885,(R Z7722 u116 116),Z194⟩,⟨(R u118 Z1139 118),Z5389,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u98 Z1955 98),(R (R Z6290 u11 11) u75 75),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u113 Z2936 113),(R (R Z7057 u11 11) u75 75),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z354,Z4250,Z354,Z354⟩,⟨Z1309,Z5659,Z1309,Z1309⟩,⟨(R Z2133 u97 97),Z6648,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3158,(R (R Z7179 u11 11) u75 75),Z3158,Z3158⟩⟩,⟨⟨(R u77 Z663 77),Z4558,(R u77 Z663 77),(R u77 Z663 77)⟩,⟨Z1503,Z5813,Z1503,Z1503⟩,⟨Z2327,Z6799,Z2327,Z2327⟩,⟨Z3437,(R (R Z7330 u11 11) u75 75),Z3437,Z3437⟩⟩,⟨⟨Z970,Z5001,Z970,Z970⟩,⟨(R u96 Z1652 96),Z6066,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2479 112),(R Z6911 u116 116),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3670,Z7538,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3760,(R Z7599 u116 116),(R u65 Z28 65)⟩,⟨Z1015,Z5171,Z1015,Z1015⟩,⟨Z1797,Z6140,Z1797,Z1797⟩,⟨(R u50 Z2639 50),Z6958,(R u50 Z2639 50),(R u50 Z2639 50)⟩⟩,⟨⟨Z263,Z4050,(R Z7813 u119 119),Z263⟩,⟨Z1191,Z5472,Z1191,Z1191⟩,⟨Z2004,(R Z6434 u119 119),Z2004,Z2004⟩,⟨(R (R Z3025 u51 51) u57 57),Z7100,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u65 Z441 65),Z4342,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1371,Z5704,Z1371,Z1371⟩,⟨Z2191,(R Z6727 u119 119),Z2191,Z2191⟩,⟨Z3260,(R Z7221 u116 116),Z3260,Z3260⟩⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z4686,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨(R u96 Z1547 96),Z5855,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2375 112),Z6831,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3509,(R (R (R Z7366 u11 11) u75 75) u119 119),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3832,(R Z7654 u116 116),(R u1 Z104 1)⟩,⟨Z1056,Z5312,Z1056,Z1056⟩,⟨(R u98 Z1846 98),Z6208,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u118 Z2770 118),(R Z6988 u119 119),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R Z298 u66 66),Z4114,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1221 32),Z5541,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2039 48),(R Z6480 u119 119),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3051,(R Z7124 u119 119),Z3051,Z3051⟩⟩,⟨⟨(R Z506 u66 66),Z4422,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u32 Z1418 32),Z5740,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2241 u75 75),(R (R Z6748 u11 11) u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3323,Z7265,Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4768,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u32 Z1580 32),(R Z5938 u119 119),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2409 48),(R Z6863 u116 116),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3561,(R (R (R Z7394 u11 11) u75 75) u119 119),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z175,Z3873,(R Z7701 u119 119),Z175⟩,⟨Z1100,Z5368,Z1100,Z1100⟩,⟨Z1911,(R (R Z6264 u11 11) u75 75),Z1911,Z1911⟩,⟨Z2840,(R (R Z7037 u11 11) u75 75),Z2840,Z2840⟩⟩,⟨⟨Z341,Z4202,Z341,Z341⟩,⟨(R (R Z1278 u17 17) u57 57),Z5579,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R u112 Z2076 112),Z6600,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7156,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u77 Z645 77),Z4490,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u96 Z1456 96),Z5775,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2279 112),(R (R Z6770 u11 11) u75 75),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3384,(R (R Z7313 u11 11) u75 75),Z3384,Z3384⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4875,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R u32 Z1634 32),Z6024,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2459 48),(R Z6895 u116 116),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3647,Z7510,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3986,(R Z7772 u119 119),(R u1 Z206 1)⟩,⟨Z1148,Z5395,Z1148,Z1148⟩,⟨(R u118 Z1960 118),Z6372,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u122 Z2982 122),(R (R (R Z7062 u11 11) u75 75) u116 116),(R u122 Z2982 122),(R u122 Z2982 122)⟩⟩,⟨⟨Z379,Z4266,Z379,Z379⟩,⟨(R Z1333 u58 58),Z5669,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R (R Z2157 u34 34) u58 58),(R Z6668 u116 116),(R (R Z2157 u34 34) u58 58),(R (R Z2157 u34 34) u58 58)⟩,⟨(R (R Z3184 u54 54) u58 58),(R (R (R Z7184 u11 11) u75 75) u119 119),(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨(R u77 Z667 77),Z4582,(R u77 Z667 77),(R u77 Z667 77)⟩,⟨Z1510,Z5824,Z1510,Z1510⟩,⟨Z2335,Z6805,Z2335,Z2335⟩,⟨Z3454,(R (R Z7335 u11 11) u75 75),Z3454,Z3454⟩⟩,⟨⟨Z980,Z5041,Z980,Z980⟩,⟨(R u96 Z1656 96),(R Z6080 u116 116),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2483 112),(R (R Z6918 u11 11) u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3701,(R Z7548 u119 119),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3764,Z7616,(R u1 Z36 1)⟩,⟨Z1023,Z5192,Z1023,Z1023⟩,⟨Z1808,(R Z6153 u119 119),Z1808,Z1808⟩,⟨(R u50 Z2643 50),(R Z6965 u116 116),(R u50 Z2643 50),(R u50 Z2643 50)⟩⟩,⟨⟨Z275,Z4066,(R Z7821 u116 116),Z275⟩,⟨(R Z1198 u119 119),Z5498,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨Z2016,Z6450,Z2016,Z2016⟩,⟨Z3033,Z7107,Z3033,Z3033⟩⟩,⟨⟨Z459,Z4374,Z459,Z459⟩,⟨Z1397,Z5713,Z1397,Z1397⟩,⟨(R Z2212 u11 11),(R (R Z6732 u11 11) u75 75),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7230,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u77 Z765 77),Z4702,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u96 Z1557 96),Z5861,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2386 112),Z6837,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3519,(R (R (R Z7371 u11 11) u75 75) u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3858,(R Z7663 u119 119),(R u65 Z126 65)⟩,⟨(R (R Z1068 u17 17) u53 53),Z5334,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R u98 Z1857 98),(R (R Z6238 u11 11) u75 75),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u118 Z2780 118),Z7008,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z309,Z4130,Z309,Z309⟩,⟨(R u96 Z1236 96),Z5548,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2047 48),Z6504,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3077,Z7138,Z3077,Z3077⟩⟩,⟨⟨Z565,Z4438,Z565,Z565⟩,⟨(R u32 Z1425 32),Z5744,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2248 48),Z6753,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3328,(R Z7272 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z894,Z4808,Z894,Z894⟩,⟨(R u96 Z1600 96),Z5960,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2429 112),(R Z6872 u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3591,Z7492,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z185,Z3877,(R Z7706 u116 116),Z185⟩,⟨(R Z1121 u54 54),Z5372,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R Z1922 u97 97),(R (R Z6268 u11 11) u75 75),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R (R Z2891 u116 116) u119 119),Z7046,(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩⟩,⟨⟨Z346,Z4218,Z346,Z346⟩,⟨Z1284,Z5583,Z1284,Z1284⟩,⟨(R (R Z2107 u33 33) u57 57),(R Z6608 u116 116),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z3141,(R Z7162 u116 116),Z3141,Z3141⟩⟩,⟨⟨(R u77 Z651 77),Z4506,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨Z1471,Z5780,Z1471,Z1471⟩,⟨(R u112 Z2286 112),(R (R (R Z6775 u11 11) u75 75) u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3393,(R (R Z7319 u11 11) u75 75),Z3393,Z3393⟩⟩,⟨⟨Z944,Z4902,Z944,Z944⟩,⟨(R u96 Z1644 96),(R (R Z6038 u11 11) u75 75),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2471 48),(R (R Z6901 u11 11) u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3654,Z7515,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z4002,Z7780,(R u77 (R u65 Z225 65) 77)⟩,⟨Z1160,Z5406,Z1160,Z1160⟩,⟨(R u118 (R u98 Z1967 98) 118),Z6396,(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨(R u122 Z2991 122),Z7082,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z386,Z4282,Z386,Z386⟩,⟨(R u122 Z1340 122),Z5683,(R u122 Z1340 122),(R u122 Z1340 122)⟩,⟨(R u98 Z2164 98),Z6712,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u122 (R u118 Z3201 118) 122),Z7203,(R u122 (R u118 Z3201 118) 122),(R u122 (R u118 Z3201 118) 122)⟩⟩,⟨⟨Z671,Z4602,Z671,Z671⟩,⟨Z1519,Z5828,Z1519,Z1519⟩,⟨(R u77 Z2339 77),(R Z6812 u116 116),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3463,(R (R Z7341 u11 11) u75 75),Z3463,Z3463⟩⟩,⟨⟨Z985,Z5056,Z985,Z985⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z6100,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u113 Z2511 113),(R (R Z6923 u11 11) u75 75),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3707,(R Z7556 u116 116),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3733,Z7571,(R u1 Z8 1)⟩,⟨Z991,Z5114,Z991,Z991⟩,⟨Z1770,Z6120,Z1770,Z1770⟩,⟨(R u113 Z2519 113),(R (R Z6930 u11 11) u75 75),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4022,(R Z7793 u119 119),(R u65 Z233 65)⟩,⟨Z1167,Z5412,Z1167,Z1167⟩,⟨Z1988,Z6408,Z1988,Z1988⟩,⟨(R u122 (R Z2998 u114 114) 122),(R Z7089 u116 116),(R u122 (R Z2998 u114 114) 122),(R u122 (R Z2998 u114 114) 122)⟩⟩,⟨⟨Z405,Z4302,Z405,Z405⟩,⟨(R u122 Z1348 122),Z5696,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u122 (R u98 Z2176 98) 122),Z6718,(R u122 (R u98 Z2176 98) 122),(R u122 (R u98 Z2176 98) 122)⟩,⟨Z3235,(R Z7209 u116 116),Z3235,Z3235⟩⟩,⟨⟨(R u77 Z703 77),Z4638,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R u32 Z1530 32),Z5834,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2350 48),Z6821,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3495,(R (R (R Z7347 u11 11) u75 75) u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3825,Z7635,(R u1 Z43 1)⟩,⟨(R Z1039 u116 116),Z5229,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R Z1815 u97 97),(R (R Z6169 u11 11) u75 75),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2648,(R Z6976 u116 116),Z2648,Z2648⟩⟩,⟨⟨Z287,Z4086,(R Z7842 u116 116),Z287⟩,⟨(R u32 Z1206 32),Z5526,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2026 u119 119),Z6464,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z3044,(R Z7114 u119 119),Z3044,Z3044⟩⟩,⟨⟨Z478,Z4394,Z478,Z478⟩,⟨Z1408,Z5727,Z1408,Z1408⟩,⟨Z2229,Z6739,Z2229,Z2229⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7242 u116 116),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4726,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1572,Z5867,Z1572,Z1572⟩,⟨Z2401,(R Z6852 u119 119),Z2401,Z2401⟩,⟨Z3528,(R (R (R Z7379 u11 11) u75 75) u119 119),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z158,Z3863,(R Z7676 u116 116),Z158⟩,⟨Z1083,Z5339,Z1083,Z1083⟩,⟨Z1886,(R (R Z6246 u11 11) u75 75),Z1886,Z1886⟩,⟨(R u118 (R Z2786 u114 114) 118),(R Z7018 u119 119),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z326,Z4158,Z326,Z326⟩,⟨(R u96 Z1245 96),Z5562,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2064 112),Z6532,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3103 u116 116),Z7145,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z606,Z4462,Z606,Z606⟩,⟨(R u96 Z1440 96),Z5750,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2259 48),(R Z6760 u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3339,(R Z7282 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u50 Z901 50),Z4820,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u96 Z1605 96),Z5998,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2434 112),Z6884,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3616,Z7499,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3882,(R Z7714 u119 119),(R Z190 u66 66)⟩,⟨(R u118 Z1131 118),Z5379,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R (R Z1950 u34 34) u54 54),(R (R Z6285 u11 11) u75 75),(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u113 Z2930 113),(R (R Z7054 u11 11) u75 75),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z351,Z4238,Z351,Z351⟩,⟨Z1305,Z5649,Z1305,Z1305⟩,⟨Z2121,(R Z6631 u116 116),Z2121,Z2121⟩,⟨Z3155,(R (R Z7175 u11 11) u75 75),Z3155,Z3155⟩⟩,⟨⟨(R u77 Z658 77),Z4538,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨Z1497,Z5788,Z1497,Z1497⟩,⟨Z2312,Z6795,Z2312,Z2312⟩,⟨Z3433,(R (R Z7325 u11 11) u75 75),Z3433,Z3433⟩⟩,⟨⟨Z967,Z4951,Z967,Z967⟩,⟨(R u96 Z1649 96),Z6054,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2476 112),Z6908,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3665,Z7532,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,(R Z7582 u116 116),(R u65 Z24 65)⟩,⟨Z1001,Z5149,Z1001,Z1001⟩,⟨(R (R Z1789 u33 33) u51 51),Z6134,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u113 Z2616 113),Z6950,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z247,Z4038,(R (R Z7804 u116 116) u119 119),Z247⟩,⟨Z1185,Z5416,Z1185,Z1185⟩,⟨Z1993,Z6424,Z1993,Z1993⟩,⟨Z3009,Z7096,Z3009,Z3009⟩⟩,⟨⟨(R u1 Z426 1),Z4318,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1354,Z5701,Z1354,Z1354⟩,⟨(R u98 Z2180 98),Z6723,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3253,Z7215,Z3253,Z3253⟩⟩,⟨⟨Z724,Z4674,Z724,Z724⟩,⟨(R u32 Z1534 32),Z5849,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2361 48),Z6827,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3503,(R (R Z7362 u11 11) u75 75),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3829,Z7641,(R u1 Z92 1)⟩,⟨Z1044,Z5269,Z1044,Z1044⟩,⟨(R Z1840 u34 34),Z6188,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u113 Z2724 113),Z6984,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R Z294 u66 66),Z4102,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1215 32),Z5537,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2030,(R Z6471 u116 116),Z2030,Z2030⟩,⟨Z3048,Z7120,Z3048,Z3048⟩⟩,⟨⟨Z498,Z4410,Z498,Z498⟩,⟨(R Z1412 u75 75),Z5734,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R Z2238 u75 75),(R Z6744 u119 119),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3319,(R Z7259 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4743,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1577 32),Z5871,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2406 48),(R Z6859 u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3557,(R (R (R Z7386 u11 11) u75 75) u116 116),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z164,Z3869,Z7697,Z164⟩,⟨Z1094,Z5360,Z1094,Z1094⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R Z6258 u11 11) u75 75),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2807,(R Z7026 u116 116),Z2807,Z2807⟩⟩,⟨⟨Z333,Z4190,Z333,Z333⟩,⟨Z1255,Z5573,Z1255,Z1255⟩,⟨(R u112 Z2071 112),(R Z6586 u119 119),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3115,Z7151,Z3115,Z3115⟩⟩,⟨⟨(R Z614 u75 75),Z4478,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1450 96),Z5765,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2273 112),(R (R Z6766 u11 11) u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3372,(R (R Z7309 u11 11) u75 75),Z3372,Z3372⟩⟩,⟨⟨Z920,Z4855,Z920,Z920⟩,⟨Z1624,(R Z6008 u116 116),Z1624,Z1624⟩,⟨(R u48 Z2456 48),Z6890,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3620,Z7504,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3886,(R Z7728 u119 119),(R u1 Z195 1)⟩,⟨(R u118 Z1140 118),Z5391,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 (R u98 Z1956 98) 118),(R (R Z6292 u11 11) u75 75),(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,⟨(R u113 Z2937 113),(R (R Z7059 u11 11) u75 75),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z374,Z4254,Z374,Z374⟩,⟨Z1312,Z5661,Z1312,Z1312⟩,⟨(R Z2134 u97 97),Z6652,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R (R Z3179 u54 54) u58 58),(R (R Z7180 u11 11) u75 75),(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩,⟨⟨(R u77 Z664 77),Z4570,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨Z1505,Z5815,Z1505,Z1505⟩,⟨(R u77 Z2330 77),(R Z6800 u116 116),(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3439,(R (R Z7331 u11 11) u75 75),Z3439,Z3439⟩⟩,⟨⟨Z971,Z5008,Z971,Z971⟩,⟨(R u96 Z1653 96),Z6070,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2480 112),(R Z6913 u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3675,(R Z7540 u116 116),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3761,(R Z7606 u116 116),(R u65 Z29 65)⟩,⟨Z1016,Z5182,Z1016,Z1016⟩,⟨Z1798,Z6144,Z1798,Z1798⟩,⟨(R u50 Z2640 50),Z6959,(R u50 Z2640 50),(R u50 Z2640 50)⟩⟩,⟨⟨Z267,Z4054,(R Z7814 u119 119),Z267⟩,⟨Z1195,Z5484,Z1195,Z1195⟩,⟨Z2007,(R Z6436 u119 119),Z2007,Z2007⟩,⟨Z3030,(R Z7101 u116 116),Z3030,Z3030⟩⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z4346,(R u77 (R u65 Z449 65) 77),(R u77 (R u65 Z449 65) 77)⟩,⟨Z1375,Z5706,Z1375,Z1375⟩,⟨Z2200,Z6729,Z2200,Z2200⟩,⟨(R Z3261 u119 119),(R Z7223 u119 119),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R Z748 u13 13),Z4690,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u96 Z1548 96),Z5856,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2376 112),Z6832,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3510,(R (R Z7368 u11 11) u75 75),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3852,(R Z7656 u119 119),(R u65 Z115 65)⟩,⟨(R (R Z1064 u17 17) u53 53),Z5328,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u98 Z1848 98),(R Z6212 u116 116),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u118 Z2774 118),Z7001,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R Z299 u66 66),Z4118,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1229 96),Z5543,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2041 48),Z6488,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3052,Z7126,Z3052,Z3052⟩⟩,⟨⟨(R Z507 u66 66),Z4426,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u32 Z1419 32),Z5741,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2242,Z6750,Z2242,Z2242⟩,⟨Z3325,(R Z7266 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4774,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u32 Z1581 32),Z5954,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2410 48),(R Z6865 u119 119),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3566,(R (R Z7397 u11 11) u75 75),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z176,Z3874,Z7703,Z176⟩,⟨Z1101,Z5369,Z1101,Z1101⟩,⟨(R Z1918 u97 97),(R (R Z6265 u11 11) u75 75),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R Z2864 u54 54),Z7039,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z342,Z4206,Z342,Z342⟩,⟨(R (R Z1279 u17 17) u57 57),Z5580,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨Z2079,Z6602,Z2079,Z2079⟩,⟨Z3134,Z7157,Z3134,Z3134⟩⟩,⟨⟨(R u77 Z647 77),Z4494,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u96 Z1457 96),Z5777,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2280 112),(R (R Z6771 u11 11) u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3385,(R (R (R Z7314 u11 11) u75 75) u116 116),Z3385,Z3385⟩⟩,⟨⟨Z936,Z4877,Z936,Z936⟩,⟨(R u32 Z1636 32),Z6028,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2460 48),(R Z6897 u119 119),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3649,Z7511,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3990,Z7774,(R u1 Z207 1)⟩,⟨Z1149,Z5396,Z1149,Z1149⟩,⟨(R u118 (R u98 Z1962 98) 118),Z6376,(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨(R u122 Z2984 122),(R (R (R Z7064 u11 11) u75 75) u119 119),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z380,Z4270,Z380,Z380⟩,⟨Z1335,Z5671,Z1335,Z1335⟩,⟨(R Z2158 u34 34),(R Z6672 u116 116),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u122 (R u118 Z3189 118) 122),(R (R Z7186 u11 11) u75 75),(R u122 (R u118 Z3189 118) 122),(R u122 (R u118 Z3189 118) 122)⟩⟩,⟨⟨(R u77 Z668 77),Z4586,(R u77 Z668 77),(R u77 Z668 77)⟩,⟨(R u77 Z1511 77),Z5825,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R u77 Z2336 77),Z6807,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3456,(R (R Z7336 u11 11) u75 75),Z3456,Z3456⟩⟩,⟨⟨Z982,Z5046,Z982,Z982⟩,⟨(R u96 Z1657 96),(R Z6086 u119 119),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2484 112),(R (R Z6919 u11 11) u75 75),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3703,Z7551,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3820,Z7617,(R u1 Z37 1)⟩,⟨Z1027,Z5198,Z1027,Z1027⟩,⟨Z1810,(R Z6154 u119 119),Z1810,Z1810⟩,⟨(R u50 Z2644 50),(R Z6967 u119 119),(R u50 Z2644 50),(R u50 Z2644 50)⟩⟩,⟨⟨Z276,Z4070,(R Z7822 u116 116),Z276⟩,⟨(R Z1199 u119 119),Z5505,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2018,Z6452,Z2018,Z2018⟩,⟨Z3034,Z7109,Z3034,Z3034⟩⟩,⟨⟨Z471,Z4378,Z471,Z471⟩,⟨Z1399,Z5715,Z1399,Z1399⟩,⟨Z2217,Z6734,Z2217,Z2217⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7231,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u77 Z766 77),Z4710,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u96 Z1558 96),Z5862,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2387 112),Z6838,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3521,(R (R (R Z7373 u11 11) u75 75) u119 119),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3859,Z7665,(R u65 Z127 65)⟩,⟨Z1070,Z5335,Z1070,Z1070⟩,⟨(R u98 Z1859 98),(R (R Z6240 u11 11) u75 75),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u118 (R Z2781 u114 114) 118),Z7009,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨Z310,Z4134,Z310,Z310⟩,⟨(R u96 Z1238 96),Z5550,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2048 48),Z6508,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3078 u58 58),(R Z7139 u116 116),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨(R Z588 u11 11),Z4442,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1426 32),Z5746,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2249 48),Z6755,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3331,(R Z7274 u119 119),Z3331,Z3331⟩⟩,⟨⟨Z895,Z4812,Z895,Z895⟩,⟨(R u96 Z1601 96),(R (R Z5966 u11 11) u75 75),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2430 112),(R Z6873 u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3595,Z7493,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z186,Z3878,(R Z7708 u119 119),Z186⟩,⟨(R u118 Z1125 118),Z5374,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R Z1923 u97 97),(R (R (R Z6270 u11 11) u75 75) u116 116),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u122 (R u113 Z2921 113) 122),(R Z7047 u116 116),(R u122 (R u113 Z2921 113) 122),(R u122 (R u113 Z2921 113) 122)⟩⟩,⟨⟨Z347,Z4222,Z347,Z347⟩,⟨Z1286,Z5585,Z1286,Z1286⟩,⟨(R (R Z2108 u33 33) u57 57),(R Z6616 u119 119),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨Z3147,(R Z7168 u119 119),Z3147,Z3147⟩⟩,⟨⟨(R u77 Z652 77),Z4510,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨Z1477,Z5784,Z1477,Z1477⟩,⟨(R u112 Z2287 112),(R (R Z6777 u11 11) u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3394,(R (R Z7320 u11 11) u75 75),Z3394,Z3394⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4903,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1645 96),(R (R Z6040 u11 11) u75 75),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2472 112),Z6903,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3656,(R Z7516 u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4006,Z7781,(R u65 Z226 65)⟩,⟨Z1161,Z5407,Z1161,Z1161⟩,⟨(R u118 (R u98 Z1969 98) 118),Z6398,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨(R u122 (R Z2993 u114 114) 122),Z7083,(R u122 (R Z2993 u114 114) 122),(R u122 (R Z2993 u114 114) 122)⟩⟩,⟨⟨Z398,Z4286,Z398,Z398⟩,⟨Z1341,Z5684,Z1341,Z1341⟩,⟨(R u122 Z2165 122),Z6713,(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨Z3211,Z7204,Z3211,Z3211⟩⟩,⟨⟨(R Z694 u13 13),Z4614,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u32 Z1520 32),Z5830,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u77 Z2340 77),(R Z6814 u119 119),(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3464,(R (R Z7342 u11 11) u75 75),Z3464,Z3464⟩⟩,⟨⟨Z986,Z5087,Z986,Z986⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R Z6106 u11 11) u75 75),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2512 113),(R (R Z6924 u11 11) u75 75),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3708,(R Z7562 u119 119),Z3708,Z3708⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36751 ok36751)
