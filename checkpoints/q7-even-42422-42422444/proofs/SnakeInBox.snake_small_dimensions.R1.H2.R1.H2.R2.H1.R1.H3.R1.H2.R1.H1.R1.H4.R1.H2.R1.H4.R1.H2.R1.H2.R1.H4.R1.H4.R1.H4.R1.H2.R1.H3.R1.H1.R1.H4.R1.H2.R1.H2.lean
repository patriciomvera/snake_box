import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s23862 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 113260637438030) (lf 1138823) (lf 1138823)) (node (lf 11879686309) (lf 81370839990292) (lf 11879686309) (lf 11879686309)) (node (lf 5436465229) (lf 137447141605426) (lf 5436465229) (lf 5436465229)) (lf 1130536563082215610)) (node (node (lf 87420906365067) (lf 78067540377614) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702322458773) (lf 891795194289471510) (lf 134702322458773) (lf 134702322458773)) (lf 122609976533143) (lf 3375425)) (node (node (lf 118209782161559) (lf 6125057697579801018376) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685107357) (lf 111057654333466) (lf 12685107357) (lf 12685107357)) (lf 1826911) (lf 900809545336029200)) (node (node (lf 3020234789) (lf 9076473702282449567758) (lf 3020234789) (lf 3020234789)) (node (lf 12101460473106039095304) (lf 91266444836902) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 69826572574799) (lf 1080956280485314600))) (node (node (node (lf 40133852274697) (lf 5829873768000938803216) (lf 40133852274697) (lf 40133852274697)) (node (lf 105015105904807) (lf 891794094777843732) (lf 105015105904807) (lf 105015105904807)) (node (lf 16174948553) (lf 1098989367538286666) (lf 16174948553) (lf 16174948553)) (lf 3482023)) (node (node (lf 82209907356971112272592904) (lf 93461307203610) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 855785096552431766) (lf 1071939182069088278) (lf 855785096552431766) (lf 855785096552431766)) (lf 5973286937) (lf 3342667)) (node (node (lf 7969714099905612644488) (lf 765686706799460360) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4228243487) (lf 1126035154961088538) (lf 4228243487) (lf 4228243487)) (lf 778321) (lf 900809545872900120)) (node (node (lf 127005875364007) (lf 7748371179367729233934) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053962173398221003) (lf 1071947978162110502) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 13577380161132323209296) (lf 837765199141748782))) (node (node (node (lf 11476770955) (lf 6420169582758764707864) (lf 11476770955) (lf 11476770955)) (node (lf 3288719377) (lf 909809593067192342) (lf 3288719377) (lf 3288719377)) (lf 14564368595) (lf 3391773)) (node (node (lf 679957) (lf 1071967769371164705) (lf 679957) (lf 679957)) (node (lf 12416639145) (lf 1107975676205760538) (lf 12416639145) (lf 12416639145)) (lf 67626072694859) (lf 3285391)) (node (node (lf 990879889489035404) (lf 6051198665889813790732) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 401441) (lf 891802890870865956) (lf 401441) (lf 401441)) (lf 1925283) (lf 918823944650850332)) (node (node (lf 97318121824421) (lf 909805195020877838) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027432077) (lf 8781559999676346351658) (lf 14027432077) (lf 14027432077)) (lf 16443662549) (lf 1080962877555081268))) (node (node (node (lf 95118293082253) (lf 7896026202248525037592) (lf 95118293082253) (lf 95118293082253)) (node (lf 16174686377) (lf 747680004871340054) (lf 16174686377) (lf 16174686377)) (lf 103366625961301253300994070) (lf 3424553)) (node (node (lf 98966516727957) (lf 666607518621007880) (lf 98966516727957) (lf 98966516727957)) (node (lf 94905178124558541550600218) (lf 1098971775351734298) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1126021967331868874) (lf 3359103)) (node (node (lf 999903581619609742) (lf 8781596011980690964492) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 179225630408775) (lf 945846088681275428) (lf 179225630408775) (lf 179225630408775)) (lf 66527500509225) (lf 963859941058854942)) (node (node (lf 129204361715851) (lf 9076870019049658892302) (lf 129204361715851) (lf 129204361715851)) (node (lf 122609439695047) (lf 1098987168514752562) (lf 122609439695047) (lf 122609439695047)) (lf 2039929) (lf 954865386523361338)))) (node (node (node (node (lf 9597689991) (lf 1080981569252753494) (lf 9597689991) (lf 9597689991)) (node (lf 1433647) (lf 738671706104954900) (lf 1433647) (lf 1433647)) (node (lf 5436448841) (lf 1126034055449444402) (lf 5436448841) (lf 5436448841)) (lf 137455329837244)) (node (node (lf 113810124972175) (lf 78072305164302) (lf 113810124972175) (lf 113810124972175)) (node (lf 1098979476296204436) (lf 1071939182068645910) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 9076798002144061571222) (lf 3506497)) (node (node (lf 963870386017198214) (lf 738665112659066888) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1548469) (lf 115455700910106) (lf 1548469) (lf 1548469)) (lf 8523604055) (lf 963859940119330832)) (node (node (lf 810742502202319010) (lf 765690004797341710) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 14564270279) (lf 7748524314949199642662) (lf 14564270279) (lf 14564270279)) (lf 1648379043718479918) (lf 810742501865848876))) (node (node (node (lf 84122371432583) (lf 7895909104260166680592) (lf 84122371432583) (lf 84122371432583)) (node (lf 105015105872015) (lf 1071938082557018132) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728595) (lf 9076870056433054236754) (lf 1728595) (lf 1728595)) (lf 3244303)) (node (node (lf 79724190736521) (lf 6979592218) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653869361651826838) (lf 9076870023447705403414) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 16711885015) (lf 3539279)) (node (node (lf 32437673631771) (lf 74773770420232) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325103) (lf 7748380198661611896868) (lf 12819325103) (lf 12819325103)) (lf 106390194915959185433296928) (lf 963859940656201752)) (node (node (lf 8486322024707295297670) (lf 9076536752677232869390) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679437) (lf 9076870032243798425638) (lf 1679437) (lf 1679437)) (lf 16175194289) (lf 963865988708352046))) (node (node (node (lf 13624500363) (lf 7600761203478323494936) (lf 13624500363) (lf 13624500363)) (node (lf 7583703085) (lf 1098960780235325462) (lf 7583703085) (lf 7583703085)) (lf 16443416787) (lf 3359007)) (node (node (lf 417819) (lf 9076428662987640897544) (lf 417819) (lf 417819)) (node (lf 12416622745) (lf 945847186716147738) (lf 12416622745) (lf 12416622745)) (lf 104576584825608357357961242) (lf 3457393)) (node (node (lf 1302559) (lf 675616913275142156) (lf 1302559) (lf 1302559)) (node (lf 1564849) (lf 1071946878650040356) (lf 1564849) (lf 1564849)) (lf 860197) (lf 1116982328255512604)) (node (node (lf 6789194545579406164104) (lf 1098956382189010958) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 61028197556295) (lf 9076743933653255077930) (lf 61028197556295) (lf 61028197556295)) (lf 1117027414004367540) (lf 900819991971561526))) (node (node (node (lf 774704907479523466) (lf 7379409283991684235292) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3959857203) (lf 747680008495218710) (lf 3959857203) (lf 3959857203)) (lf 135804250415315) (lf 3195179)) (node (node (lf 954862087519273109) (lf 6051207670890045292552) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1126004373065261226) (lf 115454224252954) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 6241820701) (lf 3473791)) (node (node (lf 270365) (lf 666610813532012558) (lf 270365) (lf 270365)) (node (lf 127007486189767) (lf 9224317882944665042980) (lf 127007486189767) (lf 127007486189767)) (lf 1925291) (lf 89620801896478)) (node (node (lf 8633913991695749628042) (lf 675621309711040532) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 122609439694991) (lf 111057654333490) (lf 122609439694991) (lf 122609439694991)) (lf 136905775554777) (lf 1116994973108994106)))) (node (node (node (node (lf 10134610055) (lf 1117024659922944112) (lf 10134610055) (lf 10134610055)) (node (lf 61026049810471) (lf 9002749779680795328532) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583965201) (lf 945864780378947654) (lf 7583965201) (lf 7583965201)) (lf 115457138711704186634616894)) (node (node (lf 113811198828687) (lf 891794094777704468) (lf 113811198828687) (lf 113811198828687)) (node (lf 34638307680279) (lf 9076689879462610255894) (lf 34638307680279) (lf 34638307680279)) (lf 5973401685) (lf 3227975)) (node (node (lf 84626873552489231146975240) (lf 747672308289945608) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1564735) (lf 1126015363751493658) (lf 1564735) (lf 1564735)) (lf 8523603999) (lf 734172511369134104)) (node (node (lf 1368103) (lf 945833992576516110) (lf 1368103) (lf 1368103)) (node (lf 972891882211819656) (lf 7748542329347709157414) (lf 972891882211819656) (lf 972891882211819656)) (lf 132507191861423) (lf 927836092177694764))) (node (node (node (lf 110511187435657) (lf 6420178585559972954128) (lf 110511187435657) (lf 110511187435657)) (node (lf 7010555477762724118670) (lf 9002902902068126203924) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1089990970954121427) (lf 9224480053213180903534) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 3457297)) (node (node (lf 114908697043081) (lf 91266444738593) (lf 114908697043081) (lf 114908697043081)) (node (lf 3825655849) (lf 765702099425329178) (lf 3825655849) (lf 3825655849)) (lf 14564368537) (lf 3539291)) (node (node (lf 50031738740763) (lf 1071931485487693832) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819226783) (lf 9076545771971115532324) (lf 12819226783) (lf 12819226783)) (lf 1810649) (lf 89620399243288)) (node (node (lf 57727112241189) (lf 9002758783581515202574) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912724082829) (lf 909820588183666730) (lf 114912724082829) (lf 114912724082829)) (lf 16846332147) (lf 95668451393582))) (node (node (node (lf 42333143965709) (lf 702645113209454616) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702701) (lf 6272631657866327261206) (lf 11879702701) (lf 11879702701)) (lf 14832803989) (lf 3522847)) (node (node (lf 29139004497941) (lf 6124958618387998687240) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622809) (lf 1107976775717404698) (lf 16711622809) (lf 16711622809)) (lf 122610245066955) (lf 3252619)) (node (node (lf 86441664369572614550765582) (lf 1125976880844062732) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 855787295642878112) (lf 7453376408669798318116) (lf 855787295642878112) (lf 855787295642878112)) (lf 16040911015) (lf 783715955963707422)) (node (node (lf 828759099802173576) (lf 8781559984283183562766) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 100949364644900102929465358) (lf 1107978974741200938) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 66528440148023) (lf 963870386754863158))) (node (node (node (lf 1171471) (lf 9150296715071022415900) (lf 1171471) (lf 1171471)) (node (lf 64325524299827) (lf 765694403380854806) (lf 64325524299827) (lf 64325524299827)) (lf 135804250415255) (lf 3375405)) (node (node (lf 47830836387863) (lf 7453160220494521352200) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124085) (lf 135247849472026) (lf 4094124085) (lf 4094124085)) (lf 1810651) (lf 734172510832263184)) (node (node (lf 1319069) (lf 6124994650483552600078) (lf 1319069) (lf 1319069)) (node (lf 963883583378350214) (lf 9003083054849314373668) (lf 963883583378350214) (lf 963883583378350214)) (lf 16846250187) (lf 819747502097350696)) (node (node (lf 24741897609229) (lf 8781325800401094754324) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405532684431) (lf 115455700910130) (lf 131405532684431) (lf 131405532684431)) (lf 136905708437720) (lf 1080973872671359048)))) (node (node (node (node (lf 13355901063) (lf 5829855753602429288464) (lf 13355901063) (lf 13355901063)) (node (lf 97318524510375) (lf 8781397857995132813332) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027448465) (lf 9224480031222948347974) (lf 14027448465) (lf 14027448465)) (lf 1056889)) (node (node (lf 7600842271574514024582) (lf 891795194289332246) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 65424633159703) (lf 9076707893861119770646) (lf 65424633159703) (lf 65424633159703)) (lf 5973385289) (lf 3490121)) (node (node (lf 84122774184073) (lf 8781397851398063046664) (lf 84122774184073) (lf 84122774184073)) (node (lf 8523341883) (lf 137447141605402) (lf 8523341883) (lf 8523341883)) (lf 14967038159) (lf 783715955561054232)) (node (node (lf 161631833538599) (lf 1125977980355690510) (lf 161631833538599) (lf 161631833538599)) (node (lf 181424653697099) (lf 9224281855247157641254) (lf 181424653697099) (lf 181424653697099)) (lf 1080995317913600174) (lf 1116987276527599660))) (node (node (node (lf 900803498022609030) (lf 7822131135164449013776) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 8781505959233624260750) (lf 747680004065935382) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 133055538446547) (lf 3424537)) (node (node (lf 7674638256168252833928) (lf 115459526115378) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120639541) (lf 945846087204503578) (lf 8120639541) (lf 8120639541)) (lf 9150562459341049888920) (lf 3473761)) (node (node (lf 85837127663781805736230924) (lf 6051171644292049518604) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 499745) (lf 8781415881189735350308) (lf 499745) (lf 499745)) (lf 1925351) (lf 783715955829489692)) (node (node (lf 57727649128457) (lf 8781415869095107444750) (lf 57727649128457) (lf 57727649128457)) (node (lf 14832738507) (lf 1098971775351799850) (lf 14832738507) (lf 14832738507)) (lf 16846315731) (lf 927840490224205876))) (node (node (node (lf 95117487743115) (lf 6641539518842936737816) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879686313) (lf 738672809240461334) (lf 11879686313) (lf 11879686313)) (lf 65426781003847) (lf 3260711)) (node (node (lf 99516339658901) (lf 9002650693891923230728) (lf 99516339658901) (lf 99516339658901)) (node (lf 67623924949035) (lf 909820588183601178) (lf 67623924949035) (lf 67623924949035)) (lf 999920078253867210) (lf 3473785)) (node (node (lf 122608365592719) (lf 76972793675788) (lf 122608365592719) (lf 122608365592719)) (node (lf 1736904) (lf 7748542328248197529636) (lf 1736904) (lf 1736904)) (lf 1108016365720617126) (lf 900809546275553310)) (node (node (lf 163830319906859) (lf 9224317870850037137422) (lf 163830319906859) (lf 163830319906859)) (node (lf 114912858300559) (lf 909835981346619442) (lf 114912858300559) (lf 114912858300559)) (lf 136905775308983) (lf 100066497904694))) (node (node (node (lf 43433863667727) (lf 74773770280968) (lf 43433863667727) (lf 43433863667727)) (node (lf 64324987297813) (lf 8781415873493153955862) (lf 64324987297813) (lf 64324987297813)) (lf 135804116164807) (lf 3277107)) (node (node (lf 5838921751) (lf 9224047651573859532808) (lf 5838921751) (lf 5838921751)) (node (lf 4094074909) (lf 1098987168514752538) (lf 4094074909) (lf 4094074909)) (lf 14832803997) (lf 783715955024183312)) (node (node (lf 1368227) (lf 7453160223793056235534) (lf 1368227) (lf 1368227)) (node (lf 1646665) (lf 765703203097755686) (lf 1646665) (lf 1646665)) (lf 16174915757) (lf 927833893154439208)) (node (node (lf 11879686315) (lf 765693303332225044) (lf 11879686315) (lf 11879686315)) (node (lf 8781650092566125297806) (lf 1126015363751493682) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 136905573990584) (lf 963883580894396494))))) (node (node (node (node (node (lf 1335431) (lf 963886879429279828) (lf 1335431) (lf 1335431)) (node (lf 12684992677) (lf 1098959680723697684) (lf 12684992677) (lf 12684992677)) (node (lf 5436465225) (lf 1099009158747635762) (lf 5436465225) (lf 5436465225)) (lf 2056437)) (node (node (lf 96216999387275) (lf 78073982828558) (lf 96216999387275) (lf 96216999387275)) (node (lf 846777897163456660) (lf 909809593067388950) (lf 846777897163456660) (lf 846777897163456660)) (lf 135804653068439) (lf 3408193)) (node (node (lf 118209782210711) (lf 6272631650169745866760) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548475) (lf 1098989367538040858) (lf 1548475) (lf 1548475)) (lf 8523604059) (lf 918823943845543952)) (node (node (lf 3557105701) (lf 9224047654872394416142) (lf 3557105701) (lf 3557105701)) (node (lf 99135754527527676485877768) (lf 1071947978161668134) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 69826572574767) (lf 1116985077504344104))) (node (node (node (lf 40134926016521) (lf 6420169578360718196752) (lf 40134926016521) (lf 40134926016521)) (node (lf 96218744414351) (lf 909808493555761172) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027399313) (lf 9076870052035007725642) (lf 14027399313) (lf 14027399313)) (lf 3547567)) (node (node (lf 82209907429036952849072140) (lf 10804936730) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1107989974287311014) (lf 1098960780235964438) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 8120901657) (lf 3490125)) (node (node (lf 7969822190145161576596) (lf 765686710423339016) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8523341871) (lf 6272640672762163413028) (lf 8523341871) (lf 8523341871)) (lf 778273) (lf 918823944382414872)) (node (node (lf 6715398561535624495238) (lf 738668411193950222) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1053955576194228362) (lf 1098969576328986662) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 13577380161132323012656) (lf 900815593925050414))) (node (node (node (lf 13624254603) (lf 6862891440528599253016) (lf 13624254603) (lf 13624254603)) (node (lf 7583703087) (lf 945838390623027222) (lf 7583703087) (lf 7583703087)) (lf 134704738771155) (lf 3440925)) (node (node (lf 221207) (lf 115459526295634) (lf 221207) (lf 221207)) (node (lf 12416639129) (lf 1125990074983677978) (lf 12416639129) (lf 12416639129)) (lf 50033349713947) (lf 3309935)) (node (node (lf 990895282853224596) (lf 666609714020384780) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 96718788214909369626001440) (lf 909817289648783396) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1990819) (lf 927831143905607708)) (node (node (lf 101716168335525) (lf 945833992576712718) (lf 101716168335525) (lf 101716168335525)) (node (lf 1810637) (lf 9076707904856236048426) (lf 1810637) (lf 1810637)) (lf 16712114389) (lf 1116991674574110772))) (node (node (node (lf 112710479126669) (lf 6198817663272125448220) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686353) (lf 7305658333195195957270) (lf 16174686353) (lf 16174686353)) (lf 103367511432038939215151126) (lf 3457321)) (node (node (lf 116558702772373) (lf 9002677715489687502856) (lf 116558702772373) (lf 116558702772373)) (node (lf 138001394393259) (lf 1125993373518610458) (lf 138001394393259) (lf 138001394393259)) (lf 6241869909) (lf 3383707)) (node (node (lf 8191210140627843072142) (lf 1107962482066784268) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 179226167279687) (lf 8781596025174830497828) (lf 179226167279687) (lf 179226167279687)) (lf 1958123) (lf 981874339568369694)) (node (node (lf 8633913991695816810658) (lf 9224443971639603740686) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 131405532717255) (lf 1107994367903711282) (lf 131405532717255) (lf 131405532717255)) (lf 66528440393833) (lf 963872585778118714)))) (node (node (node (node (lf 10134560903) (lf 1117010366271782998) (lf 10134560903) (lf 10134560903)) (node (lf 26941189349415) (lf 7305649324896429572116) (lf 26941189349415) (lf 26941189349415)) (node (lf 7583965261) (lf 1126035154961088562) (lf 7583965261) (lf 7583965261)) (lf 69827243729007)) (node (node (lf 113811198713999) (lf 1071934784021995534) (lf 113811198713999) (lf 113811198713999)) (node (lf 1098981675319459988) (lf 1098960780235522070) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 9076770979996205891734) (lf 3522881)) (node (node (lf 963870386419851398) (lf 8781388844198808289288) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12684992669) (lf 1071972167417741338) (lf 12684992669) (lf 12684992669)) (lf 6376054815) (lf 1080953530431176720)) (node (node (lf 94569275629730) (lf 78068681228302) (lf 94569275629730) (lf 94569275629730)) (node (lf 13490512009) (lf 891803992664358950) (lf 13490512009) (lf 13490512009)) (lf 1648386740299874350) (lf 819749701120606252))) (node (node (node (lf 92919001325703) (lf 702640715162943504) (lf 92919001325703) (lf 92919001325703)) (node (lf 131404458746023) (lf 1098959680723894292) (lf 131404458746023) (lf 131404458746023)) (node (lf 50033618231379) (lf 9224480037820018114642) (lf 50033618231379) (lf 50033618231379)) (lf 3293455)) (node (node (lf 97316511015049) (lf 747687700647411745) (lf 97316511015049) (lf 97316511015049)) (node (lf 1107989974220062870) (lf 9224443976037650251798) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 14564384921) (lf 3391829)) (node (node (lf 50029859676187) (lf 1071931485487251464) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325087) (lf 747687705076613156) (lf 12819325087) (lf 12819325087)) (lf 1827037) (lf 981874339165716504)) (node (node (lf 1384489) (lf 747675606824828942) (lf 1384489) (lf 1384489)) (node (lf 1495245659191222284) (lf 9224443984833743274022) (lf 1495245659191222284) (lf 1495245659191222284)) (lf 16174948529) (lf 981880387217866798))) (node (node (node (lf 909820592747806859) (lf 7895909108658213191704) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 3288670225) (lf 1107967979624284182) (lf 3288670225) (lf 3288670225)) (lf 14295916693) (lf 3408159)) (node (node (lf 679963) (lf 5534662808028219293704) (lf 679963) (lf 679963)) (node (lf 16711622837) (lf 91266444738586) (lf 16711622837) (lf 16711622837)) (lf 121510733439179) (lf 3482023)) (node (node (lf 17044242358287) (lf 9076473701182937939980) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548473) (lf 1098968476816916516) (lf 1548473) (lf 1548473)) (lf 958501) (lf 89620667678748)) (node (node (lf 828759099802173604) (lf 1107963581577969678) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 43435743043599) (lf 9224317886243199926314) (lf 43435743043599) (lf 43435743043599)) (lf 2023543) (lf 918834390481076278))) (node (node (node (lf 918820095555379338) (lf 7600770212876601507868) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1378133375436881971) (lf 8781397859094644441110) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 119311441748119) (lf 3244331)) (node (node (lf 1237015) (lf 6124994647185017716744) (lf 1237015) (lf 1237015)) (node (lf 137451571470506) (lf 6979731482) (lf 137451571470506) (lf 137451571470506)) (lf 6241755165) (lf 3506559)) (node (node (lf 270361) (lf 9002677718788222386190) (lf 270361) (lf 270361)) (node (lf 127008023060679) (lf 1071946878650482724) (lf 127008023060679) (lf 127008023060679)) (lf 16846282987) (lf 774711505823563816)) (node (node (lf 1417261) (lf 6051207677487115059220) (lf 1417261) (lf 1417261)) (node (lf 131405532717199) (lf 1071967769371164722) (lf 131405532717199) (lf 131405532717199)) (lf 136905775554745) (lf 102265521160250)))) (node (node (node (node (lf 11208351879) (lf 131952335110256) (lf 11208351879) (lf 11208351879)) (node (lf 61026049810447) (lf 9076536755975767752724) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027448525) (lf 9224317901636362715206) (lf 14027448525) (lf 14027448525)) (lf 115457138711704186097745982)) (node (node (lf 6420178585566483398790) (lf 945844442366623764) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 30239992635415) (lf 7748542320551616135190) (lf 30239992635415) (lf 30239992635415)) (lf 5973401673) (lf 3293511)) (node (node (lf 84628054252200188107210772) (lf 7305658325498614562824) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4228341815) (lf 130849266532378) (lf 4228341815) (lf 4228341815)) (lf 14967070935) (lf 734173610880778264)) (node (node (lf 30239724216359) (lf 1071934784021938190) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 909818391173873702) (lf 1663051) (lf 1663051)) (lf 1080995317913796814) (lf 954857689941966892))) (node (node (node (lf 110512261177481) (lf 6641539514444890226704) (lf 110512261177481) (lf 110512261177481)) (node (lf 8781505959783715651750) (lf 9002956945263654748180) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119861130461395) (lf 3490065)) (node (node (lf 7674566190327676371080) (lf 1071947978161569825) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 3825655833) (lf 90163309215770) (lf 3825655833) (lf 3825655833)) (lf 16711885001) (lf 3318163)) (node (node (lf 1286173) (lf 1098953083654569992) (lf 1286173) (lf 1286173)) (node (lf 860289795624386718) (lf 765702099962249252) (lf 860289795624386718) (lf 860289795624386718)) (lf 1810641) (lf 734173611149213724)) (node (node (lf 57727649128487) (lf 9224119712466432475150) (lf 57727649128487) (lf 57727649128487)) (node (lf 14832738507) (lf 945849385739501610) (lf 14832738507) (lf 14832738507)) (lf 16443662547) (lf 819754099167117364))) (node (node (node (lf 42334217707533) (lf 6198817661073102192664) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702697) (lf 738672805616582678) (lf 11879702697) (lf 11879702697)) (lf 16443416725) (lf 3162407)) (node (node (lf 46731190542357) (lf 6272532570977943535624) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 1125991174495322138) (lf 1531963) (lf 1531963)) (lf 138003676356819) (lf 3277175)) (node (node (lf 105014031999119) (lf 9076536751577721241612) (lf 105014031999119) (lf 105014031999119)) (node (lf 14295867593) (lf 7748524313849688014884) (lf 14295867593) (lf 14295867593)) (lf 16577781959) (lf 810737553727979550)) (node (node (lf 828759099802157192) (lf 9224281842053018107918) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 100949364644900102929432590) (lf 1125993373519118378) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 69826975031351) (lf 981884785264377910))) (node (node (node (lf 25840603766799) (lf 711654511487467548) (lf 25840603766799) (lf 25840603766799)) (node (lf 29140480991253) (lf 7305676347593705472022) (lf 29140480991253) (lf 29140480991253)) (lf 122609976631495) (lf 3440941)) (node (node (lf 47832447000599) (lf 675614717875765256) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124077) (lf 909835981346619418) (lf 4094124077) (lf 4094124077)) (lf 14832853149) (lf 734173610343907344)) (node (node (lf 1319065) (lf 6272568603073497448462) (lf 1319065) (lf 1319065)) (node (lf 1035941177416278150) (lf 9076870031144286797860) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 15772246187) (lf 837761900606865448)) (node (node (lf 11068316686594672508940) (lf 9076473705580984451092) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 131406606491791) (lf 1071972167417741362) (lf 131406606491791) (lf 131406606491791)) (lf 136905708437688) (lf 1117002669690388552)))) (node (node (node (node (lf 13356032135) (lf 6346364587667236257808) (lf 13356032135) (lf 13356032135)) (node (lf 97318524477583) (lf 9076545763175022510100) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432137) (lf 945866979402203210) (lf 14027432137) (lf 14027432137)) (lf 1056881)) (node (node (lf 1187857) (lf 1107967979624341526) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 9224281846451064619030) (lf 101717107859607) (lf 101717107859607)) (lf 8120901717) (lf 3539273)) (node (node (lf 119307280507029) (lf 9002758780282980319240) (lf 119307280507029) (lf 119307280507029)) (node (lf 4228309039) (lf 1099009158747635738) (lf 4228309039) (lf 4228309039)) (lf 14967038111) (lf 810737553325326360)) (node (node (lf 100617059377319) (lf 6125057700878335901710) (lf 100617059377319) (lf 100617059377319)) (node (lf 181425459003467) (lf 8781596026274342125606) (lf 181425459003467) (lf 181425459003467)) (lf 1080995317645164718) (lf 94568939765804))) (node (node (node (lf 900812294115631238) (lf 8855148803294062952464) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1450033) (lf 765694402843852822) (lf 1450033) (lf 1450033)) (lf 1744981) (lf 3473689)) (node (node (lf 188437) (lf 135247849472033) (lf 188437) (lf 188437)) (node (lf 3825541145) (lf 90166933094426) (lf 3825541145) (lf 3825541145)) (lf 1794139) (lf 3514795)) (node (node (lf 103914386137229) (lf 639588116256112652) (lf 103914386137229) (lf 103914386137229)) (node (lf 466993) (lf 9002776810074652622884) (lf 466993) (lf 466993)) (lf 1990887) (lf 810737553593761820)) (node (node (lf 89462576903014139050622984) (lf 9002776797980024717326) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 121509793849485) (lf 1107978974740758570) (lf 121509793849485) (lf 121509793849485)) (lf 2007157) (lf 954862087988478004))) (node (node (node (lf 112709673787531) (lf 6862900447727854010392) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879686289) (lf 8781388851895389683734) (lf 11879686289) (lf 11879686289)) (lf 47834326425623) (lf 3309863)) (node (node (lf 117108525703317) (lf 6051198663690790535176) (lf 117108525703317) (lf 117108525703317)) (node (lf 67623924949019) (lf 945849385739436058) (lf 67623924949019) (lf 67623924949019)) (lf 1126021967399051474) (lf 3187075)) (node (node (lf 855771900802154638) (lf 1098955282677383180) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1736908) (lf 909817291662245924) (lf 1736908) (lf 1736908)) (lf 66528037642313) (lf 918823944785068062)) (node (node (lf 163831125213227) (lf 1071934784022577166) (lf 163831125213227) (lf 163831125213227)) (node (lf 131405666967751) (lf 945864778902454322) (lf 131405666967751) (lf 131405666967751)) (lf 1117028513516142806) (lf 900822190994817082))) (node (node (node (lf 1215997190170869775) (lf 639588115115261964) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 93091568025198314593222676) (lf 9002776802378071228438) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 118211661586583) (lf 3424565)) (node (node (lf 47832447049751) (lf 747672307484540936) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094009373) (lf 1107994367903711258) (lf 4094009373) (lf 4094009373)) (lf 1810637) (lf 810737552788455440)) (node (node (lf 1400995) (lf 675618016410648590) (lf 1400995) (lf 1400995)) (node (lf 57730333745223) (lf 891803990382493734) (lf 57730333745223) (lf 57730333745223)) (lf 1679533) (lf 954855490918711336)) (node (node (lf 103915460059301) (lf 81367216111636) (lf 103915460059301) (lf 103915460059301)) (node (lf 8781650092566125265038) (lf 130849266532402) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2056315) (lf 981897979403911246))))) (node (node (node (node (node (lf 1335435) (lf 116559172321364) (lf 1335435) (lf 1335435)) (node (lf 11611185293) (lf 6125057704176870785044) (lf 11611185293) (lf 11611185293)) (node (lf 7583965263) (lf 1108016358136594482) (lf 7583965263) (lf 7583965263)) (lf 16846332093)) (node (node (lf 113809185431691) (lf 738668406630522894) (lf 113809185431691) (lf 113809185431691)) (node (lf 1098981675520925860) (lf 945838390623223830) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 9076798002144061571270) (lf 3440961)) (node (node (lf 819742003801809030) (lf 738665109035188232) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12685058221) (lf 1107996566926999578) (lf 12685058221) (lf 12685058221)) (lf 6376087583) (lf 927831143100301328)) (node (node (lf 3557138469) (lf 738668406630465550) (lf 3557138469) (lf 3557138469)) (node (lf 12101532535098593320968) (lf 1098969576328544294) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 62129856700463) (lf 92369916510248))) (node (node (node (lf 40134926082057) (lf 7379400270195359711248) (lf 40134926082057) (lf 40134926082057)) (node (lf 131403384971431) (lf 945837291111596052) (lf 131403384971431) (lf 131403384971431)) (node (lf 16174948497) (lf 9224480033421971603530) (lf 16174948497) (lf 16174948497)) (lf 3178761)) (node (node (lf 82209907429036952849072136) (lf 108856349040666) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1107989974287310998) (lf 1107967979624923158) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 14564384981) (lf 3440975)) (node (node (lf 7969822190145161576584) (lf 909801896485994504) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8523341855) (lf 747687701452734500) (lf 8523341855) (lf 8523341855)) (lf 729121) (lf 927831143637172248)) (node (node (lf 8486285992611741450374) (lf 8781388847497343172622) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053962173263995018) (lf 1107976775717945382) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 111225898279995991730552880) (lf 927837191689322542))) (node (node (node (lf 11476787339) (lf 7379400274593406222360) (lf 11476787339) (lf 11476787339)) (node (lf 3288703017) (lf 82470351618070) (lf 3288703017) (lf 3288703017)) (lf 119311307530389) (lf 3473693)) (node (node (lf 417815) (lf 1098993768604794962) (lf 417815) (lf 417815)) (node (lf 16711622839) (lf 91262820859930) (lf 16711622839) (lf 16711622839)) (lf 67626072694811) (lf 3342703)) (node (node (lf 990895282853224588) (lf 9002677717688710758412) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1564861) (lf 945846087204618276) (lf 1564861) (lf 1564861)) (lf 133056612319394) (lf 954852741669879836)) (node (node (lf 92919941079177) (lf 78072305303566) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679501) (lf 9224281857446180896810) (lf 1679501) (lf 1679501)) (lf 16712114357) (lf 98966986276916))) (node (node (node (lf 112711552868493) (lf 6346391615862070296604) (lf 112711552868493) (lf 112711552868493)) (node (lf 32439284441139) (lf 7453232285785140805654) (lf 32439284441139) (lf 32439284441139)) (lf 103367511432038939215052822) (lf 3506473)) (node (node (lf 116560313385109) (lf 9076464691784659927048) (lf 116560313385109) (lf 116560313385109)) (node (lf 138001528610987) (lf 108856349179930) (lf 138001528610987) (lf 138001528610987)) (lf 6241869901) (lf 3408255)) (node (node (lf 1318945) (lf 9076897039547911536652) (lf 1318945) (lf 1318945)) (node (lf 179226167328839) (lf 9002956954059747770404) (lf 179226167328839) (lf 179226167328839)) (lf 2056427) (lf 1080953531370700830)) (node (node (lf 8633859947400709554314) (lf 9076897040647423164430) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 113813078204559) (lf 1126008766681628722) (lf 113813078204559) (lf 113813078204559)) (lf 113643749955258445950812216) (lf 981886984287633466)))) (node (node (node (node (lf 11208302727) (lf 117658683949142) (lf 11208302727) (lf 11208302727)) (node (lf 26941189349391) (lf 7748371182666264117268) (lf 26941189349391) (lf 26941189349391)) (node (lf 7583965257) (lf 7748542346939895201862) (lf 7583965257) (lf 7583965257)) (lf 115457138711704186634747998)) (node (node (lf 96217938911371) (lf 88520618360852) (lf 96217938911371) (lf 96217938911371)) (node (lf 1499191) (lf 1107967979624480790) (lf 1499191) (lf 1499191)) (lf 9076798001593970114710) (lf 3547567)) (node (node (lf 1253401) (lf 9002749773083725561864) (lf 1253401) (lf 1253401)) (node (lf 1548461) (lf 1098993765584617498) (lf 1548461) (lf 1548461)) (lf 8523604047) (lf 1116982327450206224)) (node (node (lf 98967322140834) (lf 891790796242763790) (lf 98967322140834) (lf 98967322140834)) (node (lf 14027399305) (lf 9002902911963730853926) (lf 14027399305) (lf 14027399305)) (lf 132507192090831) (lf 837764099630121004))) (node (node (node (lf 110511187370119) (lf 6198817656675055681552) (lf 110511187370119) (lf 110511187370119)) (node (lf 131403384938639) (lf 1107966880112853012) (lf 131403384938639) (lf 131403384938639)) (node (lf 120410953392339) (lf 1099009158747635816) (lf 120410953392339) (lf 120410953392339)) (lf 3375377)) (node (node (lf 114908697059465) (lf 90163309215777) (lf 114908697059465) (lf 114908697059465)) (node (lf 1515577) (lf 9076897045045469675542) (lf 1515577) (lf 1515577)) (lf 14564368585) (lf 3359063)) (node (node (lf 50031738724379) (lf 1098953083654127624) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819292335) (lf 8781397866791225835556) (lf 12819292335) (lf 12819292335)) (lf 1827033) (lf 1080953530968047640)) (node (node (lf 26940786663461) (lf 747675610448707598) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027432139) (lf 9076897053841562697766) (lf 14027432139) (lf 14027432139)) (lf 132507124760752) (lf 1080959579020197934))) (node (node (node (lf 1155085) (lf 8043483061248158040088) (lf 1155085) (lf 1155085)) (node (lf 7583703081) (lf 1125982378402201622) (lf 7583703081) (lf 7583703081)) (lf 134704470319253) (lf 3440927)) (node (node (lf 679987) (lf 639585915622244360) (lf 679987) (lf 679987)) (node (lf 12416524441) (lf 1071947978161569818) (lf 12416524441) (lf 12416524441)) (lf 138003542139091) (lf 3506545)) (node (node (lf 86441664369572614550798358) (lf 765688905285713932) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1548465) (lf 1107975676205875236) (lf 1548465) (lf 1548465)) (lf 16577847527) (lf 756694358199435294)) (node (node (lf 792726454291169416) (lf 9076689875064563744782) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 61028197556239) (lf 1071950177185366058) (lf 61028197556239) (lf 61028197556239)) (lf 69827109511255) (lf 927841589735833654))) (node (node (node (lf 918828891648401546) (lf 7895918118056491204636) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 31339638579237) (lf 9002758787979561713686) (lf 31339638579237) (lf 31339638579237)) (lf 135804250415303) (lf 3309867)) (node (node (lf 2080579607) (lf 6272568599774962565128) (lf 2080579607) (lf 2080579607)) (node (lf 137451705688234) (lf 130849266090010) (lf 137451705688234) (lf 137451705688234)) (lf 14832853205) (lf 3539327)) (node (node (lf 270353) (lf 675618011176157198) (lf 270353) (lf 270353)) (node (lf 127008023109831) (lf 1107975676206317604) (lf 127008023109831) (lf 127008023109831)) (lf 16040943819) (lf 783718705078321192)) (node (node (lf 26941055131685) (lf 6124994653782087483412) (lf 26941055131685) (lf 26941055131685)) (node (lf 131406606491847) (lf 1098989367538040882) (lf 131406606491847) (lf 131406606491847)) (lf 136905775325369) (lf 927851485340483656)))) (node (node (node (node (lf 13355835527) (lf 136350381621368) (lf 13355835527) (lf 13355835527)) (node (lf 61026049777679) (lf 747678905359712276) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027448521) (lf 1098987168515031110) (lf 14027448521) (lf 14027448521)) (lf 115457138711701987074490430)) (node (node (lf 7600770206283894702214) (lf 81370840047636) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 65424633258023) (lf 909809595080851478) (lf 65424633258023) (lf 65424633258023)) (lf 8120901719) (lf 3342663)) (node (node (lf 84628054252200188107210760) (lf 7453232278088559411208) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228341807) (lf 134148204068890) (lf 4228341807) (lf 4228341807)) (lf 14967070927) (lf 756694357796782104)) (node (node (lf 161631296618535) (lf 1098956382188814350) (lf 161631296618535) (lf 161631296618535)) (node (lf 50033081294923) (lf 8781559997477323096102) (lf 50033081294923) (lf 50033081294923)) (lf 1080995317913796782) (lf 963864889196724268))) (node (node (node (lf 110512261243017) (lf 6862900443329807499280) (lf 110512261243017) (lf 110512261243017)) (node (lf 8781442908838841073806) (lf 1098959680724336660) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 133055269994707) (lf 3522833)) (node (node (lf 7674638256168252850316) (lf 93461844148257) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639543) (lf 891802890870751258) (lf 8120639543) (lf 8120639543)) (lf 14564270233) (lf 3375457)) (node (node (lf 85837127663781805736280084) (lf 1107960283043528712) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516145) (lf 7748398213060121411620) (lf 516145) (lf 516145)) (lf 1777873) (lf 756694358065217564)) (node (node (lf 57727112241161) (lf 765690005334343694) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679563) (lf 93465468092458) (lf 1679563) (lf 1679563)) (lf 16846348531) (lf 837768497676632116))) (node (node (node (lf 42334217805837) (lf 6346391613663047041048) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702673) (lf 7305649325995941199894) (lf 11879702673) (lf 11879702673)) (lf 9003002018649834406036) (lf 3211559)) (node (node (lf 46732801155093) (lf 639585917232857096) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638576115755) (lf 93461844148250) (lf 34638576115755) (lf 34638576115755)) (lf 138003676356811) (lf 3424633)) (node (node (lf 122606218043535) (lf 765688905822715916) (lf 122606218043535) (lf 122606218043535)) (node (lf 14228750536) (lf 891802893152731172) (lf 14228750536) (lf 14228750536)) (lf 16577781927) (lf 819744752982736926)) (node (node (lf 1400875) (lf 8781596013080202592270) (lf 1400875) (lf 1400875)) (node (lf 114912858300615) (lf 9076870034442821681194) (lf 114912858300615) (lf 114912858300615)) (lf 1684412239320891446) (lf 1080963977066709046))) (node (node (node (lf 43432789811215) (lf 738665108095639560) (lf 43432789811215) (lf 43432789811215)) (node (lf 64324987412517) (lf 7453250300183650320406) (lf 64324987412517) (lf 64324987412517)) (lf 135804653068499) (lf 3506477)) (node (node (lf 3691241495) (lf 9002686722688942260232) (lf 3691241495) (lf 3691241495)) (node (lf 4094124061) (lf 945864778902454298) (lf 4094124061) (lf 4094124061)) (lf 14832804045) (lf 756694357259911184)) (node (node (lf 1319057) (lf 675618012786769934) (lf 1319057) (lf 1319057)) (node (lf 1035945575462789254) (lf 9076897052742051069988) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1974477) (lf 900812295390167080)) (node (node (lf 11068316686594672459788) (lf 738671705165348884) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8191291231262545068174) (lf 1098993765584617522) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1121531563521802424) (lf 109962102554696)))) (node (node (node (node (lf 1122313) (lf 6420151563962208682000) (lf 1122313) (lf 1122313)) (node (lf 131403519221927) (lf 765693303869227028) (lf 131403519221927) (lf 131403519221927)) (node (lf 16174948557) (lf 8781596046065551425610) (lf 16174948557) (lf 16174948557)) (lf 3350935)) (node (node (lf 9346855575561) (lf 1107967980363235350) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015642742935) (lf 9076743922658138800150) (lf 105015642742935) (lf 105015642742935)) (lf 5973385241) (lf 3195211)) (node (node (lf 119307280507017) (lf 9076545756577952743432) (lf 119307280507017) (lf 119307280507017)) (node (lf 4228309023) (lf 1108016358136594458) (lf 4228309023) (lf 4228309023)) (lf 14966972575) (lf 819744752580083736)) (node (node (lf 127005875314855) (lf 6272631653468280750094) (lf 127005875314855) (lf 127005875314855)) (node (lf 181425459019851) (lf 9076743931454231822374) (lf 181425459019851) (lf 181425459019851)) (lf 1076488969238724782) (lf 810743601377476654))) (node (node (node (lf 900812294652502150) (lf 5829873772398985314328) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 3288719405) (lf 82466727739414) (lf 3288719405) (lf 3288719405)) (lf 64327135158293) (lf 3490073)) (node (node (lf 221205) (lf 909835981346619425) (lf 221205) (lf 221205)) (node (lf 8120639513) (lf 1071946878649925658) (lf 8120639513) (lf 8120639513)) (lf 67626206978131) (lf 3539297)) (node (node (lf 121506572181645) (lf 8781289767206029213708) (lf 121506572181645) (lf 121506572181645)) (node (lf 466977) (lf 9076563786369625047076) (lf 466977) (lf 466977)) (lf 1892515) (lf 819744752848519196)) (node (node (lf 89464347826477860678582280) (lf 9224137726864941989902) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 13758980237) (lf 9224263843047671382058) (lf 13758980237) (lf 13758980237)) (lf 66528305913909) (lf 963869287243235380))) (node (node (node (lf 95118293049483) (lf 711652312464211992) (lf 95118293049483) (lf 95118293049483)) (node (lf 16174686381) (lf 9002749780780306956310) (lf 16174686381) (lf 16174686381)) (lf 65426781003799) (lf 3326247)) (node (node (lf 117110136316053) (lf 6124985639985762959368) (lf 117110136316053) (lf 117110136316053)) (node (lf 67623924883483) (lf 93465468026906) (lf 67623924883483) (lf 67623924883483)) (lf 1126021967399051466) (lf 3219847)) (node (node (lf 999887088878010510) (lf 1107962482066341900) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1630279) (lf 9002920925262728740900) (lf 1630279) (lf 1630279)) (lf 66528037642281) (lf 927831144039825438)) (node (node (lf 163831125229611) (lf 1098956382189453326) (lf 163831125229611) (lf 163831125229611)) (node (lf 114912858267791) (lf 108858631045170) (lf 114912858267791) (lf 114912858267791)) (lf 1117028513516142774) (lf 918836589504331834))) (node (node (node (lf 1216014783430656015) (lf 666609719321985036) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 101716973625493) (lf 9076563778673043652630) (lf 101716973625493) (lf 101716973625493)) (lf 135804116164759) (lf 3359035)) (node (node (lf 100615985504407) (lf 74770146344968) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685107381) (lf 1126008766681628698) (lf 12685107381) (lf 12685107381)) (lf 14832738461) (lf 819744752043212816)) (node (node (lf 1351717) (lf 8781325797102559870990) (lf 1351717) (lf 1351717)) (node (lf 48933166964745) (lf 909818389160411174) (lf 48933166964745) (lf 48933166964745)) (lf 131957100478636) (lf 963862690173468712)) (node (node (lf 11611234469) (lf 891794094777647124) (lf 11611234469) (lf 11611234469)) (node (lf 8781650092016033906830) (lf 134148204068914) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 69827243499579) (lf 1080977171206242382))))) (node (node (node (node (node (lf 10872766598) (lf 981902377450422358) (lf 10872766598) (lf 10872766598)) (node (lf 6936768500368374268044) (lf 6272631656766815633428) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465169) (lf 1108019656671526962) (lf 5436465169) (lf 5436465169)) (lf 2056381)) (node (node (lf 96217938927759) (lf 738668412871671822) (lf 96217938927759) (lf 96217938927759)) (node (lf 1098981675520925844) (lf 82470351814678) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 8191327264458147414166) (lf 3473729)) (node (node (lf 963857191877664902) (lf 7748371176069194350600) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12685058205) (lf 1126010965704917018) (lf 12685058205) (lf 12685058205)) (lf 6376054863) (lf 954852740864573456)) (node (node (lf 99517413531813) (lf 747675606019424270) (lf 99517413531813) (lf 99517413531813)) (node (lf 14027399367) (lf 1107976775717503014) (lf 14027399367) (lf 14027399367)) (lf 69826438094895) (lf 783720904101576748))) (node (node (node (lf 1188989886728896521) (lf 7600761199080276983824) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 131403384971407) (lf 81370840186900) (lf 131403384971407) (lf 131403384971407)) (node (lf 8855378520966094717072) (lf 1098993765584797778) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3211535)) (node (node (lf 82209907429036952849055752) (lf 111055640731674) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1107986675685179542) (lf 9003083047152732979222) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 14564384969) (lf 3457359)) (node (node (lf 7969822190145161560200) (lf 945830694041829384) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12819325111) (lf 7305658340891777351716) (lf 12819325111) (lf 12819325111)) (lf 663585) (lf 954852741401444376)) (node (node (lf 8486322021408760414342) (lf 9002749776382260445198) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1053962173398212746) (lf 9003083055948826001446) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 13577380161131920359472) (lf 954858789453594670))) (node (node (node (lf 13624270987) (lf 7526974227183351070744) (lf 13624270987) (lf 13624270987)) (node (lf 3288702993) (lf 1071939182068449302) (lf 3288702993) (lf 3288702993)) (lf 14832804051) (lf 3490077)) (node (node (lf 679959) (lf 130849266532385) (lf 679959) (lf 679959)) (node (lf 12416622761) (lf 909818389160312858) (lf 12416622761) (lf 12416622761)) (lf 67626072629275) (lf 3441009)) (node (node (lf 8117414157133615890572) (lf 9076464693983683182604) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564857) (lf 90166933209124) (lf 1564857) (lf 1564857)) (lf 958569) (lf 963859940924637212)) (node (node (lf 101716168319113) (lf 1071934784022134798) (lf 101716168319113) (lf 101716168319113)) (node (lf 1695823) (lf 945849387216158762) (lf 1695823) (lf 1695823)) (lf 16443416757) (lf 837769597188259894))) (node (node (node (lf 112711552966797) (lf 6420178592157042720796) (lf 112711552966797) (lf 112711552966797)) (node (lf 3691421747) (lf 7748380190965030502422) (lf 3691421747) (lf 3691421747)) (lf 119311441748167) (lf 3522857)) (node (node (lf 116560313417877) (lf 675614712641273864) (lf 116560313417877) (lf 116560313417877)) (node (lf 104466222637226) (lf 111055640870938) (lf 104466222637226) (lf 104466222637226)) (lf 6241820749) (lf 3441023)) (node (node (lf 270367) (lf 6051198666989325418510) (lf 270367) (lf 270367)) (node (lf 118211393167559) (lf 9076743930354720194596) (lf 118211393167559) (lf 118211393167559)) (lf 1925323) (lf 1116982328389730334)) (node (node (lf 8633913990596238000266) (lf 9224480000436622770190) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131406606491851) (lf 945866977925742642) (lf 131406606491851) (lf 131406606491851)) (lf 113643749955258445145505848) (lf 1080966176089964602)))) (node (node (node (node (lf 13355786375) (lf 119857707204698) (lf 13355786375) (lf 13355786375)) (node (lf 25841409253391) (lf 738671709728833556) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436416017) (lf 9224281872839343685702) (lf 5436416017) (lf 5436416017)) (lf 115457138711704186634747966)) (node (node (lf 113810124955787) (lf 88520618557460) (lf 113810124955787) (lf 113810124955787)) (node (lf 31339772796967) (lf 1125982378402398230) (lf 31339772796967) (lf 31339772796967)) (lf 1777753) (lf 3211591)) (node (node (lf 13745439023113) (lf 9076536749378697986056) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548445) (lf 1108000964973576218) (lf 1548445) (lf 1548445)) (lf 6375989279) (lf 89619862372368)) (node (node (lf 98967590576290) (lf 909805195020681230) (lf 98967590576290) (lf 98967590576290)) (node (lf 14564270217) (lf 9076689888258703278118) (lf 14564270217) (lf 14564270217)) (lf 132507192058063) (lf 918828892922937388))) (node (node (node (lf 92919001391241) (lf 6346391609265000529936) (lf 92919001391241) (lf 92919001391241)) (node (lf 131404458745999) (lf 1125981278890770452) (lf 131404458745999) (lf 131404458745999)) (node (lf 133605361361107) (lf 1108016358136594536) (lf 133605361361107) (lf 133605361361107)) (lf 3440913)) (node (node (lf 97316510998665) (lf 909818389160312865) (lf 97316510998665) (lf 97316510998665)) (node (lf 3825655861) (lf 9224480004834669281302) (lf 3825655861) (lf 3825655861)) (lf 16711885013) (lf 3424599)) (node (node (lf 3959676955) (lf 891787499989942280) (lf 3959676955) (lf 3959676955)) (node (lf 12819292319) (lf 9002758795676143108132) (lf 12819292319) (lf 12819292319)) (lf 1827025) (lf 1116982327987077144)) (node (node (lf 22542605918217) (lf 8781397854696597929998) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027432139) (lf 891806189405749290) (lf 14027432139) (lf 14027432139)) (lf 16577896691) (lf 1116988376039227438))) (node (node (node (lf 24740957921293) (lf 8855139800492854706200) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583703057) (lf 6125057705276382412822) (lf 7583703057) (lf 7583703057)) (lf 14564368533) (lf 3490079)) (node (node (lf 1220629) (lf 6051171642093026263048) (lf 1220629) (lf 1220629)) (node (lf 16711622825) (lf 1098969576328445978) (lf 16711622825) (lf 16711622825)) (lf 138003542139083) (lf 3539313)) (node (node (lf 86441664369572614550798350) (lf 76969169600524) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1515697) (lf 1125990074983792676) (lf 1515697) (lf 1515697)) (lf 16040911047) (lf 774708756708950046)) (node (node (lf 828755251310133384) (lf 7748542316153569624078) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 61028197523471) (lf 1098971775352242218) (lf 61028197523471) (lf 61028197523471)) (lf 69827109511223) (lf 954863187500105782))) (node (node (node (lf 918828892453707914) (lf 8855148809891132719132) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 33538661834789) (lf 9076545764274534137878) (lf 33538661834789) (lf 33538661834789)) (lf 119311441649815) (lf 3326251)) (node (node (lf 30238650343447) (lf 675614714251886600) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548349) (lf 134148203626522) (lf 1548349) (lf 1548349)) (lf 14832853197) (lf 734170311808974864)) (node (node (lf 1319071) (lf 6051207674188580175886) (lf 1319071) (lf 1319071)) (node (lf 1035945575865450695) (lf 1125990074984235044) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 16040943787) (lf 810740302842593320)) (node (node (lf 33538124898341) (lf 675621311321653268) (lf 33538124898341) (lf 33538124898341)) (node (lf 122609439662223) (lf 1126010965704917042) (lf 122609439662223) (lf 122609439662223)) (lf 136905641107641) (lf 963880282359513160)))) (node (node (node (node (lf 11208417415) (lf 5756068777307456864272) (lf 11208417415) (lf 11208417415)) (node (lf 91277957943850287122137102) (lf 747678908983590932) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16174948559) (lf 9076870049835984470086) (lf 16174948559) (lf 16174948559)) (lf 1056895)) (node (node (lf 7600842263877932630150) (lf 738672804677034006) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 65424633258007) (lf 9002920917566147346454) (lf 65424633258007) (lf 65424633258007)) (lf 5973401625) (lf 3424585)) (node (node (lf 84628054252200188107194376) (lf 747672311913824264) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228341791) (lf 135247849914394) (lf 4228341791) (lf 4228341791)) (lf 14967070879) (lf 774708756306296856)) (node (node (lf 161631833489447) (lf 1107963581577773070) (lf 161631833489447) (lf 161631833489447)) (node (lf 1486237360290627659) (lf 9002920926362240368678) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 8855513644349823500462) (lf 981879287706239020))) (node (node (node (lf 756688309946753158) (lf 7526983229984559317008) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 8781505959783715651726) (lf 738672804676976662) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 133055538430163) (lf 3408153)) (node (node (lf 7674638256168252850312) (lf 111055640870945) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825639465) (lf 909817289648668698) (lf 3825639465) (lf 3825639465)) (lf 16711884953) (lf 3408225)) (node (node (lf 85837127663781805736280076) (lf 9003083039456151584776) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516129) (lf 765702103586127908) (lf 516129) (lf 516129)) (lf 999920078052524192) (lf 774708756574732316)) (node (node (lf 57727112224777) (lf 7453250295785603809294) (lf 57727112224777) (lf 57727112224777)) (node (lf 13758980237) (lf 1071950177184923690) (lf 13758980237) (lf 13758980237)) (lf 16577880275) (lf 900818892459933748))) (node (node (node (lf 86321394720907) (lf 6420178589958019465240) (lf 86321394720907) (lf 86321394720907)) (node (lf 16174686383) (lf 7453223278585886048278) (lf 16174686383) (lf 16174686383)) (lf 1761367) (lf 3227943)) (node (node (lf 46732801187861) (lf 639585920856735752) (lf 46732801187861) (lf 46732801187861)) (node (lf 32439015923739) (lf 891806189405683738) (lf 32439015923739) (lf 32439015923739)) (lf 138003407855819) (lf 3449251)) (node (node (lf 122608365592727) (lf 9224137725765430362124) (lf 122608365592727) (lf 122608365592727)) (node (lf 1671368) (lf 9002902910864219226148) (lf 1671368) (lf 1671368)) (lf 15503777959) (lf 837759151492251678)) (node (node (lf 32438747504683) (lf 9076743918260092289038) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405666967755) (lf 9224443987032766529578) (lf 131405666967755) (lf 131405666967755)) (lf 136905775538359) (lf 1116992774085738550))) (node (node (node (lf 43433863553039) (lf 747672307484598280) (lf 43433863553039) (lf 43433863553039)) (node (lf 64324987412501) (lf 7748398205363540017174) (lf 64324987412501) (lf 64324987412501)) (lf 122609976631447) (lf 3522863)) (node (node (lf 5838725143) (lf 9076473698983914684424) (lf 5838725143) (lf 5838725143)) (node (lf 4094074925) (lf 108858631045146) (lf 4094074925) (lf 4094074925)) (lf 1810645) (lf 774708755769425936)) (node (node (lf 1351843) (lf 7305586271203111387150) (lf 1351843) (lf 1351843)) (node (lf 1035945575865442438) (lf 9224471005331995918372) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1974445) (lf 918826693899681832)) (node (node (lf 97318390292645) (lf 747678904554307604) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781587041621250719886) (lf 1108000964973576242) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 136905708208312) (lf 112161125810252)))) (node (node (node (node (lf 22541666230281) (lf 6862873421732043227152) (lf 22541666230281) (lf 22541666230281)) (node (lf 131403519221903) (lf 9224137730163476873236) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027432081) (lf 9076743951245441122378) (lf 14027432081) (lf 14027432081)) (lf 3449251)) (node (node (lf 82208726765350394861289480) (lf 90162369667098) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 135802505322647) (lf 9224317875248083648534) (lf 135802505322647) (lf 135802505322647)) (lf 8120901705) (lf 3293515)) (node (node (lf 119309428007063) (lf 9224119709167897591816) (lf 119309428007063) (lf 119309428007063)) (node (lf 8523341879) (lf 1126030756914511898) (lf 8523341879) (lf 8523341879)) (lf 778333) (lf 837759151089598488)) (node (node (lf 100617059360903) (lf 738668407570071566) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410416455883) (lf 9224317884044176670758) (lf 120410416455883) (lf 120410416455883)) (lf 1974385) (lf 819750800632234030))) (node (node (node (lf 9597722763) (lf 6346382606463792283672) (lf 9597722763) (lf 9597722763)) (node (lf 3288719401) (lf 891795194289274902) (lf 3288719401) (lf 3288719401)) (lf 12544308438262711230484) (lf 3375389)) (node (node (lf 417813) (lf 1071965570347876385) (lf 417813) (lf 417813)) (node (lf 12416639157) (lf 1098968476816801818) (lf 12416639157) (lf 12416639157)) (lf 67626206978123) (lf 3244399)) (node (node (lf 846764701413179532) (lf 9002650696090946486284) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1056825) (lf 9224137738959569895460) (lf 1056825) (lf 1056825)) (lf 1990891) (lf 837759151358033948)) (node (node (lf 89464347826477860678565896) (lf 891790796242960398) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1712333) (lf 7748542331546732412970) (lf 1712333) (lf 1712333)) (lf 16712114419) (lf 981883685752750132))) (node (node (node (lf 112710479093899) (lf 6715398552731947221016) (lf 112710479093899) (lf 112710479093899)) (node (lf 11879653521) (lf 9076536757075279380502) (lf 11879653521) (lf 11879653521)) (lf 65426780905495) (lf 3375401)) (node (node (lf 117110136348821) (lf 666607514997129224) (lf 117110136348821) (lf 117110136348821)) (node (lf 94905178124558541550665754) (lf 1071950177184858138) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1126020867820241098) (lf 3416479)) (node (node (lf 999903581619609750) (lf 1125976880844259340) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 47834058006599) (lf 9224281854147646013476) (lf 47834058006599) (lf 47834058006599)) (lf 62129453998121) (lf 954852741804097566)) (node (node (lf 96218878664843) (lf 9003083042754686468110) (lf 96218878664843) (lf 96218878664843)) (node (lf 131405666967695) (lf 1071965570347876402) (lf 131405666967695) (lf 131405666967695)) (lf 1112522164304265398) (lf 927843788759089210))) (node (node (node (lf 1216014783430770703) (lf 675618011645919246) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 103915996881045) (lf 9224137731262988501014) (lf 103915996881045) (lf 103915996881045)) (lf 135804653068487) (lf 3391803)) (node (node (lf 118208171548823) (lf 74773770223624) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685107373) (lf 945866977925742618) (lf 12685107373) (lf 12685107373)) (lf 1810589) (lf 837759150552727568)) (node (node (lf 29140078370853) (lf 9002686725987477143566) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259986953) (lf 945847186716246054) (lf 57729259986953) (lf 57729259986953)) (lf 1957999) (lf 981877088682983464)) (node (node (lf 11611234445) (lf 945837291111399444) (lf 11611234445) (lf 11611234445)) (node (lf 1712209) (lf 135247849914418) (lf 1712209) (lf 1712209)) (lf 16846119099) (lf 1117005968225271886))))))
set_option maxRecDepth 524288 in
private def p23862 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11241ad4d198b7210e2336c62b0cd9345e06680c715013456178868a9a270a640cc4d1187160d62687c38706e5343620983569a17193c1a14d09841e0662680c6a70d69338e1ac8357094a13d429b4a55823200f236fc2a30daf0b0c08346cb841e076235ec1c5031109fe13f818e843b154410e81c103491aee22c845d14a908b611681a48d73046407146b7806202da320c4ef09b513260b384c8849305a432041f5849207d213dc2f904f5102616086b6870310241c0468d82d6338a2f3c6190bcd04de0b48136826b05a409a413982d204e2308c6170c21184e30b86128c1b185c306460f8c2e183a04fc16d013d02860b680a08bcb18642f240a782da029a051c16d0145168630d85a08b4f186c2d3411782d6045a089c16b022504460b58110822b05ac08a45a38c36168a33bc68d0ced1a6635d86988c9f1aec32746a78d961a9a357c6d70d5d1a5e36b86968cff1b7c33f45298d7a14a235ac6b90a511a2635a852886871a241a146878d0e0d0a0a6c1670299053e0b3814e814b05b4052415182ce0542646c515191933d60ba8cf499df05d46774cdd82e6337266bc16d19ad166e30d859a988300646204ca982e232a2653c16f194d061e1638186817305d405c40b382ea02ca05bc175016d02d60ba80b4828305c40a0413f82e204fa0a2c1710289058e0b7816282bf05bc0af41e382f6078a619c61b1865049e0b98126824305cc090412382e6048a0d1c179034506960bc81a4834f05e40d341a982f206a20c5c177031506260bb8188831f05dc0c7416182de05820f3c17b03cd07a60bd81e883cb05ec0f24cf380823402674c17519e51b560b98ce880cf0c2c03346618dae1982345c3430a521b5434546818d020d0a683c3430d1a1a2a1f8c54f07e2341600a837687fb00fc054806c87ef02a4049423987fa14bc1fb4235846a0d2411c4cc382f6330a681c5b90a8934060bd85691a011ace63781988c571acc31546d3876e0e8a2f1c00d000d17562f185d48d831b043694d0183fe079a368c3650d1e19a2349c69303311afe36886be99ff182c36886bf0b1533f6305858a98a7314c0cc4cfb876a0e8267cc28d033133de1c883568b8317042a24cf584b602d2679c42504c602da646c413191933c620d84ef0a6d169630d85a499df108c05a4ced8b8e33ae27b8608828f05c40a34ce982020b0c66e4ce7894e1464358c4150a6d19462b1859c870312641c044c9829a1324358865099cb15ec1ad4ce3892e03c408942fb82d20bec027813899c309d413c8a2099bf16cc226843699bb12ac0914cdb8082001a66cc6cd0c671aec3194cd7849e10440514cd587160d5a323c6bb0c8d334e2d7854499a30e2c01e4ccf8a7a001a666c1790aae31da665c5b31871188e31186509993317c2d34cc7871600ea662c54f0b25330e00486da99830ae40b484a301a2044a331c6cb0cc51a161a181150d0a18e636b8638997f1a141a14ca5994a0d0a65ec16b022e029c65dc6390dae18ba31ec6bb0c7932b60238cac9973081c65bc177000d1b8e08081248c6314a405186b90c43188431846b18c461ac2324c6e30c9132d60e2818d82ee0632659c45306b518d6311863484f705a413d46c98c421b22658c083000d32be34b86d70d8d32b600980068ccf188c333459b849e10442d345998b3614e42cc46db808a001a329c54d0b2518962a78376804f009c32986db0c4932ae00c8376995313cc0a24ca786560582652c61f0d0919063208138993b129c64e4ca3894a0d620fac2f303e9327e2948c9f0c2132862948c63193f1b8435a4c9d882a0d9c1c84c9b8602050e0b88142993305c41808c97864e0d4235bc32d0d6d325664584d8986b0d3c1a38c34992716c42a24c8f895a1152642c4150a2a323c6428537073e3246256835a991f13b4277835a991b0e7c1fa46838d060d0a642c415190a14da645c433086a16e426e4c8989620d6263fcc7f0685321e0bb8179039105760b7815c990b0e241fa4a1b8526286a641c5b50bb51b5631186bc8d6f066c150461f8c3e1b52320c5290c821b7c35b4c8189fa0d6a033c17109fa019c0a246ab8dbe1aaa0fac4e703e919d629683f483eb07d41d586750d471aec3514c7f8d021b8637186e098fb0e7c26c4b5f96d2130c5af467b896617da321c5650af909ee09c827b0c861b5c33d4187830e31ee182828498f312c463a415b82de056a63bc5650a8931d625a8358988f0c9c17346dd82ee09f40e1818c83b70e6462381da824b05cc09246278c4e1b7434e4c73876a0e8a638c54f0a8931ae2b78c6a98df01fc314c6570da218a2636c571074d185630b85090c2931ae2a6854498d311e421c467d8dc619f2633c54f16d5319630b850d0c29318e30b861498c31b7c3204c5f86861b24365868698bb112c21b46ad8dc61ab262dc281031d1a4e34983608d2b083c0ee466f8d2a077430ec61d0cdd31661ce8c57988e077262acc4306c1197630e865c98a719741b2861d0d29314636e8626989f11ec00c810a8d271a4c359865a989b002c0034c4b84220762624c215033119e63608678988f19b434fc6b30d3d31161ce836518871a3c34e4c4188f60dda61fc011000d30f601f8c3b8012001a347c6dd0d1d19ae368866a987311ec21c4c378cd2195636e8654986b05e40bd823098671034126855f0b49) (q (ReplayFast.packedGroup 6 0x57a721c225035139062958531090d38fe034806d09fa050a6a1c5151a8538f623d83748c830e9c1d185130c8138ee142830701c538e617e82848d17059c34543c1878202c40364e3786060b9a6cbc3a71be2365a71ac3310b3938ce28b815c9c63263c4c983c9131938be4ba897305ae25b24b5c9c704ea277a4b4c96912d609cc4e4496984ea09e44b44dad9b5a0d426fbc3e3074e37dc1d146c189da13d41d245d583620a640cb86c10ba938b625580e49c5711e421a4e2999e20e9a713c4ab06dd387612b82308d17185c3454e0182d6380231bc49d0c6d1a160b58684999305b46644c9f82ce327a0fac40b03e91a1e18986869c1b05b47064bd9838a2f62341c2f10d051ac635883a29c27104c70e44e1849e1382121c2431c2537961608de482eb0ed40ba41e38ad2078a707c4a31c1d381e2088e069bff004c6ff41cf88a60d620e6c1cf069e0732712c56b0ca5377e2518dde9b1b0b0c6c64d938ae2364a6cac5b51b2933460078cd082df011c0b74dbb8aae36ea6b3c5571acd388e1688d849a3f12a468f4d3b896a34ea62dc17718b538860fe818e9c3f106405a4e1d882a0d5a332c3850d32199270dc3cf042a314a70cc349069e0a82270c4110146336470344df89c214ac26f44f189e2182270bc25104613856102818a8d0f0bc415786869c2716142d24e1184a60cb40cd82309c1f0af42f34e0d85e6091c683463781a6045c21f86ab0c6d1a1625182bd0d09332612784111991078e0fe81e29c170a543e34df980860e92669c569009237e22a6c54d19a531a62db8c689c130fac6f64e07849e168a1dec56700860ef41d2488d817e2232702c5671bf1191622485b3086d029e32280a69afb14446be4e03809a029a700c0ef0566342c0a844f389e6050a6c8c4f31b2121a60b4816d02ce2084018886890f312c409348779c0221e40d888769c0306bc0db88b09bff088c0d24dfd842616226fdc03d016d36d62b98db49bf30ed41d24df78c4a33c46944627879a08543134df586ea10541bb4df3861a0944103466d8cda07726f8c3a508260e9a6f7c4170b5936861028de7078a36842be4d5b8716356a6f6c56d074d05d66a58515074905be0ba816f002a0f9404a463f826a0534324863e9bd71444192814e9ba310646e84de9858e0afc0d34de7840a063a6bcc4ed0a2635e26f2c2bf0319378e01e8037094e108c29b4cbb849e10442d2448d857a128c08a8cbb0149122e246852d09153786039832102a1377e15e85e49bbb0edc1ab4ddb895a12941ba4dd98a5614cc1fc4201840608041a84ced861233b26ebc04707ca0e8a693cdbf1a4e16b26eac2571b3a36fc6cd422d802615441164dd38ada0fac1d14d65802e0a740d44beb884602da5ecc00d17b20b240c64bd9806e33bc6b249c193822fac1e683cf17b12fae5f583cb17bd27064e389bf079227026e8c255011602d26e7c4b31b9b12bc1ac4d6b8ae60cb41938d6a9b97129c6514dc999ce14641ac84a50a6d1ac61ad83a506ae12b428a84ed0d6133c62898cf09b8f0b0c1504dc58ade07926e1c4fd028d37060c782c70315071e0e3818c9b37006c6cd4dbf884216b26dec1c5060b062c182818c9b77006c1bb4db983f636de184818e9b6b01241d14db3895217e269fc5571a7d36c628a8519087136be26b8d189b5b07a417f81e484bb0864130825d034a00040f24cf1894e33c26d5c3cd0739175e6a485d70a89040e19781030a36058a6d4c23900360cbc28e823907f2058c2ab841502060dd2313c39d0c4e01fa6d3c51d0b39369612c82ff06a1368e0ba8173001a071401b4da1861215d4676835a9b3f15f418484fb0c11367620b859104ae16b26cdc55706e5366628d815c9b2f146429b4d958a9a176a6c9c4d70749364618581429a3f176468f4d8f895217da341c313055e1a0a6c6c0fd0245362e28d8103065e057a6a5c3b51a95362625b82d1024d361e25384b50211361625b85f89b070f141ab43bb89de13d421b42ed8ada010c1dd83a285d70b6416e89fa85170bac1a282ec85130a2c1a582889b0316b412b81f903c932b60bc8cac9aff0f941d34cdb82f6336a64fc511064a327a6bec3250c251a2e28883250d1535ee37086129af310b426c4d77885a0d6a09bc13719ae191631086449aeb0b740ee4d738b4a33640524d71879231526b7c44b06b535b600d81a68cdb19b403f4d6b809207a26b4c3790796315662a83989acf006c1ba4d65801a071401e4cc7801e331a62bcc570731358e0d881949ac307140c546918d220d826afc5630a89357610a81949ab7003c1ba41ff8ad207fc02081e49ab31e043c285830ed9355e3d885810f59166e2cd8cd919ad355636486e89aa707146a74d518ace1b4e02186d29a9f00340d24d4d8d4e1ba26a5c5670745352616285f68167000405a80b304be00f26a3c141028a0c1c0724d458a6214b425884ab1929350e27684dc9a83011c0034d3f803606a269ec33102c134ee01a82cd024d34e61c483589a6f0cb469ac2c3054534ce19582e69a6305dc2a24d2f853225d2696c2e70c0134ae182825106a134a62a783728d831b0432c436388b20d8a693c41706e5349616381d09a4716e421b843508ce1332690c3db1a1d347e16285f485571f44153c2ab068e0a9a68ec44906b1132628284c8899b133426985369a37) (ReplayFast.packedGroup 6 0x5b40b3882f03760b0c02081d502ca075c4188e11105a02cc06c80db027620cc41c8ea302fe07d441d40b382ce05b40ea882f03ae20c4708882d01660c1c4198189081902ce27f814280bb06ec161816d02ce0c2c03380b30de63ac402e81df0a6204f4626812283bf05b40b386f30286036c003802d06a906ee0b5816d02ce20640dd80b3861601840598533028906ee0b6816702d6206402081d506820cf419b852302ca007442a81df10b6075c42b8e11065a095411b823110a615fc0c8859906a20c1c42c817f0376198435e889f0dce0b74309885c8b33059c0b5885500820afc6b08859081b05fc44f82d71159077e02081d5175502ce0308cf480f7018c75740419142077c03d8041008a1034339816702d605b440c884f016614cc2cc484f82ce05ac0b6881919de0d347584673881a228403d804500820cbc0b086298a5616661878144881b228403d8045008201240ef816b02d205b40b3883d102e0cbc0b088a910a214bc28e884f016a02cc424858104aa166444588c107960e2c45f41f9815207e219cc00b0012056a111c00900160cbc0ad41ff806e0b045cf407b80f622840bd8c3b03f30cbc626815a80f707e403d816b03be05a40b3883d06023ac203dc16b03be05a40b3883d060205b440c88a106820cf419c8165051a007402680a9015e01840ff8c991732215410482c110b2379c0f988530ce605fc330888503760664314807a83f3077c450856919e6079c0b5816902ce20f41858eb083d30afc0e341df9142059444a822303be0d141a48d6b065a0c9c0f4852502d2059c00e8041008a07e401788a91c3e02d42cc8533028a21a4431886f10d6219c439855f0b06230444583cb081907e60b4816d02ce3ac441041df82ca228444a8223058605a40b681671986077c4108897061607e41a84897912a05b40b2822302ce05a40ef882101b2000408c889702da059c0b28895044605a441080db02320b0c6c6803506b1225e0b68167105e20cc20481e1905a06240bf88970186227a0efc0450082000444a8119058600bc45482a11b1a08640f081df016a36b620f857c9b3f107c1ab4d8d85420a942aa81a49987178c45088950232371a111c119065e056c1978119058600240228d8d1986394411182a09b1b0114004832f02320b0c29c82a102be088c6ff851d005e025a44ac895065e363407e852d02bd330e0228087015636b244ac2c302f605a40b38d9f0962048c0058ebf005e3af443488631986001c02088a910de157c44a48a9884a3a9244ac895017a22a2448c891017a229275ec17b1d793afe0bd816902da059c4108ebd800e13e402081409d7712dc6a44da9860e3aaa6cfc17b06b20d6c1bc802d10d213f4003805f028134fe22980e4973f0c2c1a88259173d325e1df835697570c046234b9f84b600da45ac5571aa5228645a80c911411b8e16186e297330afc64b4b5f842206522d4c5630b52367a115c22b1ac9273e07080e509f2051206ec0dd024515be4c889cf098e276212ec56f0aa209742ca4ab796be2b0c55c84c1156d2d7e5af84c7098a2d6211cc2391b52147469e8d3e972b2eac56684c717292b1e5638b9f1592131c5c84ac7973213142608ac697332e645694e998d823a621cfc4ef073e137275ccacd029629aa75bc2c9020907de0e081f69ca3394404b4ead85e23ab20f4c56903d13ad600981a29d6710942d64eb189fe0512757c4fd02893ab615b86809d5703640a14ea98a3a02240ae4ea78cee1bb2752c263016907de0fb818a9d470cb412b83509d4312cc2f84e9f8afa3a761868cea9d3716cc22484349d3312946cb4e9789da129474ac5130a6d3a4e18482829d1b3a341ac4e91865e0a8a5bcc4b705a217da591c17902ee2c8c2a48b789d1f33c41d98ce7074d3a361ad8cf1086d3a2e28a85369d131edc3dc835f0f79178e0bc85e29d0f083c10a8bb69d0b06bc6ae4e8385020632700c31d1c0118de27486369993186c6644c9f8c2e327a6a9c00d1aa52f661a78bd89cbb005472e4e438aa2390a121c405048505d62b381749d03083c4d24ccf802a011c6674e27896a389a73fc2c9050939f6153879e9cf7019c0734ccd8b62333273cc2ff05cd333e667816e9cef07f462d4e7587c61892612c4c3184931de0bb8c769a0b14642ef45af82f616ba0b7c04707ca00540b74caf8a26136a33ec3e51a0916862a58bb885c319f4170440d881a0e0c65785a098d715b42a645af8b5e31aa739c4c31789303e2628c0e99270b0415145658aca324a738c1eb0af939be32a8c489cdb07ec36e83509cd70a546244e6983fa062a5ccc4c31731368e6cf818e994b32942f24ad1852e2b42681c56b1a0505be1b9816f06ed07ee0fd827e9aa7368c6a94e6798c638a60a886238c461bb20b7c16f07ca38a46eb4de9898e0e6a6a9cdbd1aa607146b081a7031a09441968de906a1399616c8ad29a5737a46954df78ada37da568ca4b05262b4259fc2d705b62cfa731c5711a05398613b8b5680ff085403f4e5f85fa0a1a706c29914590ac61588e0c87bb0fbc1ee85369cbb11fc1f783769cb70cb41184e598526312272bc2db1779395626c86009ca70cac0af4c4587963112728c51d02bd393e01b8cef007939360d281a90582074a725cb47036a2c92724c38f06a9391e12a835086cb116c1b24e458662))) (q (ReplayFast.packedGroup 6 0xac0b4816710ce00fc0b68821005e218c01480ad015621a403882c30a4e149419e83370a46007409f8587015e172c63186e90d4e0f4c1af886d037617642f38870815f016c1c185611d7621c202dc35f10da0404153404382d2059c43385270a4a0d0419e855f00b606f4108804280b719843638c330b0621ca014c03f00560104293834102d205b40b3801d0052016c4108869005e22a4431886f0abe02bc4358e1f1ba2096c43388650162198436385a681630d0419e81bd037e083c0f8887a815f059c0b488730abe149c29283410b02010e2d280430d99015e2938341066e148c2c085a51aaa184a014c03f0052015c19780fd0a3a058a02bc029007e00ac0b4816d02ce20844348733005e02c4057886300ae157c2b0886f00b321c42d6858f096e16342eb405782d200ac0b3803f02da208401780af10d201040ea801d00ae064472d8867041e222202bc16902ce218c293852506820cf433281bc80871a641c24029807e0b0c015804103aa05a40b6816700ae040c014802f00b2218c436803110d206ec0218d291b3608d446388b10422219a021c057027a05a40b3802b007e05b4081805910d621b42558101005e218c05780b1058601040ea8341067a0cdc291801d0376010c0c8813f037a0cb40b282368377158443885d91b1d05962bf832d0cbe1b844398c630b960a9209fc16902ce218c4338d4f0aa216b443785850abe231a021c16702d221b40ea8e5b10ce010c44080c310fd010e0b283cb079e083c45988af00860bb474a8dec82072084081882880af115c02b803f005605a40b3805b10d221ac1af813d807e04f408c8890827b226406188a480b700fc02cc32f01fa056a02bc03f058600ac007837106ee36ec1bc855310d20cbc07e82a8807f00ac0b5816902ce20f4197803f02b600ac01f816902d6059c41e832f0e2205b440b800b000e015c41f825b00b2088a02bc16b02d200ac020803f02da205c0ea80570846016c05a834d04aa21040eb8c471085016e0b4816b02da00ac40b800b0e22059c41e803f000e0cbc02d804302c2211c28b851d109a21241ca88a7019222da02bc00b02d605a4015871102ce20f4020803f0206212c003816d102e0754422803d04be384442081d71086329c29785170a3a02d4426884906e2016c021835f108e0e5445e403f82d205ac015871102da205c0b3883d00120204003402b807e00ac1978165027a0afc183835100ae02ac0b0852b0289015e02b802b060e05ac0b6804103aa2eac1978165057e0d4409f82531d4600dc006800b001208d40b182a90a3a158c329413f83ea07e209ec057005601040b5816d03d204f409f817903fe0c0419c81bb067207fc18081de867307fc180834d03d204f402b803f00560cbc02081d502d605b41fe8e1106710ff602b803f1c9d04fe02b803f027e0ff409e81e900ae00ac020816b02da0c040ef86ef037706ec0fc41df827a07a402b802b03be01021fec1e900ae00fc015832f008207540b5816d03fe0d341808e5b067307e4111c0b50a5e05820ffc057007e04fe4e7813e83bf021c040816b0312077c00341f9903a206c0eb881e83d3015c01f802b065e01040ea8165061607a40fac339173d07a61a781e9040d06ee046800680af00ac19780fd007e18a40af403f80560cbc01f82c301fa015c0a0c1790541015e015803f01fa0cbc61e815a807f04f40b5816d00ae02a401f86ef000d015e09e802b008207540b5814100c2015c0578bab031207e42f187171cb606ea0efc7170377075c38c41898e3e001a0a0c13d00560cbc02081d502d605940b681ff006e206c708881d03ae2eac40f413d844600aa09dc32d1c8d017612d8206805705b40b3802b001204f402e8141031202a4049882f04120944185813a831301040ea802b001204f402e81410312059c09f830b03bd06260b380d903be07d4185825b00c200bc0c682068283017409e802b001201040ea816b02da059c40c885500c202ac1858cb880bb04f4015800902d6059c0f5805d02821c4c0034141860e0364755813f09fa0ff202ec13d0056002402e80a903e9017609e802b00120624206814101b607d4018805d037507d60b6816703e9103627e84f9031204f4015800902da059c0dd81f58de6001a0ddc03106a9062609e816702d601040ea8bab10b6075c42b832d1d620d2c42c871303d6313415084090d7a1034429413d805600fc059c30f1d61017627e814101b60d62015c1bb005600c405980db00ba015c1aa841f00f60d3405a405d82ce01740dd802b005202cc0ef802f01b2062408c82c30082001c2f187530e9a38640bf8c99113e22b416b81e0816706ec015802900ba0b0c02081670166015c0578c99027a07840eb81de83c31d5c00341df8e9e001a09ec02b016606ec0148057015e0c3c09dc2c302ca059c1a8832d0ea2001a059c13f02820d3429980b4805700ac059830f027d02ce015816d02ce017441781bb0082075408c80d901b602cc708883103ae20d41808145027613f441b40b382ce05b441981e1105d00ae0b6816700ba20bc37981bb016620dc02f813d0232036441980070056078209ec16d02ce02cc41b805f09fa0174417804103aa38fc64d8345069a20d40eb88310bc608c2059c16d02ce01040ea80b3175620d209dc3a9006a0d52059c05d009a) (q (ReplayFast.packedGroup 6 0x1f1c06485fd164121be0ab82b110da05e42a0853d0b3a21c44e689cb13c21204108886e90e314f42a081570b3a0ac44368179041e1e941e68c17180a1204437c859054e0a4c3cf4157856221b400185410a7a0ddc4e6820f02ae1e941e6859d182d055e158853d00060ddc5f18157018a2a42158c873056205ec0bc82350a86150429e84570a26146c2c9825704620ca4300839d079631143ae88010fbe17f40988b20873b21b44f38843132d0ac60bd817910e608d42bf82090a8621dc1e587f9056210e43fd839d0986116c525815782f605e411a85410a7a21c40ab86cb9c3a164a1cec86d17ee0e7443881490cda0b5c587439d97ee05e4153886f15390ac61e582090a0221b40bc84bb0a2e31641ce880110c61d7418b869d0d42185c63182a718a2195430e86ed0f9a01f40ca82b10d9521de0bb89a910ee275c42e84490a96279243bc0cd139521ce43685410a7a21dc107821110e521de2a0853d0f4a0f2c1e488738b3a2782435c54310d511162a18445086921c62a0853d10c61672437c2930f9921b60bd8177167a15245e8486b895a129c21a486989ee000c29e83751a521464433c3db07a521961e2835a90c7000c0bc81071a6e042a42ec543086a144c21b485b8a86000c29e847306ee145421c485982ee297c2a48aa490af150c28b84391496032c54e485382f205dc00e801f10a5215606d8c9490a707343b7485181ae0354388484f82ee0b24749484d800600143f2812b03c1212e0bb8179039921263c087830ab61dd202dc05b02c120a63f585870f4113de27b8828816305dc058884782ee05ec5a78b3f1585211674389c69087131c16e87e490832ee413c8a1c907f280c1398aee87a310041ca83d0907b09e416e87b4907705e40bd8251046520e672d87aa906f09d43da48359ce62f2a419cad909822b6a418c17b05150e061af8380905f20ac4af82d712a120ae16e82d9129d20a61e1835a904f01cc39c466b82f619ac56d4825809e01443c7482385ce06223c4c17702f207343b587170f321e4c2a187890b9203942de80d50d4a28440db8a349043245c49a8295125100a60bc8177005221dc45581b510e9207e12780a4903b0d341a782869037112c0b848198a2a0f4a40bcd130db7052c63746d98a2a13b422083dd07a60ff468646c780020ddc35ec53b08690ce6083810b09620ce2358c0191c791aa608c810689ff13fc18781428d4b1a94482890d04ee236a352c6a5125a09e446f46a584ea09cc47146999266242413a89288d2f10d46a184388d2b033457546778b6619ce22481708cd72c4416c8ae88ccb1f34003416f8ae205ba0b8c1710869198e1ad8359075235a2330c415084238920b8c1711d19197e0b88d2a827705c409d41bb82e206ea055c171015518a60b88ea28bcf05c474c45d782e2365a2d2c1711d2d16660b88e8e8b1f05c473643dd82e20f722c6c1711bed08060b882008a6f05c46f1452b82e233c2293c1711b4914960b88dc88a4705c435844f982e2338a266c1711a45113e0b884cc881b05c467343fd82e232121e9c1710a6d0d460b88350877705c41cb83a3074e0d4c74b836e872f0e1c1c2c3ad06ad02160b883e101090e0e0238e0886d3185c18f8cbe86831afc33583cf042637f40ec859f1ce10cf608383398586049a11bc171071611ec1b883750a7608dc1ac8c390776104c2208e8a866f0a243da42ed876a0d6a154c5530bb508de1b48356845b011c6e942238ac631c20fac3b51b25009e013819683bf05ec00886da83b707c40ed41bd8b5a15f20b9c1f50d2905c60b988a302e2032c45c417383be05c60de817102e6112c07141ff98860e5a0fcc3b506ad077e066817102e602fc44980e308a6077a0facc371a1107a62b18d3083bf23142a388c283ab16e463b41d3878a081a0dec1bd111e02f445141bd819222320ddc44f08a214da0d4c2cf04b207420b4c0091a8105962588120827f06a400681d2827b12ac258843481bb12c406e40b185ba02be16c8ab281571294042c4f70a6d02061a383450505016e197810902b9016618486088087057c0b08011021101060058104807f036c66e402b80562bcc6078c0c805700ac60984c715e900ae26184c115f900a601f82c300820cbc07e82a1007e010407e82c3065e05040148009000e064401f804101fa0cbc014800900e20b0c015852706820cdc291816902da02340478081104636344138d8b105200d4412882b06be161c1e982170cee1aa2020c029001200ac0b4816d02ce20843998cb102d200ac0b3803f02da20840178863005202b4055873310d2002403880410a4e14941a0833d0a460074433804310de02c43528059015e172c09e813f00b6021209fc22d0b5904f6399807107061a6c33381bd04220f4c0424059858606ec02c85ad10da21ac2bf810386be0f4a057c16702d200ac014800902da208439980af010b21ac0428006815f02c4373802b02d2059c433803f02da20840178863005202b405588690082149c2928341067a0cdc291801d027e04f436c85e710e202bc34d8667020502be1c180af06be1764436413d8cc6040e0de821118c621ca058c16702d200ac00e8041007e00a4434816d104202b40178863008621bc055810310d602c443941038d2e05a40b385270a4a0e1402cc7330ac20162058c6970c3e) (ReplayFast.packedGroup 6 0x5dc0bd82d106960d3c35d824906fe1c8c20081d30e2d18de011872088030b3c16882490e2a0b2c38d817f03d61aec37780050696170c07287271c7e1002273c88910f5138e50281b5141d100627b8177028e1c44428804f12810dfe16886ef059e1c54165871b058a1c7402084f7000a05dc156834b069e0d1c1d485c301ca1c9c31b837f0e2e01b40bf814710a225021bfc00302f200140bb817b0aee180c39682e90312099418982f110f633240db8e4a84931aec02085ef02ee05ec16782cb05a20ab41a5834f06fe10043b787790dea101c44682070ed60bdc12384e30eee014c2e1876f09ee03943bd8147093a0354273873510fa0922271c4f7000614f420d83d307220d4c1bb877b0a56146c24e877f0e9a1e14271868a911b0b3c20087790d761bd4203888d078a1dda446c2cf0dea0b2c3b782c50ee205ac002817b055a0d2c1a383a900da170c30185770ef60ba43c0849d09ce1dcc30d824f1125100644686bb000a0b2c16282ad06960d3c1a3801f0dfa1c1444883c50e0601b420085c30df605ac0bd87070c0615dc24e84e705d21c2c37f861b049a224e1898d1491231bec0bc817702f6081c37b817f1c96099417386fe911b1aec16582d11a7e2232447c7d30f7e09943f2488d808217ac16782cb058a0ab41a585c3111a1dc43b7877b1112035446f488d82ee21ec4478889111a1f3c06a88e10362236a447c87b09ee05e43d986fb0f72223c3dd84070496247446e849d052e034c08a873b0c76051c3108e02911305dc44682951112243a446c17902ee240413988dc90f705dc43d437f8d7601042f58177059e0b2c162835908a634741bf87c90eea1c044468821112206c4482437f86fe009401086f486ff14f40018373111a22441bf8549125122460bb888f11222224139877103622382448c8db0182241a447c1770f661dbc41082950362243a446c17902ee24042a48916911309cc14a88e4904305e441048858362237243dc87b1209220617387da8e03007c012870090ff05ec47c88f111da210c473482384ca208a43dc17910f50dfe0bb890516820dfc5a3487b922206c4494487790b60f4a438c76d02fe1e1a437c293052a27ca418c771004a1f2235dc0410d76107c1a783c501711e9e3b880f30ef91e4e3c987d101de1d823c9c0f101e61d523a2c0d501a21d1231fc2f5025218fa35dc5c306b501062e180408c6f13dc0bb817b009a081c0a3871700aa1c422dfca6314de116453340418bde0b4416785eb05960b14020835a89171c540c9871884f71e2c030873c8083039427b8003007a00dc21183d310ba00742dd817702f60ab41a5834f04f6081c6e1838b0916010408485bf10061f3c3dd87930e4e1d1407980d102fe27aa2dfc003021205dc2df86370e7a1cdc39d874702fe214407989ea8b7f05dc38d87170e5221440bf8a130d76283213dc4f7000600f401b842307a616ec156804d00ca018c0548c3501ca2174001803d003a05e41c5848b0082042413d87a70f9e1eec39388030e8a064c06885be84f7000c084817904f61ce439e873b0e8e1c440c988510b7f03cc4f6427b89d218dc38d871710a205fc13d448b8ef61c5431b87348083146c020848a8b6b0d2c27d85b5083612cc1e982cf058a0b441a783471d42177c2ba847f0a32146c2c9839104660f1401b809919dd16d62df8ea10b6a182216ac2d50a2220c242bc179192520c616b82d90c47053431186108cdb186c1268680873b142c288880c86cb123c25884b70f9e1f5c169c5bd05721792158c17701b20a0a0eec00303ba147428c82b10cda07741ce83f30a2a147428c82b105a6150c21c886d06ca0844337c0cd18510e760ee85150a3a146415882d310da150c00181790a8219bc085810706ca0b0c10782a3064e18041ce466f85622162336c10b10b10d962a1800302f21504153810710c60b0c15183270f42180416b82d916410b4e001817910de2a340858107064e34d2158c1dd0a3214541e3886d02f205ec07582a705620d9433780c513962f8c43783ed05a608d433687a901f61e7a337c20f042227341f689e086cb0314158854303ba146428a8439078e21b44e5886f17ee083c169866f06c90ac62a181dd0a32145421c83c710da0fcc15880c510de2fdc60282d306ca084433742b183ba14b427b83dd018a2f8a0eec1dd018a055c41881550562215a418c1dd00060ac40ab80050132218c41880c9149520c606281dd80060ac40ab886d000a21c40ee82d3106202644318a8d10e7030c57848318a86150428b883090e3000c00285410a7a082410880991b4e30120eec0030562055c43681dd0cd219540cc828d10e22a340aa810a90e314b42978543000600140bd80c717ee10e4227851705161f8c07d81e08563055c4368003000a05dc289851b0132082415880c5169a21bc16981dd0cd219546b18bfe90df150c2a088318c0221ca158c003000a055c28d80990a26150c2a0817b056218041948e368563144c4368831056221cc5578b2108ee0b5c61584c30fc90ac6289886d108621cc52582d908ee1f942608b0e82af21b42a181790a8205ec29e82b102ae144c43782350b26095c72d823106521804438887710862bec2408a4a90ef30642408aae90e3150c2a0860110e221ce4368c0b10862bc2438c5430a82180414987d30fb2)))) (q (q (ReplayFast.packedGroup 6 0x90c36686cf0c8e199c0df817f0f16081c032804d04f61f2c17c80d109d604e2329c7a50ffa160c40045f18006041428d8108804b1f340c987a4804706cc031804109ee000c29e82d1003a373c1e980250be21bbc01182910e4117c60d984f71b9e0f4c012801d00c60104001853d0e020a462f8839108fe0dda012c34f0366007405b865300c601040bc817702f614f416782c505a20d2c1a3837f05221984012883104ca2202330c003000a05ec1a5834710461c72329c01d0366018c02084f70a7a0b2c168834f0e36214c01286fb0f6e02dc259829107a50ba60018179000a15040bd853d069e0d1c28d859304660262148c4b30be239741c841b380c60b2c16881b305d21c6c42980250df6108c3db41b38cc2367c16882cb059e0fbc0d9871b0cc21edc25087b9058a1ecc29a83ff00c601040bc817b055a0d3c1a386fb0ca6092c61a823300e215fc05285f110f618b431785cb0dc218e408a829118ca1f12330c2d105960b3c1f781b3058a1ecc03181790a8205ec29e834f068e108c21086530b2608ca329c6fb0f72000c0bc80050f3a025c0c9807711a1122e0bc817b069e0d1c61a823300e215fc6b943ef800600dc211803c85d30fbc329842305a20b141678063091614d4020800302f200140bb817b06960d1c2f8837f0cc2099417486ff003e0622329c3ef05a20b141678063091614d4020817902ee0d2c1a385f106fe09940bd8653004a1c043ed84251c4a0ba2329c003000a05ec390818900460ba437784251c490fbe16882c5059e018c245804102f205dc0bd834f068e08cc1f785b50ca61c8c43a87190e421614011872d084a1bba43ac0250e021e8c21285850fe11c8e39280250fd9194e0bd8b2302ee05e42da8003000a108c04b86530e32007c37c4653842617be4cd854b136116d65d081b71659122e38e8831003e108c37e43ef8916064c012801f0f46108c37c43698bbe17c20d9c063058a06cc1b44249849224421b4c7d902f60d2c1a3887b04ca0b9c3f541b3808205dc35280cf0a6a018c0bc854102f60b1416882ad069e0d1c2f8869910f609240d881b310ea2434481827106d20fbc3d3865286d305e40bd857f0466084438c879f05260da431c81108493246c13a890080c7010403182490be10fbe485887d125509261f782cb059e1dbc0208003058a0b4425484b3007a17ba031c3ef05960b3c3b782d10e2a0104001817702f60b14156834b069e17b403182490832105420b841307fe00dc37a87750f021aec35284a1049e081c067804d1979018e2f684f70e460b4400182cf00c600f421183d30ef20b2c3b78715058a1dc4020854302f200142a0817702f614f42ef84830a36144c3a683a70efe03bc44683950b6a1dda446ca9714ae09d454140638e4617b41f782cb059e1dbc02084f702ee0b14168834f0d4a17bc070888907a602e423f806319ed222620f842306ad21f613a89368e470b3c2f683ef05961dbc02084f700060b14168834f068e00dc2f788890e46146c1e987a7883a10841ab47238dea000c01b87790e2a1dc400281050e9a02540778075119517be38a800302ee04243d388e911de09d447a43ef859e0b4438a82cb0ede01041a7834707de1c8c2f7887d08461084444c7810dea1de40018179000a15040bb817b0f0a194c2c082330eda025c03b896b134921f638a87750042367c37a45ef9b9e01042f845eb9502116454243ef9b9e01042f882d1058a0b3c02082cb0ede373c12484f707a6140400e87150ee2000c0bc800502f60d3c1a385cb07de11fc28d83910f0a1d343ba831f01de008437a80b700e202640a882330c9e15fc3758c6287df150c29e85de849313dc1e985430a7a341438a877109ee000c0bb83d30a3a14643c281050f261df42e981d3951a297c13a8aac808313dc2a18003059e0b1416885ef0bd6074c12483ef0ee21c54020872307a6145428e85190efe10e408287930efa174c54e842b0b861dea391c419082a1bd4388c0210ee9010616782d107de1c5412481d3008217ac2f784f7058a1c8c1e983ff08321c4420a84a10ee91c8e38a87710006147428c81050f261df42e988f68e230fbc16786f505961dbc168871503a605dc0bd82ad06960d3c20b84130f02093c35d8207009a170c65e80d50ef51aee2a0857c87df074c02085eb0bde0b3c16282d1069e384c1f74401852e0a4c48e43ef89ee000c1e9851d0a3204141f7871d0e261ca407d840087df13dc1e985190a3a1e4c20084e7003e20c437e839107de02da273c17902ee139c479440182f205dc200882109cf23a40d888ea880305e40bb837f0802293c0db8a68880306bc200424983a601042f585ef059e0b141688785049213dc2a1800302f20f4c28a851d0a321cc43ec810508721e4c40684e7072216fc3fa802510f60a5447b44e78a3a1da40bc817b069e0d1c1f683ef046602dc3d8870f032601cc00f88d08493384c0e9c2cf03a609243bc850d0f0909260e982cb04921ee428687c484930d1c16882c50082074c12485ef09ee14041e9834b0d761c4428684e68e2321ec0bd87cd04ca0b9c3ef44e783a60b142f585ef09ee14041e982d10596010412486bb0fb234fc27346bb804a007c345850d0e1e108c3fa468b8fda108c3824401836a0a545b6437f9c9606bc0db8b8084931c94286873083a7) (q (ReplayFast.packedGroup 6 0x1d2c39c87bb0e85183e2888e290c1d275e277851307a525de22e82990fa109264bc897d12e225dc1248972939f152460849cd89de145463e49a995222a641e58980915b174c456861492d716b41a48d8105cd257e00c8df4902f085440b49518ae2135c1d0494d876a32440fc4937876a352c0ba835b06ae10540dd40dd85920372172c2e506a124c614080e68337094c196819b046524ae00d85570349246e48d80c9018a291a48dca8901862bb2348cb5f186e312a1a0c3cf0ace07e41da837906821a42489c0951c8a025a488c1af036e285a486cb6504ee2d12483c6e70d5e119230ac5d30c2904fe09f81ca920b136c1d0490384e609e4545490186120b2a43ac7c50f721d4c3dd879c82ff21c40bf874f0f361e443ddc32110e9034606880d30f75238613081ca91b721bc4f7488591c2221446d48f9842208544b945b591ee16d448c48f7835e06c449848f5941a28cc13a8a248c2b0c7c30a48ad915a118a479c617063235ec75645c58c2e14242e98ca085970b2c2e2828491e30c9430844878a5e14d424348ed881a0d5a475c3ad07a5172628a8517013106a61408c5b1d0606a42e448e988e6091e22383d2814f091c05348e780d6364403648e587b20e8a471c44b06b1237e2dc881a90cf0fb4433456b8ad638942ce82571cb5237623383d2833f14ec0d3818d034a067c0c548d189763112465c2291ac9231e28984dc918b33a46d680b6854b0a941a28286918713142638bbe8ceb14d433a48c184a2354410348bf8a2e34f2341c0471afd19fe21a83771bea14542768ddb07a50b7e17882650d0619fc16f42f7848a0bdc1a148bd856603cc08948b986a208046db45278652149a440c031110122de28a841307a522c625985f4915f146427c4599868a0d3411844e78b6e10dc21a84cb08d20f4a174c0010896317429f83a506b20d4c21b84330a7e16620f3c25303920d1c11841a1857e0a8c1a28284833f067c0d082e883cb15a40fe8e6903ce07940c78dc104a6139a44ac54f112a32ac1c4848107a5074616681d0915b1abc37348ab8192033405f88ab13fd132619284c8914b019c27e8cb7031e017c45248ab8a8e15245868ab9114f114c1408c5b1cf60d6a452c3070289228e26783d30842331244fc00b14a9226671d80e4912f0d341a78284912b00641b94893889638aa448cd4701c5179e2f38436911b32341ad488184aa2faa367c5090d9d197e284865e90fb19240a642fb84c20b041a840a785f6013c053440398ee081a081c403020521d628880790b0e399a10bcc631d4e085a429c2cd039120c618e850f02a10096437802513d920ae4a6882b12a1208e223835a903f37cc2be47c187c615b41cb854f088e11041dd83d3000211cc73a40af815e2ac235accbb19b2191a19fc62f0c4218e435a833f02290b3e16783508e4709846df407b861e01ea390c0ff02bd1c5e2e185f88e030c5c0a746cf8b9a1842333c5c30be9126e28b816085a7126c16942d185a212dc0924661896e0b442fa465f8ba61842328c40b0b45040e28381028c8f104440f46378b6e11d421c45ed842a08444de44e785fa0ca41a84401819a032c57343698036155c0d28d6d031a062c174c32d0cbd0b160658aee8523352c70283fd03f109ee22083d284930f241088c588273110463a4041819202f45044023858a14f42a18041004604e4296851906d1090e25981b3882a0f4a09cc02309ee373c70983d280c71c0431b86ee804b0a5c50d402380c613dc0018179058a0b440d980230272009443d824307a617b425484010212139a121c02300c6009443d813903660104001817902ee14f416582c505a214b42f8829109ce0dcc149824912261c6c74480ef0a361d4a012c139004606cc031804109ee150c001817702f614f416782cb058a0b441a5834f006e00f42598ea107a6172c28080250b5a15fc32885df186a021c23a80710152081c13d82430e4a20043c8875d0c2e0bdc1228e0084870ab4174864702d603bc12146478e621c5c3898617063e319417b824502ce31fa174c07109ee0f4c2f8850102ee0ab417487170cc205fc52942e982d60ba4121c7690e9e185c18f824285d313dc18e81510c9a193c31c86eb0222319406780d508aa201213dc71b0f721f143a9831f18ca03bc71440258be205e40bd834f068e191c1748233004a1c6c3dc87c10f3a16140c98a6b01de03cc3a9851b0f7900960bd81790c8e08cc0bb827b004a199c0c98b23042626ac13a89b08ccf1eb433387a4804b05e40bb80251656151c59740258326355c01246678b021ec213dc1bf165a2d241498a5a837f06fc0d88c2d04ea2fea0dfc1bf174d04e601181b300c60104001817902ee05ec16782cb058a0b441a783470e3a1ecc3e6816b0272092401b803d1d4209ec3ea864704661e7c2c28ba7165a06fe13a8b8282730b44162871d02d61f3416587b3004606cc031804109ee000c0bc817702f60b3c156834b069e0d1c0df8037007a12cc75083d304f61f5432382330f3e04e40d882e90b0a3a0459c42e98a8614f417485de8c8f150429e859284f7172c3e6817702f614f4156834b069e16b42bf86510fb230d4043861701521d5410383250f16090e63282f7048a31fa0dfc2c505961ecc0118063008205dc34c81b10a8e243209cc17702f61ecc3ea879f049a) (ReplayFast.packedGroup 6 0x1bac32786e70c720c740bc817702f629bc53e8a5f02a20a3c038820f01f204d43ce81d304e6114c012413582f205ec194859905cd03e60bb817b05fa0374173834706520a0c3d48719019e1a3206cc01d02f205dc2fd87610ed209b41538755063e174c32f86e70c720bd407c80d90e261e4c24b82b3117a04545378a5f019e06bc139874d0ea60b1c17e828281b300743b480d90ebe09b417a80f90ec217ec0bc82a70eaa0c7c32f86ed0ba6185c0bb80dd0ea60abc1498b3104ea180c09a42af82f20a9c3aa82af02ee05ec44d8a6f14be09bc6838a7d041607b40d687510e9e1d34166852681f31d840bc82a70eaa174c07c8a8c85eb1d842fd8769003a05e413682a70eaa0c7c32f86ed0ba603643af8617000600140bb817b03c20bd43c9871301ba1d4c17882af04ca22ec5c38bbb169a341c11d81ed035a1d3c3a6857710a600bc3b2824f0de50bee27b80030a7a37d440c837685eb001400181e102f62a3453e82cb85ae292a136c0d90ebe1da43b08509003a000c0bc80050a8205ec29e85fb01d6218c08581070ea20b0c258832302fe078433387670b9a125436786e70d5e118c0668b87177608440eb8c050e9e060e2bb859481b31da43b0801d0a86000c0bc8541087610d406c86010ec610ac0c182a7048b1b5c0bf41838ec2000c0bc810b0eaa174c5fb8b9d05262a720bfc179110904d66038179175a0a9c55682930ea903662a1843b086a1d842488769003a000c0bc80050bf617fc0f08319026a1d9c2e686cf0dca1b9c355861f0c720b4c3a980d9020e1c4c15387931bbe0af454e843d022503661848177109e0b2406780d9050a1ccc2dd843e826b1da40018761003a05e409a85d30eaa0a9c5bc8106826b05dc4808753000a000c2ff81e1003a04d4085875504ca2a343c98b790e2504d6001801d02f20a9c08380d78c06198204fc17902f60f5c1ec8234803b14f464180230a86177c001801d068a1814488401d8a7a150c2ef817b188e14f4641801d09ee150c2a086010a2a090c04f88b706ad027e27b851500f7090c6e640298a2a180200ec53d0a86177c2a0817b003a18041818c46803b14f40018177190624042a185df0b9605e4002854102f617ec2ff802906220d141a4829f065a167404c801d03c21d843b4875d0ea61d44284858700f61d3411f88f31142222c10788b280f7008c02bc17902ee072a00ec02302f205dc0e5839d02ce150429e859d02ee240402b880d0fd620043e287850f620bc415b823f00f2035c7568d070686192434d86330e02054409480f10e961cc427f8ca905a2036c026801d100a027c387803100f61fd41c087f681af05dc0c1888680af059c0bc81770c2e23c437586e10c9e015c09980790b0e035c4d289af138e1ed43b9826f035a09b434041338f3a1db409a824d048a1eb42bb878681af05ec03c85870e0226e416b89c680af1f7c3dc87790f4a08fc75640298bfe05dc29e8c831202008c2a185df0b9605e40bd85fb028203ac06b802902ce0e7402b81330c2e0c9447886eb0dc2193c0a880710ad608d44f28875061e0d4411d81350f761f7c7568778826b1e84756876c8267172c001800502ee05ec3f588010f8a1d2c3c2831705e20c3c15b81330aee18a43cd87b1013205fc03c81d7133904ce400816702f205ec71288130cda19240a8807100f208d43d84057805214f464180230a86177c001800502f617ec09987eb10021d2c187835105f609641298e250ca61e6c3d8809900f2015a099c39d0a7a150c2ef8023028203ac2e5800302f205dc0bd832511e21bac327815100e238444f284ff0d520732014c1770a7a320c48080230a86177c2e58003000a05ec2fd81e10ec21da4399875d0ea60c64284830f0c220d4437080290e9a0bec12c825304be38943a780990ca61d44379807700af075c4dc40298476185c18c8ead02da00a402b86f304c61d9206bc0030a7a150c2ef8c830046050408380eb0bfe05dc48085cb000a17ec099846501ae241c28481350a42078418c86110dd2188416582f501cd14862e5817902f614f42fd832511e204a437587df0c9e1eec0a887a100e215ac11a42f5896e008c38b41358bf6172c07589070a12119400181070a7a320c2a185df000a188c0f082f50632184437286e918c2188416580cf026a13ac274875b06a61d7a165c75d000605e4002817b0a7a362469d801d00621d343798095080e092c2b58235014a01dc3a840d78a7a150c2ef8c83004605040018107096e20343b480d709221c5c40240d78bfe1fac09483170a7a150c2ef8c8300460504075880d0a16053432586ab0a7a320c0bb860705961f1428f85bb0b86201406b843f89d210fa28fc0230bf1119628f880d0ed21fac40087f50a160c5c094835f0926053423286af0c99147e28f89070a421f6c3f78758920f1d843f187ef8252188a290c003000a124c29081e10eba0c641af89070c211486249862311e204a437387df0d5e0d7c232451f8a3e1484284850d140a1fba311c39d064a188a329c6531aae161c2c28812940b1fe43ae88010926327a4f9c1771c7124460a08d85020d21361ef83d2825b213409681290ec5169e3098d7d0a121d82202c4050b4d20b60b3816d1059221619382a2849338bc12444e3910a244427149ed80e6276a4f3c14908ae1e4c07d871c93cb))) (q (ReplayFast.packedGroup 6 0xa9c08382c30a8205fc09e86670c02113c15183490622218c07c82f501b2059c0bb85fb0fd220543d786171d36068408e82d505fe072406d82f10f061d2411fc23f1d5a04a4170412f805203e40bd82f516460a5406c801d0006042c1558245004604bc17dc4af0ccd04be2a1817b086a1f3c17d845908ba10ac539812f0fa50bee0bd8a7716f2279a17ac0f9003a05e417a82a70556091430180230be50bd63018179003a000c085810705860a8c1a4831102fe218c075802901f203641ce816702ee19840d082ff023a072417d86170b9a1fa43d7878305ae0bd217dc1670fd61ec440a878505ae186417ac23f10fa3ab208ec0f9003a000c0838661021605e40bb81a105fe0b0c2a0854302fe180409980290d52047409a84590307060c13982751461060e7308a0a823b000c3548107023a0b54227413582ee23d4486817704e623d2014c0f901b20e740b3801d000605e40bb85fb005204d422c818310c6042c08382c302fe0a8c1a480d70c06068417a82fd168a2fd417d86a9144a09e417fc7c50b9a1f0a17dc17916fe05dc5a281c9124e0bec0d7878485fb0bd4001801d01b203e401481350306042c0bc81770c06068408382c3054615042a1817f02ce0e74431834901ae18042fd8435027a113c16a86a901b6072417e8b2515660bec3f581290e950bf60bc82fd0a962e1217ec16705f61fac3a58785025206bc47e42fb8b9a1fa43d787830f86084410588f285eb05e400e800301f200a409a81830216041c16182a30a82150c0bf834901ae180422c817702f62c8c5d98b33027a113c16a86a9039224840d787850b9a1e0a16ac543000610d419c82cb871a325a15cc79b0b9a1e620c1c45908be150c0bc82a7150a0aac21a8245095e008c74d85f4826b00a407c80d9003a000c0bc853d03060a9c09a837505560914011860311610aae2e685d10fb1091640a85d30fad04d60bc82a7150204d44f387d90b9a2de43eb4183805203e406c839d003a150c00181790a82218c0858107058605fc1518601062204cc0c187b10b9a035c3d7418382f22dec0bd8baf01d613dc2a0853d0422083c5ef8151137e16741f9864d07be0f4c357848f023611840608a20805303e400e8543000605e42a0817b0a7a00a412288630216041c3d482c302fe18043f18133175e2dec0eb82110f2a060c5ef4245901a000c0bc853d054e1f442e7813510160dd4011867a826b05e4540829916f504be001853d06ea12cc17d4029901a03e400e84f70a86000c0bc854102ee05ec29e80291b5e04d409788630216041c3d482c302fe0a8c30087e3068a0d2426a83d3048a1e542bb82070b2a20246a8858307b221145c1424582f6075c5d980cb15a904d60bc813500060aaa014c80d01f200740018029048a0aae63c8106848b05e409ac2a70fa2173c6e7880a805303e400e81790052091443182a70fa204d40bc8d2f135504d60148245003a218c2a1854105562a0c62284bb026a1802155c01d02f2091443182a70fa203e406c829902962b12122c029101a03e406c839d003a17ec3d48245064a05e40bd89b5135608446be86eb0c9e054407582990555091600e80d901f21ea427b85430006150403c80730ff21c2420c83d30a2a1804122812f901a05e4097402981f2007427b8543000600142a082b910c6042c083809901260b0c20c817f00520f4a15cc80d02f20a9c3e885cf1016008c30185f483a70ca4173412f854e1f442e7880b004617da07cc0d9003a000c07c812f02162a3407a81d2855f10942c941d381f20074578801d01b203e4097800302162a340e9839d0bf61f6447886e70c3e1f444f3814b13960abc39e812b0bfe1f4a157c4f7000600140bd83011d56051417387b3068e0ca41b283f70249074e3e889e70a86150430087c702662f8c22d8bf7086a2bc4094873d01b613fa097c01d02f603e45dd8179170e036400185fb054e03ac4318107058605fc151831115e204bc17a4133800614f409940f98a8603e421a801d03a507760ee8a98841b05ec07d82930fc60b5c59141d381920334587413386ea12d417d40f981b20e7400e80030bf603e40e982af02161f643e888f10dce1bac37686e10c3e193c43687c702f60b2c4f380dd0f660bc4192861702ce0b5c6f5807105720ab41668c351a0e083409942b981ba1ecc25881770cce1f5c24a82b9158209d42f242cb85aa29f2157c1d301b2007400181790bf60a9c0758863020e0b0c25882a30cce0c4415782cb10da0b5c17ac7eb0f420844107860e859705e40bb8b310a96180c5d642af873a188c0a6880d102a193424a86af04db033423141d3803a000c0e98245848a042a0e9c0f901b200740bc85fb054e1f4407b839d02f20a9c3ec88f10dd6193c192817b14de29f40a88071041e04d43cf40f981b20e740b3801d000605e40bb817b051a0c74085826d101a03ec537889d14fa297c14782af05961e6c0f6860303de074c34083430f8a192431e80f9041e0542165c17b14fa05e45378003000a05dc17f8e79068e0d2419482070f62064c107878513020fdc64342af82f629f416587ea84db0e740bc817702f617ec47886e70c3e0abc5378a7d14be09b414782d50fc6152c55685c30fd212542f242af82f205dc07780fb05261ca459880dd0f7a09cc13a802508a62eb2136c39d11e2) (q (ReplayFast.packedGroup 6 0x8c1a5834f068e058c00e84f700060b8423083d300860afc1608603009e00f425c8d83037602e4279806380c61bd4388871489e705dc0bd86a50f861dbc3db87b510f6158449182d711fd013e27b834b003a0d1c170846100860afc0b183d30c060b04256835b0af6013a248c7270ef6007c383404f895a0394011834b069e05e40bb835b071e1e241e280b91b86013c38d876f0e760344271404f82f205dc21d84e30f061dec37a87350b7a013c4a2448d9212152c4994465800600f40bb87150ede1dd442486f500421a62230c5430a82145c300443b90a21d1439343d1920627ba1d8c1790f7a1ecc0f9823c862705dc73f41638f4e058c01185350c0617e217fc5b506262cb40da8b6a80a7014c21d878e85c305ec69942bb82f205ec15d42458a7a1504709859282c714f4297801d0a82058c2ca859307be34f20b1c01d0a7a150c2ed8163055606b40bc80050a8205ec44482451c26194c1988233069a0d3c170841b07460e3417f43818ffe15743fe42ff8a6a14bc27b85430a8205ec093881b05ce3952170c01d0a7a150c2ed8163055606b444482451c26194c134817b066205e4119834d107608d400180050a82109c01d82e70c020ec403482ff0702212417088150b0220421c0c17902ee05ec5d28bd116da24d44b181af03e21a4217fc00500d21d0c38287ed0ffe1ff43c8804f0ab6258a15dc0910469091615d8e1304890aee0bc8ba902ee2dcc0bd8331046a20ec1348071185e06c437a878110921dac20d83d10eed09160018005012e0912155c179065e34d2122c53d000637d40bc80050a8205ec4f08bd5182e2ea410787a90f4a0d7c1e587a305fe308a0d6c2ab048a202a0b1c8890a7a150c2ed852f003a000c2a08177035a0c64084884b007210542c982690576058c1a38349027d0aae155880d0b9e1f4218cc32f10ad09a60bc817b06620c620d6c5fb07de06b420a846104d21e1437a87810efa1de428485cd0b0218341c086e884d30fbc0d6841508c214f42a185db02f205dc134881310121c2c39685cd0496007c232890f03622472134c3ef035a105423085410a7a164c1bc85430bb609342ae849108ca1cc4134848d0e49119600f846489231c3c384868b0b9a12362c08c2e88c3150429e8593102a2044386872f0f061ffc00f8581062506b61f78461035a122e17088110abe1fca170c55d0ac21fc20d6c3ef08c2018c29e85430bb624d40d682698e521cc42e6872e835b05dc4848179122e06b40bd89230a7a000c6fa892f0a86176c49a882107fe0074232881110161c343eb845f065e0a8c134848b041e0b82232c93508ca1c3c2e6870888cb05ec4918179122e24d441083ff003a119440487d1065e0a9c15180eb0916123410787a888cb14f40018df5125e14bc1ff801d0556117c197848d00e20582230c53d0a86176c3c287830dea1df438a88490eea17340108934862705e40bb890b11ee246215dc00302f200140bb8097082a0c4a134c2bb04960294246862f101618e4134811488bb104c35d444f803e123221dc05308761cda21ec38d0075014e029804f0879014e37880530e8110fe3c087710ee61dbc30d8686876314bc27b800302f200140bd8413012e08cc1a6814502860ec442a443d8e0610ee41280550ded00be0bc817704be00bc0e443f782f205ec12b823287a3014c270439d800605e40bb82cd062700e40e642df86260b7a1c0c6c91c0d0d961e884e51a010d0e1ef8003000a150429e8097084a165a18cc25304650bf60bc817b12e625c4108897c80ef0bf43a880770de50bfe20d83a285fb01e403a86f885eb29941e589708563008c15842b983622692158c17902ee2382141c003000a024c20c809884d3125424987f2847f28e40648a60847b16fc11e8b8f08b62e7211ec45d08be2e220f9c295053217aa0ebc00302f200140bd8233046a095404a41b793ce1e4c38941a18ea203c438c417f98f20f4a08ec17902ee04740da81b7133504be1078213174104760bc8177134606bc4d640d9823a05e406c89aa823b05e41078213170503e60bd8b231d0e26d206cc211138d035e0bd8b23052a29f2014ca39052a292a00ec17902ee007407c802901ae203406c82a70fa2173c405811d12021ef208ec179054e1f4414b8177052a293c13a860314d9036608e80d901ae20341928029073a007400185fb01d6218c08581070f520b0c0bf87e305ae075c0a687950c9e15dc37588090b06184a08ec0d901ae203419280f900520e7400e800302f205ec59182950fa20a9c08382c302fe1f8c08e82690f7904760bc82c305460d140bf87e3054e03ac0bb81a105620a0c2e38747019e200c274863e81af03e406c801d0a86000c0bc85410bf60bd409782a710c6041c161817f0546180418883450692047406b8003020e04cc075817b16460e742a082d5047e0ac417f82f109e632a435480db009a0b8467282b9047a07cc33886e10c9205446f08071042a23146be870e85c31ec42e687ae847f0b540bd823f02521d2c2e6874885ab1fac2e687e8847f2b5c22c8ada823b180c00e8179025e0a9c43180f905c217343d88003020e0b0c0bf87eb0c32150c21a8541027a199c300844f05460d2418882f501b2059c0bb85fb0342047416a82ff0392036c1788785047e1d2a170c01d0a8610d4097800302f2) (ReplayFast.packedGroup 6 0x144c73c860082c7007427b840d0a32055e68683d2814715dc02184f7000605e4002854102f614f405181471c2e16520a3c09507e62132051c577003a13dc2a185410a7a0d1c2ca85930c0615ec194832d081a14642fc86010bba21a46bb848480e715dc028804d008605e40bb817b105a1bd43c0824f00e60944301857b028e1ddc2bf865109c21b240388e17186a396c1948c7b087d01ce3c08411049e010c3a685fb0eda01cc051862d0dc235646be8784828f15dc3c086f500861d34028804d003a13dc0018179000a05ec30181470eda20ec11a834700e202542fc859b081a21220a3c7810dea13dc039859b09c216143bc840d01be212208ec17902f600140018095046a05bc15c811d035e032446a413789ee055c206818280a315ec028406b800600742558039095201aa03bc07702ad044e20983fb014311b41e94077800600ec0028093057201dc3b687810b0a1de203bc48b02c501ae301817902ee07342328063022501462bb817b003a150c2a0853d061a100c1a480510a2634b202ec0770eba1c1403987a480a305ec2a1853d02ee0c34201834f00ba180c00e84f700a20f4c05584a90956129c0358899028d01460bb817b0c06150c29e8541061a100c44b825904760d240218003103e001402e809309ee0ffc29a8e79028a0b8409b805105fe0c2c05086f30df21c2c37d8167062e084c30d82f08143010c03b801d09ee05b4050831700e61ce43ce87ad0f4a0be415b840d1992157c3d140a18086007427b85fb0eca1d4c3ae861b081a028416f86e30ea90c2e195816d06161d943a887530c36084c18a82f1856e0bc462f85a286571bcc09486f0861704a441342ff8eae1bfc03987a080a305ec0bb830d09ee05141a48e7900ba06bc17f8939133e267416b873f0dfe01443ee42ff82ee225c08e817b11aa234c46c82d7106d06be0bc8177130e23340d78984826f1d3437a876d0eee1e043b787730e6a01cc178812909d6014409b42e1800610f215cc077049b084c3d241bf93be152c4d2418780ee276c15c89ae830705e40bb87b9070206fc5b5416f82f205dc17f4163823a235a0abc003007605e40bb8157091616d45b5415780060014049874d0dea1db442489ec8087007428d8043023f14d425384f880bb05dc0bd830d00b9010e021801d0a3613dc44483d28227122c246411188ba109a087c3851af1037e0118db280d3328c1e94043803a146c021801d00d20d62067c003007205e40bb884b09c61192050c4f707a6104c03586030a3d01ae0bc8003007205dc29e81cd003a150c2a0817b0c0615f43038403112e038423284e301a201a664b80aa809f10b46474043803a146c27b84a707a6106c21085410afa13dc00e840d0a7a146c021854302f60c342018349021d010e021801d00d203fc2a0800509ee103428d84a707a6106c1d1854300d601b418584ff05c203946bc86008087010c0bb89008087007403480ff01d6146c27b84a707a6106c21083ff081a010c00180050a8205dc0bd86030afa0c24144889718f6061c0678207068e0ab429b804d00d6058406f8071012e013c2bf8e25023e044c088863b0c42028438686fd0dea1c2c2ae88208227044c248411f8e5e1c5439686ef0aba166a089c49d022618ec364811f0dea381c3c0411f803e1c343858705049a1574202410f89720582068c43b01a21cea034c01d0a3613dc2068003000a244c6cc801c809f05e40bd83310465010e6c5801d89ee058c08f83d31b9e01a40b184f7023e0f4c027801d1b2a06ec0ab8c89008601a408f801d09ee150c001854100b604240874157808601a40b184f7023e0f4c00e85430006150425a8d8700b6043e729810f07d63952087c5410a7a38d40af404380d2058c27b811f07a6013c00e8543000600142a081770a7a10d409e8443088a12bc6ca81bb0212010c1988595035a13fc2ce85770aea01bc754805312a6152c4b240a783062f846708b4080d30074027811f02c613dc1e98069014e14f46e78c82814f000c0dd832a80d3058c27b811f07a600742a181790a8205ec29e815f1ca60d141a4832f066218042ef80a7021e36bc1d88ea9139a05bc034815717ee2e1c5dd8be3151a084422d87a882af00740b184f7023e0f4c72985410a86057c1a28349065e1804053810f1b5e0ec475489cd00d214f42ef80c9018a292a034c53d0a86177c27b800502ee05ec0ab81ad096612bc48080e50286239c103805300d105be0878daf0a86007408f853d02be0cbc2ef816309ee05bc1e943b18a7a150c0af832f0bbe0cc427b83d3000a15041d185750ca605be0b7866f1b9e06b20b7c179180a2a245f989771705043e00e8543023e1504729860102c613dc1e984d908823252053c5410a86007408f8e530c0205740b184f707a6000c29e8ddb02de3252034c00300720014034817908c2043c05383b1087600944a140a78e7a1e2c3e487cf0dfa103c06984e90042029a087c46112962324087894688c305e4394871d08c208f2279c16d02d61bba25cc003000a096c128809688c307cc4a5829312b9084e0bd821504262c8a131c2631d65034621d80d10e350cae0848d87191106ee0bc8e9082af172c25b82ab0359047e00e817b08c20cac71b40b982f22ea40ab8c22809f013c1a5834702c6007427b82e108c20f4c08f815e809f))))) (q (q (q (ReplayFast.packedGroup 6 0x14a014c11d005104fe28488ac826f0adc17b412f857e0a9208ec0eb15a102d605a818e80df0c94037400b80161aa2088c00f046d043e2a78d2081f3086412e40e18aa208aa068c1f70b1d033e6c183c5040a38546f387230c8602d205bcdd5125502d6676835a80ef177c2ee8e41090e146c25483d280e715cc369406d8a2a0e7a035c331065a041202ec1ef1a0d01462c0816e8087008c6c7401d8c060072019c3df055e051a00ec043003a13dc2a0817b0a7a01442068033016e01740e9859c8067007402884a709ee00cc2a083d3083603e202ec303016d014e20c8413082e0442028c01d0086150429e83570aea0efc4578592809f05e4434846d08de0a9a021c053009e0d3c1a3805105860b041a5805d02f605e411980330086007427b8003000a15040348099118a14dc17380b680d313dc292405d809e13dc029834f02f605e41a3823300a20b0c160801d00d200cc0218003006e01cc2ba805d081a146403583d280bb000c002809302ee0174329811d00da26944ef82750edd01ce027834f00a600cc2a081bc80a7013c1a7817b02f20d1c119805105860b04034801d1a3e00cc021854102ee0fbc14180b500a615f4210841700c6017408e88cf0ede01cc3b640538aea106c2098076809f05ec0278349069a0b9c0bc8051003a013c1a482a31c32120c27b847107a6040468f80330086150c001854102ee18042d580b5021e15f401c8413039a075c03b404f80a200cc00e84f70a86000c2a081770a7a033c1a88327016e1804027805301c2034408783730826105c2be410f8a5603e6210857c81c314d40348033003a13dc0028177085a2264073814507821b8a068c535090e0a7c242405387a602ac2558898809f033c2a0854300a20d44193860100d2007401984ff09ee013c029852b06b1013e027810f0b49014e2a0857d0daa034402985ac80df14440a840538a82001403780b500a5033e0288069003a347c27b854302f200142a0834502820a8c241810108e211f41e98303061e180407084d908aa034407c83a3081a106420b80ce81f3107c20d841d019d01a60bb82bf06120a12029c17700a625142a5894080a301a400e805109ee23b206fc17902ee05ec12981c9068e08ca05cc3d3081a328a034c01d09ee01442068519082601a2028c0330086007427b800302f200142a0817b00a208d40eb8095065202dc05c84f9016b10946d6407381b209d403940a382f205dc0bd8137134901ce0bc817b01f2277a036c177133e0364438879c80a3010c036805104c60172028c06d00a202dc002804300060264019801d09ee05dc0bd853d00e6267c06c898b136a1e1c3a887a1026207c43d5893b1aa2061c6bc84d906e61084266407380a200140218003013200cc27b817b014601cc05a87870ea21e943cf850f04ca1e7406f8b2313120a4c0948e2f0e7236a408240df863a059c179817902ee0b5c4c389851106053c14781ed1a1502d60bc80b505ae08444c340b582ee05ec05a407382ee05ec3d08073042202d64dd854b133901ce0bc81770bdd01b603680050086000c04c81770ca606fa036c01d01be04bc29e800309ee007402880b70086017405c83730476001404c803302f215040bb806d04be072c16380730afa107c05a8d5104ce061a036c53d00060dcc11d805d000a02642a1817702c601b403983130512225c0828dfb1036121a097c30909ee007402880b70086017405c823b006601cc06f834b069a05dc29e813f02c601b205cc4a708460f4a05bc01d0a861504289860080db05e40bd806d042604bc5e6406d82ee1e844388265168d01460218033003a150405b80510afa0014001809902ee01b403788a900ba014c49f854b127101b627b800502f60c0464d82e7028a0d1c03689f3084a0f4c2528e2c80a3014400285410a5e194c181896a816f01442ba865280cb372c1e9405180ca000c028800500860264051805d083e00140018099014601740bd830305ce0d246c180b480e71e743dc80790ea501961ab805186060074021803302f60b9c1a3834913e601940398353000a010c01984f70a8201440a2806d084606f2051c177037d01ce00280430006026401984f701ce03940a283c500da108c35b4065894e0014001809909ee050c028841b06a60f4c42e806500ba02dc0188105123501964c980cb13a901460028003013201bc677805d00a624f2019c043003a115c27b8543000600142a0817702f614f4028807304b6019403081af081a129c21183d30a2618042bb830d05ce311c3018593068e0ca463d80990ca602dc018803301c20d6c0018105000a02642a083a309ee05e40bb8c8f19a218dc0c380b9014608ec14a829714d508ee3aa87cd00f21e7a0d7c05100e601941ab4187938203643d241839246083c46b4073803a372c03941638916212209bc99d0422266a07cc9bb042226c206cc0d901f101ce2bb8043003a13dc2a1800302f200140bb817b0a7a01cc12c81cb05820d1c011839d059a180c2068105012a385c02e85dd0a7a15042cb845702f205dc32980a393b626944d789df12fa17544f040738aee014400e84f702ee01cc0518163068e180c2fc8c7b026e10346c14137808600740018179000a05dc0bd8095046a194c0c3813682c7028c03981630086047400e84f70a8615040bd82e107a6) (q (ReplayFast.packedGroup 6 0x1f8415380d5004a1f1a069c535006200740bd828b02f2110c1c687e1054e1f1c27f802501a61cfa06cc003000a1722018c0d9000a00c42a08c7281b3061400e80d900da00c428a854309ee136c0c08434830b13dc06c85130a86007426d842d02e106061ab80050a82105413240d980620ec400e817b051600142a083a5039a0bac06c827903021f94403843b037a0b745d984591776150c0bb853d0bb615ec4808797030a1efa0dec01d02f60a2c0c087e5087600c42a08005074a2b540de857b0f2d060600e817b05160ec401881cd0a8200141d2817706fe0eec11682090af61e340c08ab303e20f144a7418182f205dc2628d75168a2dfc334865503020652116c3bb006207341bf8541000a0e9c1d8801d02f60a2c0bc87a1045a13145bf8211041e2fcc1f589c2845b0eec00e817b05161e8417587e3006207341bf83b101b209e40bc8ae9158a116c1078211147a262c1168aec877700c40e6837f0a8200141d283b1087617f40de857b0f3506f600e817b03e20ef40de437f876205ec56a84c517650cde6e785da81b31504001817902f6333c73a80d9046a055a175c54109ee001401883a7081a14646f884f884f300c40e683b1003a05ec1458ae5062a2f6c0e9c4c50fc907362a180050a82179c21c41578f621eac2fe87a08243007427b851509b900c6018801d09ee150c09086970a32103426e8437094a055a090c01d02f60a2c26f83b1039a0f8c3f283c10a9204820e6c01d09be05ec1458ae7039a074c3f241cd876205ec57382dd176104861d8817b176a0b745754031803a13dc2a18177006207345a183d109be1374289881b0a5a3a6c09041cd80620cdc1d8801d04f2137c1f1817902ee07341bf877e84f300c41d8854302ee206c0b8844108920a2409083c1077609e420187bf0bfa1f12090c17705120ec400e817b051613dc00184dd0a2e144c19e812108620bac3a987bd0e3603c451e82dd14e10bae21d83b102f6210416e83ef05d510ee00e817702f602c4599443182ee0a2400180050f6a07843f1818901e227bc4818a52866f0ec400e817b051613dc2a1817711fa2484492884305ba137c26e851310363a6c352833687c713042638ae880630f8c01883d1076200740bd828b080a210c0bd84118a922ed2202c54915d509e61dd83b1003a05ec14582791772210c41f4403876200740bd828b0fca1ed426383ef84f22bba1e8c3b1003a05ec145854302ee2b9c5d882dd0fca074c40d864514460a241e88bec80630f8c1d8801d02f60a2c27b854302ee137c26e85170a26206c42d8e9b0512029c0188ae71762288c41e8bec87a309e43da40a782ee0a2400e817b05160c5405387b4806305ec2d083b1003a05ec145803105ba03de2a58aee806305dc1448003000a1f7c0f087e30f6a0f2c1af89690fb60254018810701ee0f421f1c01d0a8605dc55983c109be206c02043e18a9628aa1e0c3b1003a05ec145817715662ccc4218b4287770ec400e817b051627ec4218a1c8773016c08343b1803a05dc5a783878a92300216fc55102f20b7a15cc1fd0169091e00c847b18820dc415c853b070e145c1238434873f11ec00c833c873b049c09082c3189d0e5e1f68624871b16dc27384d1086d08162b683a107ae08121c4c42103f10c062b38e05060215f2186c5671d3d08ae1ec822a86030c3427842e186020b821c2c4770022055419c41a58d7a06921c0c44703920f4c178843886df1104724430380320ce428e851705710c06220838906a90b86180839706060f841704301860214fc1ad8357070e0c7421c4317862e375a19ec33d02150d9e189844b09de145464a434f80220ce213dc4f504f50cfe1e984a9095e322a195c0871a790ca60078370863b11040e443178a7219f218ac315175e395c56b4315862a0c2c16e8be4862b2b9416c8afc8627112c219430f831e370472f430b85b60b5c5de430188e6119c152830108e6119c15288e906b50c0e1cb81c907410c061c3835685f313ec68d40a188fe028217bc38d07a506ce152844712a206cc1ab42f38ace0bb41da83970b4a0e841b381f885e3144c28c83a085cf011c47242e190460f4a16fc5b31abd0b3e23783d2857330e423d853b19550ade2db881a855f0e2c0e7429f8b5234920e4c4d1039107d61da829f03ea0f8c2b683a30742000473a8513120a13b417642a5877223aa14fc7c105d907d61f182a5000207d400c8c6d099e13542b683a3055e0f4c14f8d38855f153c29a841d08363894244836e854b0f8c2b68cfb07c6153c1b98e75094e15b426a88a2853f153c1f1856d00020eea133c1c103860d4208ac2bd022908ce2a38be88373096416741178946187c31c8e0f0372045a116c047045a0e0c1f584ef0466055426d42658d8212b41e94255868e0582041c531112100f6000803d006e020c12a8cee84c70a5416c817284bf112c331425d9d36191422b88d084b7085436d8e5884a7146c39042518956275a11bc4930b8908ce0088098829b143c0a6422b87d20f4a10cc4690861085e1c4846706e908161f383d282bb36640ae851d06ed074e0e98bf9098e2f9a0e9c4c3098a2fba074c22106a1019e03380e88393132c1e941bf8a3a016a0dec82f1056255416d8956835f356c1c581af115e0dca0d7ce131a1d061e1918216823b05ac19f4053882a) (ReplayFast.packedGroup 6 0x42c07d85d30c2a035c5378a5f0dda07b4147805c80eb00740bd828b0fbe02042a18003000a14f403b81e100ea0bd409987e30fd6028c0db87c70bbe042c07d85d31351028e03a801d05ea137c002817b0516000c03b81e10fbe150429e87a10b3a20a403c80a30a963a6c4ef40758102056c255801d02f60a2c3f287df000a000c03b81e10a1e13dc0bc85410a7a1fac09f8325046a166461a81b70afe164c3e3812b0dd6193c03a814b0246337c304412b803a05ec14587e50062150c0bc8c630b960a542e78ac70fd20bec21b407581d630d40bc817b0b320c9400e828b09ee01bc0a6807502561bfc39f888119d200bc44f814282b7001400e817b0516000c03b81e10a8610e40a5810b036e04fa03bc01d02f60a2c3ef80810062150c001853d06e6095c0de827902ba36640ad87e3065e1f1c03b829303e626a213cc01d02f60a2c1b987e50102095c14487eb0fbe150c001853d01fe03f41bb87e30bbe1f1c01585d3050a09e46128c2a850b265c1e58b0484f3210c2628c1e84af150c13c80ff0871020600e817b0516000c0bc80050a8214f4053808105d60a142ce82570fbe07843d0882906e61f945ca837f17ae2f042638ade86ff00740bd828b041e264c4e8884313c50dce00e84f70a2e1372142c00302f215040bd853d046a01ac3654257814e150429e82570b3a092212bc031003a05ec1428b2306e60b6c5e289bd0bda095a1b9c17b06e50bae04080a70062000c2a0817b0a7a0524083810505ea06dc2ce813f04920a1417582db06e72b644c4821304ad0bae0bd8b23003a2b8c2f681310f550a16018801d02f20b5c16c8b0715a626641088257879a1e92124c031003a0e3416b82d9163d06de0bc854102f614f411a8599186a18a42c9413f803a05ec14587df0a8214f43d0859d105201e44c989d113c6210c4dc4081814e00740bd828b09ee000c0bc80050a8214f40db842904f202040c487df03c2095c3f284dd05ea216c3f187eb01e2125c09f87a10b3a01e4124413f82f205ec11a824d0afe04fc3e34257800a00740bd828b04f2000c0f087df04ae1e8403c8285137a262426389b6850b00740bd828b0fbe001413c800303c2095c3d0807909760bac1b987c701de0a14421897886e700740bd828b0fbe001413c800303c21e8403c81790a8214f41538c690b3a20a4718884313a10bae3ef87a100f200740bc85410a7a26cc108859d13c5095e25d8005003a05ec14582790006078427b854302f2166412687c701de095c142c03102f22904014896d079631a451f4257825a1cfc40d8142847700740bd8a751476131c53f4081836e09e40538031003a05ec04082310476093412b8b2305261d540988ae30bfa1f6212bc543097610e421b84a50062007427b817902f60b5c16c8b0713322b4c14987cd0eaa0e541e580750f960c5437e841f10ed09360bc817b06e508ee11884bb04f200c400e817902f6095c16b82d9160e26645698293041e08ec3d2824d054d095e018854102f614f412b82db0bfa26242ce87b104262b7a12bc231006205ec5918293097609e400e8179178a26f4571823b02620a9c3ae824d98d20f2c18a4231806200740bd823105ae0b6c53f4231806200740bd8a3b05b22932040c1b704f2029c0bd82eb1c5e093417a87fb0ec6020403c87aa810305e42a0817b0a7a08d42c98c3502f205ec2cc8031003a0a2c0bb82570c5208c4447808119be0a1217ac01d09ee231a126c17b1c5e06dc21480a7006200742a1800302f2150429e8377062a093411a8599186a15fc2c986290bbe0dfc17a83cb135229d41318a9a86ff000c00287f90cca20043928497027d09362a0853d0b3a0dfc1e7824c86ff00740bd8aab05b229e2175c1b704f2029c018801d09ee05e42a0817b0a7a0bac26e885b0a260c541bf8b2301aa386472d859d03420e342f68215074b0b6c4c4438d806200740bd8adf05b62f5a0d0c1a10f510dfe0db8279014e00c400e817902f60b5c16c8b0713322b4c10783cb01aa1e941b9ce191cb50bae0db8279014e00c40bc854102f614f43fd872b0ec603bc3e982a71c3231a472d880f0b3a1eac03c85871c620b5c4dc42798a8638cc6cc8438836f029c00e80030a8214f426f81bd029605746cc815b065e0cc42ce827904ca0a2439587d3100e03cc0db4279837a007426f817b0516000c00287e503121f8c3e387a1051203cc10782fc8297007426f803102f60a2c001800504f21f940f082dd0296131c26280c51525052e17584c313b2052c54f42eb93a6052c54d42dd803a05ec14584df0fca00c416e80cd16210b7616e80c514850b762608400851300740bd828910662b8a144c17b118600740bd883484f3007426f803102f6099413c82db178a2f2c53f89bd0986052c3b1427984ca06f400e84df006205e40bd866b15c628ec56c898909820a4c3fd87630fa601e470c883884cb00c400e82d7045b033433541bd803a137c018817b051605e45638b230fca0b5c73241b7803a05ec14585410a7a16740db88f90f4a1e8418a83cf1c5d06de018801d02f60a2c0698aab14f20b6410787a0830b05e456680cb173503563c98293036e2182069c0cd13a9029e0028290804b14f4001886b06e6150400283a7006200740bd828b02f205dc3ed81890fbe034c14480a70f6a0d7c3f1842d08d2))) (q (ReplayFast.packedGroup 6 0x10e0bd8179046a00e401d82310492084c0d040398076017400180f1009e017427b851900720f5416740398076017428c84f7000600e429b840d08ae013c1e3817902f6014c20c84170146018c23e804302c6245c49781831042314a01cc05d0a32000c01d8039020a05841a4834700ad00e602e84f7081a115c027803b078e000c02985350832105c1ea80a3007211f402d82c1190e0d2442b405b800600e4146817902f6018c6a48163122e24bc0c18c5280a701a402e404f80760174027805b00a6017409080030076016c20a8419007205ec027817702f2079c031806b0a5e34f4018824d0162034c22b80d480d700740bd828b02f22c8c48f88fb10862452029c00302f205ec0358e1700a5034e02e817b02f2013c11a805b07b6105420c8209024200ec1e38031003a0a2c12680b105261f1c629831480b7017427b852501a606f400e805d009e00ec018817b0516150c001853d00b61474083824d01aa177c1188e0b03b9016e06981bd00ba013c01d803109ee000c0bc853d07ea036c02d837510c60a9c12180d5035a2162027c03b00ba13dc001813f01a606f402780d701e306fc08340d78a320b3c1fa40d380ba007427b854301021a5c46e83f4809f04fc02e8121007600c400e817b051613dc06b8293025203c4206851907ea0f4c1fc8467009e034a078c01d02f60a2c02e803b027e035c0188293025204842a181790d2e0994144872b0fa6201c15380f101b614743b14129800605e400281890f8e0a9c06d85190a3a048e3f180f103c1036e27b8543000614f41fa80a10552090c1ba40d780ba048400e817b051608c43d087e50476083c4bc896d098e260a069c0d70fa502c60018039003a05ec1458005046221fc0c487db00421bfa03ac0750265027e0bd8b2300ba0f1c018801d05b60924118825b137900ee01d805d0a3a13dc709817e8077034c02e817b0076027c05889891c2600740bd8ae316460a2c27b80a718f20f4c1f38adf042a055a04fc03b01a6017401884f70a8605e40bd853d046a027c2c883e707a612ac25a84b70bb6218c12680290fae06b43ea87c90ab62c5a058c03b01a6017400e84f70a86048c0588129027a020406d41298062007411640b1803a05ec14584f702f21e8417f820f0426106456680a707ce07343f283d3159212ac25880b08247034c02e8031003a05ec14584f702f226644c382d90f4208444c983e707ae029c1e981cd0fca12ac258899101631f8c21587e08077034c02e801d02f60a2c27b8543000605e400281210076048c0f087e50f42059c2828321025204ec4c78999029e261c44184c1097e1924108856f1326020434b8131016210344c683ff0832105c3ed86890dfe1f9c1be837b0d6904ee094803b003a05ec14581230f42017417f820f083206f404080b0825300740bd828b00ba048409187e50076034c4c4828905fe020420c80b08247017406981230062007402e8081045901d616c820f133100ee069805d078e00742a1800302f205ec29e8209046a166461a8129026219d418a8133027e02c428c808100ea0a341268e1102761a4c43183790bb600ec71181cf067904fe709805c826700c400e817902f63994591413187da0f6c058412982f605e411a857f00ba164400e81210516000c002854102ee07843f287eb0fce059c19281310752139420581290dfe381c36686a307560136026881e826300740bd828b00ba04843f2820901a60f1c00187dd082602c428c8081037a0b74144810b18ae0a340b9898e82531fac0bd8179046a15fc61a85990832220409d80b10fb61f1c28c82370fc5048e70980b081b70f4c20a81cd00da0d5a069c0c9006102c627b80030a7a0f4c1fa84ab096a0dd2053c51500ed028e00e84f7000a150429784db1be102062a18db080bb00c400e84f702ee05ec040805d014e034c09180b1167e0b5c16d80a309be0dcc42e875d02521d0c6d480db0f7209cc50f40b18246034c053801d016204c426f82890ff504c600e817b02ee2ac4018885d026233b43dc413184e609d44fc844d15c1048e0bd805d003a048c18a80a7006204c409982d913320f2c583413393120f2c56c4131803a05ec16b82db178a0f2c4de412381a6029c001853d10b60ddc28d84810295034e053805d010200c400e84f7000605ec29e80d302620b5c16d8bc5137a0f2c1e68123061504c606980a700ba020400e84f7000605ec29e80b113122b641e583cd062a048e1248e27021e0f4a058c03100ba007416c80b10a922c6206bc2650511034e27b801d014e137405187fb00ba05e42a0817702f614f4069884715c62664569820f0f4a08d461a859311c22c640d8877881a717f440040a38ff6029c02e808100620b5c098828904ae1d7203cc3a5137901d6018801d02f60a2c2a1800302f214f42ef810b046201d43e88029041a1d8203ac031003a05ec22d845f0cd60b5c5e4405d810200142a0807507460e9c02e83af00ed017600e817b05161f7c03a80050a820e9c02e87a1000614f401884d10a2e167441481e100f2034a03bc01d09ee150c26d813d07a501762a0800500ea0e9c1d1817b010205e429e82350b26017420e825080bb00740bd828b0fc60014001854100ea0e9c45f81e102ce05dc0bc859911821e3411a857f0062150c29e87eb036e185c19287c70bbe) (q (ReplayFast.packedGroup 6 0x9bc6524053803a05ec14580210f8e00c40bc803e80a300740bd828b005e1f1c018800302f20434084803f819200a2010c025003a05ec145802f0fc600e4018800302f200140bb803f01220224197804f0f421bfc07e82410fd6062430b832300420a8c42b8023057e1dcc01b87e905aa1ed400f868504de243a010c01d02f60a2c01787e30006001401f804f01fa062424b803901221e843f583230a12022437f82410a3a009403884f70a8614f42e585db04861f6c2078021014a18b408e86e10d5a18442318429097a136c3f2403f851a0f1c012801d02f60a2c01787e3007201c401884f70a86000c002853d03c2142c01f87eb064a01bc326864f0d5e1bac02885cb0bb6318c0118141020e12dc11583dd02421a5c0de87e5051200ac1088693092609b2028c00302f21b7c153403f803a05ec145802f0fc6001400181e10a16009401c80710a8605e41888349065a05443f587a10506193c375803f054e041c05384390fca31e401c801d09ee08ac1ee81bd051200ac02d821108b2169c58584c7183900fe3f587e30a16172c63185831bde1f9a012c01d02f60a2c01787e3007200c427b8543000605e400281770a7a03ac01f82930f8e0a9c70c8025009e015c02182c3078e048434b85db02821f9425b82d1068a0cb455b828907ba1e84049802b042202a422d8207028a258460e878d0e7e01540ed404f82f20a9c2a1853d065e176c01182a08087000c002804f0131009600e817b051600c401f82930f8e00e427b80050a82009402183a709b6145c06c804f865a075a021c0eb02f200740bd828b006200fc14987c7054e00bc01c84f70a8614f411585db004612dc0a0832f00ad00960758179003a05ec1458031007e0a4c3e382a7005e00e427b85430a7a10d4012822b095e176a012c5430872134401c84f7000600142a08024807f03ac00e817b051600bc3f1803909ee150c00180050a8200fc021804f08720144012c3a31226107c1e98077088a0092028c02f0a8603ac01f804f086a00740bd828b0fc600e427b800302f2001429e822b027a12bc0c485db01e60a9c3e3404f807200bc00e817b05161f8c0218541199e13dc2a181790a7a08f4051833707a5010e2a08ccf0a8605e4002853d07d20e9c268851701b208f40eb832d0bbd00fe00e817b051600bc3f1803909ee150c0018005037a1a5c21c84dd06e603640f081d701f60cb43e3402f803a05ec145802f0f4200fc29785190a361f7c0eb87eb0692010c2c085ad0fcd010e00e817b051600bc3d0803f0a32146c0eb832d0f8e0d1c3f580050006078419285130fca14b42a084f70bae140401c8071006205e40958b950dd60a4c327806e807f00740bd828b005e1e8401c84f70fd6047c1e9803f0fbe010c21280ad0fce037c2c0816f0ee5010e00e817b051600fc3ef802f0f421fac01c84f700060014489809502a609a407f83f70a6e1dcc02887e6807f13dc08f83d307fe00740bd828b005e1e843f58617007201c400180050456103420c841708260aec26e87db0dfe1f9c3ee81e10fca05b412784e5064a1444021871f009a18c466b849f0c5a1fa4324802300de053c096873f093203ac01f87e0809b15040bb817b0099010e0b684a1004214a431a8646805f00bc01c8003041200146c580990076129427b840d06b100be1048039003a05ec14584f700861c7c255802f0076146c02983d2807713dc001800501320a0c28c83d2805f00740bd828b00861c7c3e38209007200c400180050526064c01d877301fe0b340178092808700740bd828b0f8e0c6c1048039006213dc2a1800302ee14f4086816b0566010c08285f102a61fac30b811f07a6013c02984dd052a064c3f287730a06016c23e85dd05122adc108820b18c61bb468382ef03de06e43c6405b803a05ec02d886d042230c42638b1c80b72f0c1088c22808700740bd828b0f8e00c427b8003000a010c077829303c2146c0328053803a05ec14587eb041200e427b8179009e13743f28b951052160c3ef84170fcd013e00180050a820b9c1ec841f012d010e01881790076032451c403b82ee05ec48d821114a2152c53d803b02f6007453f8a3b051613dc53b84c5195e1f9201dc5430ce500e600e817b0516000c0bc8005007600e40218d9900a606240f0804f0f8e03bc03482350f420bf410980631d71013e01d8003003a05ec145800500a6062402e84f7008610343ed84a1007236640f08519009e05e412682a70bb21fac3d085cb0fd20c8c28882bd00b615fc1eb8c6307a61b9c252861f0fc2179416985bb00b21ed202dc03902f20a9c02e84f70086103428c811306ad014e02184570072013c02e83c70062007427b800302f200140bd823100a60b5c02d81330526314c18a858d07aa028411a8e7c80a700e4118804308ae013c02e8031003a13dc0bc817b16460a4c0298069046a092410a8e1b0f3e0c5415383d5014101a602e84f70086103402783d7115d014e018801d02f601e2021c039009e00ec02e817902f6014c28e83e7046a01a411880430342016c04f898880d305ec0bc805d009e014c1f382350102147401c803b003a0a2c02b87a105fa084c0c28063841e29e2029c04f00ba00742a18053039a10d4036818080b700c400e82d700e9015e001800502460622029c4f7009e001400e84db1c09) (ReplayFast.packedGroup 6 0xa2c01487c7003e172c010857f0072150c00180050a8214f43f585df0bba185c012831f00461e8410f822f06a20bbc015808704a6024437f81890fbe164c63282b10ee613cc15986ed0496341a015c01d02f60a2c3f580250f4200a42a1801f0a7a17742ef84a90f8e0c7c2e580210afe00e4038803109ee000c002854103c2051c019851101160f4c63187df08ea1bac320864f037a0a4c4184029803e172c010857f007201c4018801d02f60a2c0018179000a00ac19a833b00521fa40178d8b0fd6078401285110f42318c11786e70dd6187c327806f01d60a8420482c3057e1dcc0c487b5022e09dc6ef4029803a05ec14580290fd500be00f85430a7a17842ed402b803a05ec14587eb003e172c010857f007201c4018801d02f60a2c2a1800302f2001429e8617004a1e8411780290fd2176c6c581e102ce14441928c630dce1bac370861f0c9e01bc07582a1055a0b0c15f868103121ed41388dde8053008401c801d02f60a2c01287a1045e0a3400f85cb0afe01c40018005004617640a087e301d61424014815503c20c947334029804200e400e84f70a8600142a0853d005210e421a84dd095e08ac1d181c9083a164a014c03900420fc400e817b05161f8c01284f702f2136c3f2838300562b1c0cc86590cf200a41e983df048a1f7c210835f0fb500a6011801f006200740bd828b02ee12dc25785e90fc22264215813504d50096010803909ee150429e8209068616741f983d300f6008401c84f707e6007c2a1853d0172176a00fc021007200c400e817b051613dc2a1854102ee14f400f87eb004a1e846d383430b3a0c8c1e983eb0112123c09086ff0fca05b412080290f8e362c0dd87e30d2e0ab401182bf156e1fa416a80550f6900a600e817b0516007c3f580210a7a1504012859d00720fac09087e50a061e8404486ff048205b427b8da706860f4c24783230b2a185c2bf803102f205dc0148295051e064c63187730dce1bb415882610c3e341c3f485e504e2072c16387b4805300740bd828b003e1fac010853d0a8200942ce803907d604843f285030f42022437f82410686369c2bf807109ee061c0de85cf067e1fa2012c01f004200e4018801d02f60a2c2a181790662009407582a702be1f1c28d851705261f8c1f884390479009600e817b0516007c01c80910fbe021c37f840700e2000c0028025055606ec18c818900461dcc3f4824b089d009600e817b0516007c01c80910fbe021c3f580210afe01c427b8003000a1f1c012891300520f4c6c387db023e1f8c30a8d4d020500a600e817b0516007c3f5831f007202443ef80870dfe101c0b6850d0042150429e85930c2e15fc0388005084210743ed83a30fba0dcc3f284e506ca08dc25087e301fe1c7a012c01d02f60a2c00f87eb004200e42a18179000a146c28b81550fc60fc421c8ded0ba6077411e401f803a05ec14587eb000a00740bd828b0006008401c84f702f2009401487c7054e007c04c828307e60f4c01787e3020e12dc16a402f89ee008401c83f30171007e002801d02f60a2c00181e1007201c40bc802500521f1c15380eb00de193431c864f064a185c0b3802102ee0cb4431821f0546215c080834b00460afc3b981890fd21ed42518115026e330400f878d0e7e1bfc03082068053001400e817b0516000c0f083250a2200842bf803900e200c427b85410a7a0a5c2e985cf00de1f8c3f4864f0952008c375803b028e00cc04583d30a2637b40954025800a00740bd828b000607841928511004215fc01c80710062318c375864f018a01ba010c039003a05ec1458003000a14f401787e3004a00843ef8377006e1fac01480430f8e042c2e98aa915220f246a58a98805300740bd828b006e1fac01787e300520b542e9802303761f1a014c037003a00840bd828b0fbe00e4018802902a600fc0648b1c807f1fac414858107ee1f9a014c037003a00a40bd828b00421f7c0128aa902be0cc44144029806e0084012801d02f60a2c01787e3007200c42a18179009a1f1c3f585d3007e145c0aa84390fca00a455784c5153900fe00e817b051600bc010804d0f8e00dc001803102f2042c01f4037804200bc2a1853d006e177c026c0390086055402740378b9600740bd828b00421f7c017803900e2150c0018179000a05dc29e87eb0bbe176c021832f009e03f40c4804d0656066c1fb86ff0ee600dc3f3801f0b02246448581b10d69013600e817b051600e401087eb005e1f8c3ef850700e213dc00180050f42025c414832318c61ba435381030fb6108c25983d2804300bc2a1853d0042177c00e817b051600843e38025005e1f8c01c80030fd6174c02683e90a3a02040de810b03b9013600e817b051600bc3f180210f8e1fac2e985090c2e014c028803900e213dc12187db0926015c11583d30242016c1ff8419082e104c3f287a10dfe1f9c3ee804d02da093c272863080af00740bd828b0f8e0094017803109ee150c0018179096e12bc084843500522abc54e84db03a5014e18f87ea80a300740bd828b00421fa4028871f005e1f8c3e385d1056a125401c803109ee000c029810b012202243d086ff02da015c02d824100aa08ac02e87b480b700bc00e817b0516150c0908697037a016c3f2405d8236213a02bc17902ee05ec5988b7304222cf202ac61904ea)))) (q (q (ReplayFast.packedGroup 6 0x3145a483cd102e014a0afc0c51699056e08d8042821316cc0384103817e259a06ac81b017e27aa021c677009a040c01480d50aa6153c08485490a8e2dc45bb804316e904262a9853b0212319c5b68b6f00870f3410a80431cd504262a5881b017e28d2081c04d021216dc01f8102821300a40c883930212056c081804c82b711ec00c895f18820fe46ec851d189e041c16182a3068a1822084c15f009b01340ad810882bf0e4c093810281ab058c06a4103818a040c2a58549154503d66d586270d3a03d4737414d88f6257c62083f90a5a147402f8111073d049e23d8019072e006423d8111042e0ee402f839d04aa049a026c15b168d00a60b4801b0aae0e4c0a6815f08f601343588c410052058408384b500be0e7c45a815a82c308e428e80e102c100a60b4802902bf05340b4816f00ea057c05cc0b913f5057e0af801b0aae003c10b816c82bf0e4c01b80c302bd04ee09d8a8e827b04f4546416f829a2a1c0618aea829b05a41c980c902de053401b402987260534014416f817e032406281690036155c1c9800f042e00dc4f4816d8dba112c6b78125114a038a0b4c169170205b423d816f0a7610d42a38449170905be5c0804d0a8e2e120b6ca6101862b120b4c0c502d214ec11f847b003230e421a811102d7206c36c8441048e0cf20b4c0bf019205a423d86b118820ff418989f682d303240628a3882cf032401b41638a8e15244d3415f8a92294a0a6c5571aa63104358847b0036085c1b483fd0386017c00e8127029a0ee20aec5471811056e2a385491695055e2a385491675047e2dc81111036047a0aac5470a922cba0a8c4410701053e1da830c829b11ec181414b876a0c02017c02f18b5051e22088e8828736fc0fc41418b6e224a03ac0bd00e901de0658076806300c4741413f87660d6a079c17d01e5021620a808481ab03544d140f9827e2caa031c0f9166d00a61c980290192018a09fc54b174500a65a3813f08f62e042ab8029021104fe1c9806301862a1a09ec0bb145904ee05d8a2e826f03cc0998b44826b151c5ae413380aa04c606480a081030324040412d8a8e2fd2095c0cb014103ce02a80f3014104a62a589c882470f341cc41218192030c4ba411f8b72006461c847b09a610d41dc833910f20d1c24d411d92f6151c4bf40f3823a237c079411d817a03242a48a268237153c00141178a96308208ac0bd1439043605e8a26821708cc5f641098a962ff207fc54917d103ee1468c4881e7032c30180c9016102562a5809481bf152c06f40d58a962772053c54b17d902562a48c268127152460d405580aa019e2dc84d70ae210e421b84a5076a25441c0841503f1015602a810901fe2ae202ac0550126019c023857109ae0e9c1f48683070637c46c985b90322156413d82190549024e06a8055021203ec04a8093014d015608480fb00a9029e02a80a70cee0432053c94f0b72135c0f88549014e10e421b8457094a03cc22383b5040a2c4a053c0a701e30ed4170409581f6042404a8055012703c42dc8092812b03ec0848ae909ae334c04a40f18b72135c21c843708d603c2084c10b0212013a089c5491389042e066810a821b152c4ca410b880a042621480fe820729642a38a5c8203269c2a389a281ff032407f40fd81fa2d5207fc0fb01962d1207ec54716ad03ee0658549019202f45f88a2709ae16e462e40f98a962f3a079c3cf0da2312a078c477036503be2a48bc681cb07c462540df8a92277206dc54b0a92305206cc0490521035e2a48bdc81ab15c46ee83b70da60ff46fc40d38a922fc205cc0c9017a030c4f740b18a962fd2054c045044e3712050c0a10a922bac01b80808143028401bc0630a922acc0548036815f12ec61c4063806e14ec40d8062815b151c56740a98a76206c05f89f480a7014c301805680a72aec3018052814f152c3018af88143028c05040a5802e089407c8e4c8147033455c40a1880a2aca040c0cd0101027e22981cf06b60de41d48c54813303145594097819a0152032c54900c902562a48adc8127031403a881b13d102462a38a0281172914044c5471491021e2dc803e810322ac584407b9626151c58d40798cee015c0298aba80ef033406089fa80eb02ec05f8a3c8007000c68140718006088a037c003187d01b60018c6a80d7000c0b4406980061532033c0031cc5018600185c0800f000c003405d8006151201bc05d00c200da032c0c71489018e57580bf140101862a48694806f017401b805680bf35bc23d8367188100de02e8055006e014202ec04f006e2aec02980511571016e0018d5e80a33a6c32282f9118d00de028803700af15242a58b14801f003c0d740558a922c22029c547157d014655d8547006e2afa027c0cd1565013623d8028808733fc32b403f803211ec33f8c38807708046d14039819e158c6d0403780061592019c04503c900c61408c5b039e00d4017401f80060464626845306b61ae40728307003d00ae200802a805f114c033835a80572bfc58086770a8e2c0a014c5b3003219fc665402584fa071a011c38f05ed00861ac83a906f235c200fc4fd00be051200ec47b086500164378e0d11b5000e00185490009000e0018031003a05dc0bd8b3f015e211a002c0030062007400282d705b22c62002c003006200740bd8add05b62f4a001c01d02f6) (q (ReplayFast.packedGroup 6 0x172038c0c9012d018e062806280c3012449b401b80c2006c55a80c91681018600d80050182001400d80a280bf154407680a48037006c03880d6807f12d41c8401b807e0014069805f025607d42ab801b0ace0ed417680610619017e04d805f01aa2d0204dc09b00be035a04dcccd00be0132042c8671129017e02f80710c0603f2038c05f019a01c433b89ce80e3036c02fc005019a0214039807f000a024a028c01d013601fc656805100be180c03e405f803a32b4002810905be01c2028ccad003a014416f805e80a300746568051003a001403e8109801e2d42001c5510005041e301804c8207032c34a405b8aa2016a045c08b16c500760818cad003a0282039c0731689040e656812a816f0a741148332811715fc045401b8036155c05b82611a4d021600d855705e60bb46dd8d671bb6021206acccd0099022e007808b000a2d0404cc0bf141501ce03f8b58801f003c5a480c91579003e007839301f2042401b400f801e04c45a1400f81f2003c1ae8099008201242258007027e0ba444684d100e6035204cc0470132294c0648a3681f3028c060c04f16890266061809880df040c4cf4041808203e4559404f8196013a023c04700dd022e07880c0801f041c00786770115015612e804c801f041c02a800f006e2d0c084c0210081041e02a800f02562d1207dcb650a8e2d82076c44b02321ae464088908043112c010835a80ab04c4007c00f00aa02bc0454055801e2d240668b62801f01541ae83b5001e2ccc07681071b26178c07d4107926e030650480c1168903b60238341133d003e02a80a3015e019c00780af076a159c08382cb01da0dbc1ab835b039214ec0a783a10e4636746a74107876a0d7407d804706820d6c4c2844b017a259a07dc0af076a352c702817502960e241fd831d00260d5464e87231b3a0692051c0c9014503c605f80cd141903ae22982ec80ab01540578393010202ea02ac08b010e03ec07883b51ade159c02a80eb008e0d0408040fb872602ec07cc0bf019227d207ac5b3103503c607883b506b6114c00740f1940e02f455840ed876a0b2c0a8835a81d70ed4702817509b61b041ad40bb968602ec02683b5018232cc50440bb81762d1206acdb5112204e415240bb809a02be1da8d1a815b0edc6b7408f88a6219203fc393026100fe0028080803b03245f88549168900566f3818f03fa012a002c03f08f6001400a801d07ca19f418b83710a760d4c21a405f80fa01c200ec005002a01fc02f801d000e00fc23d8005011e091c22086c6803b00fc23d8005002a041c1cf834f1a8a0072055c0ad1595017e01f805300bd02762a38a00813719dc02640298cee00a2045cb710a8e2daa043c15501f101fe002838b1a2233542238441077e0f740a38328807f01fc01f867715d6151c577407f8cee00fc062808a80c702fc4f4403f818619dc064807e801f055c031400581e2021c00780050cee00fa043c005018a19dc085407d8a92045a038c13516b5010e5c98547172d00fe54b8547152900a65c285471701003e00780ec804f057460040058cee00140148027072603b408e4029804e00141c980710b66003c08e402781d6001406281211315001600280270aa611e42dc802901f60014013811b0aa6021c48d4027800a02742dc8029004e047c301803f10e602ba01fc0c5007d009e014809d000a010c2fd8429023e237c301802700fe16e463b8299017601f45144027818a009c0648295079a085473586b30cb6195c34f86bf024636ac2c584e5099101f62dc83cd042a03d462484bb0cb6195c68c84370c561a7c35f847306da0dac055807d0246162404d83a90b3e109a057cc05151a02bc084409d8236001201fc0d51559009e55385471541001633b8005013a154c2db803f00fe009c002809d0aa616dc23c8029022203ee63484bb1b561a7432a80fb0bbd04462a985b7007e0adc05f89f0813b009c1c980ed0139042610a8dab0c4e1a740a4865519f2313a076c01908f604440a6853b087205ac0b8409d804e0014014804301da2a345478a89079a085467e86c30d8a18ac32e807d1aba026c0d58e151292027466388ee81db001433b80c9011503562a38aa480a714ec40d40278086153c013810900a6153c0028393024e01fe5458547150d014e084854f000a010c01483930192049c0c88a4d1496098c0298a3a801f153c0934005818a003c0148005017631a425d80f5028228a2002c00f01d6010c01480c500fe16cc05d8005103628a2002c21501aa065462481ab1d06001206ac3cd0cb6195c34f86bf1b56162c25d8cdf027a182c09d407f818a00a4061807f0532301c2a38aea80ff010c014800f018a03ac0c882a701aa196c315869f02b6085403f812301da0ea41ad82b91ade33540b2823510bd056e601854717f503560cb8199035639a4743400f8a9e010c00780278b6e07a2007c0c50212003c603854717fd003e0218109005203142a782990072003c06180bb15d6151c515895b125a112c04e81b506b20de4013405383fa153c710800f053e062a021c029008603cc029899f0052010c0798053018a047c4b740538052010c07980d50aa6021c029815b0192294a0adc0c300a501fe1e6807e81ab056c014804301e6057c06a811f14a50356014804302b6057c07985b9023e03520afc0f302be) (ReplayFast.packedGroup 6 0xcc33b80a900e6152c2a381fd165500ce0378031008600cc2d980730a8e2e0412f80730a8e02fc50b40338cee01cc01f8086801f017c002800f0062010c03a8b83006601bc12f80bf143101d60188043004201dc03a8a1480ef032405f89f6807f16ec40d803e80cb0194028406980d20142024c0050091017e33b8072805b00b402f40498cee0122026c6770099004e009801a80eb02f4562400f8a96003a039cb8501922b3a026c17d010d010e021804d1721010e33b8042801f003c593407183fa15a46d1404f8dba0804027818a80af015c143406f930e03244d54003800e012c00180ce80b707dc02d806d83ee078c6dc80e880d707dc068805b0442078a032c0e100ca013c182406980ca080c6db4065802e08740708351053615440708267034d018615f8eb680b70b8c17240599bca0a74100404f84ce080413f404d819a2df2024cb8b0a8e2e32023c047019203345644047958a032c5bf4031809200c201fc1fd1c4237041848286806f0ed41ad8e9d016900d61df82010169002601a803f001200dc004854700bd00fe01a8009017e032450180c9017e002404e4037945602f45774035801219dc013c077004d00c62b383b50a4500b605f80c91401009e01380bf017a2ba2013ca25019227fa00cc01901660a046f340238b5a14cc02c4019889a24c2004c00911be009c00c8022804f002409980198102064400480190017002c09680970015009603f8af88047041c00440198b62114c01881a88017040c5f84009803200e4005844b06b235bc20d8005006e002c00c802d089635bc07a80050012229435c8023011603240628a3e80470064012800b1ade0adc2258359005a01ac00488a501c600d40c5820103221ae41538033051601c40118159103615e40428333041207ac1d480f5007e008403d80471bd2032401340478d4218740ec80c9176d00fe015804f0a8e03245f4402d8016112c1ac8d6f083600140168037872200bc041402d801600642258359006e01c40168e69006a224201bc09b0015007e0388d6f077e0d6401f88908033002c00c801f006e03d4026401f88960154023806b003e02b41a58891028a0b24073404f81922fb200cc00b089635bc1da804f01ea001400c807c805b112c0258891005a001a017c005007e238a00fc0f50896226409c81248033036c33180de8017064400c802f0032002c0fd80710c11006600c80610015006600c80f90132024a00cc019001603e402d801f00de034a00fccb30752073c1bc8065055e007c036809f098201d468b406580d20192036c549018e2a82034ccb3075201a4039806c80eb0f240ff836080e713040ef839b0a921a74066865512523a144e2406d8a9201bc60040698a9201bc5fd401981f2006404980f90132006602d800b01f201bc06985af00de32cc1d481cf06f20e1c260839b0a921a74038868f0031016e07c805b0129002e039800b01f203bc0668410801703e40388069076a07e41ad8cb3061a002c036406981f201a4069806f012501a607c8069011e026402d8cb30752027c03a85490d4218740668bfb01ca2562047c08f00b501a607c80710ac6016c0e78cb300d20de41d48099013e01d434e868f0a92033400ccbff06c6031c5ee8019150d027e2a480cd1801026606680fe80db36fc1a68608801707e4036894d076a0d6c18683890722159c03883d305e2081428b800b012a0196065806480ff151c57b407380fe229c039407f819a229c03f80978a8e0b12045cbdd0a8e2f82042c53f0a7608bc2ca407f81962baa03ac4c1073501ce0408bf50a8e2fc200cc0190a9e043c0428ddb1a7100be0188c5b1d0600bc12c81d080c7054c05b405d80ba0324031406f82fa01fa017c281005d015e5ec801a80a3014400d4055888e04fa00ec01d0035013e027805500ae268407a806e80af013c066899e80ab0404027c055009e015c5a98075011607d4039407580aa013c00d8b29026e0154027807516b203ac02a804f00ae2d4c03a806d16b101d602a804f072601ca026c0c9009901c61e1845106b501b60fa82ed029e050c1a68cea80af015400d8057009e2ca409b8b29168a2da40368b59079601d2036c00f00da2d9c1318b35009224dc078405780ae016e066804c80af03ec02ac05500ae016c00280f50131016e0028b4080af015400280fc80ab01541da8d6f008101560b380550175006e04b805700e2267c00d805b00aa2d0a02dc05b012f015c0388b4500ae013a03ac09f01e101c6098807100b7006c02b800f076a016c4a6835b088e10bc102407180ae028a02fc10d15d5017603a80b880af015c00d805f00e2028405280a715d216cc04b805c814f03ac03b40a580e2015c07b40978682262a02ec05d15d901c602b8113012e015c00d8071014a02f407a825d1445029604b80af00e3006c04b805700e2025c02b80cb017a03ac512409b876a35ba04bc0570099017e02b840500ae017c04b80cb0cee270a04bc0570251017e02b801b012e017c33b8071819602f45f380711449017e04b80570b42026c02b80bd018602942a58c0314562a2c00b805e814b006c02b80bd014a00841f040a580ae029a02fccdb00bd026e02b80cb0161025e02b80d9012e032c5d980f50229025e02b80d90b4101c6229866280af04c403880af0192015a02ec5510ada))) (q (ReplayFast.packedGroup 4 0x3c0288011000619dc01b8017000e00e4000881b009e14ec465804a8023000c33b800f00a200dc00b800700d200e4000828b009600440e181c100360082001c8df00060104001805101e60132001c003001f002400780288007237c02e80670002005c00180070026004200ac1c51c2a178c65a8dbd002a015c0e280118022062c182818d00b2068c00c808d00c1008633b835902e236fc29f80630075006e2238441070a0f4c0318034802707140e081c3002216e446f81d502e221e40ce88b902a60412006c677038a00346a9819f0aaa206c00981708033086c11483508027071400685e3196a207409780dd1c9e00f475a400f801e03140648013003200246b7881b015a015422583ad0a7622440178d53023228e200cc02d019202fc00c4013817e032401580131402006633b8090802703140648013148a031406480130cee0222009c00f0012032400980190155004e00780c900321b74009802100ca01ea00ac0531aa5004e00780bf019200144fe80190049003e06480788003002400a80010026003c0fe8677061e37040364015804e000600081e50025000600080450026003c0fb803103fa39dc02780150036370402d806d00460c9c721401b8026003c0fe8e7700e237040354013801e006c0228013000d003e0238049001e) (q (ReplayFast.packedGroup 1 0x1400380010015001e0008080800b229c00e4003808e00060008003001e014401c8677002a0032000c003001e014401c80050002112c00f400180ba) (ReplayFast.packedGroup 0 0x12000c00080270002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23862 : (runProg 6 (evenMask 217) (s23862,get4 s23862 0) p23862).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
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
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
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
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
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
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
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
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6325 := (m.poolC false [12, 51] [15] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6657 := (m.poolC false [51, 54] [15] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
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
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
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
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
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
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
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
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h66 h77 h89 h98 h116 h118 h126 h127
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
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
  have u114 := (R u50 Z2522 50)
  have u54 := (R u118 Z2734 118)
  have u128 := (R u126 (R u112 (R u96 Z3306 96) 112) 126)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s23862 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4646 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u118 Z1134 118),(R (R Z7196 u77 77) u116 116),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u48 Z2032 48),(R (R Z7722 u89 89) u116 116),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R Z3157 u127 127)⟩,⟨⟨Z328,(R Z6109 u77 77),Z328,Z328⟩,⟨Z1353,(R Z7344 u89 89),Z1353,Z1353⟩,Z2233,Z3614⟩,⟨⟨Z548,Z6793,Z548,Z548⟩,⟨(R u96 Z1548 96),(R (R Z7462 u77 77) u116 116),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2401,Z4010⟩,⟨⟨(R u50 Z896 50),Z7066,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R Z1840 u34 34),(R (R Z7582 u89 89) u116 116),(R Z1840 u34 34),(R Z1840 u34 34)⟩,Z2795,Z4298⟩⟩,⟨⟨⟨Z159,Z4751,Z159,Z159⟩,⟨Z1185,(R Z7239 u89 89),Z1185,Z1185⟩,⟨(R u112 Z2073 112),(R Z7805 u116 116),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3335⟩,⟨⟨Z375,(R Z6301 u77 77),Z375,Z375⟩,⟨(R Z1407 u89 89),(R Z7384 u116 116),(R Z1407 u89 89),(R Z1407 u89 89)⟩,(R u48 Z2260 48),Z3670⟩,⟨⟨Z613,(R Z6818 u89 89),Z613,Z613⟩,⟨(R u32 Z1580 32),(R Z7488 u77 77),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u48 Z2458 48),Z4082⟩,⟨⟨Z980,Z7088,Z980,Z980⟩,⟨(R Z1918 u97 97),(R Z7619 u116 116),(R Z1918 u97 97),(R Z1918 u97 97)⟩,(R Z2861 u54 54),Z4378⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4907,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u32 Z1209 32),(R Z7299 u77 77),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u98 Z2164 98),Z3452⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z6613,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1444 96),(R Z7409 u77 77),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2312,Z3823⟩,⟨⟨(R Z719 u77 77),Z6903,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R u32 Z1639 32),(R Z7513 u89 89),(R u32 Z1639 32),(R u32 Z1639 32)⟩,(R u113 Z2517 113),Z4154⟩,⟨⟨Z1016,(R Z7120 u89 89),Z1016,Z1016⟩,⟨(R u118 Z1966 118),Z7663,(R u118 Z1966 118),(R u118 Z1966 118)⟩,(R u126 Z2978 126),Z4454⟩⟩,⟨⟨⟨Z287,Z4996,Z287,Z287⟩,⟨(R u96 Z1245 96),(R Z7321 u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2211,Z3510⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R Z6758 u116 116),(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1490,(R Z7431 u77 77),Z1490,Z1490⟩,(R Z2347 u77 77),Z3880⟩,⟨⟨(R Z774 u77 77),Z7018,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z7546 u116 116),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z2648,Z4230⟩,⟨⟨Z1084,Z7168,Z1084,Z1084⟩,⟨Z2014,(R Z7702 u89 89),Z2014,Z2014⟩,Z3052,Z4526⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4678,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1148,(R Z7204 u89 89),Z1148,Z1148⟩,⟨(R u48 Z2041 48),(R Z7731 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R (R u126 Z3207 126) u128 128)⟩,⟨⟨Z335,(R Z6145 u116 116),Z335,Z335⟩,⟨(R Z1357 u89 89),(R Z7349 u89 89),(R Z1357 u89 89),(R Z1357 u89 89)⟩,Z2238,Z3618⟩,⟨⟨(R Z562 u73 73),(R Z6800 u116 116),(R Z562 u73 73),(R Z562 u73 73)⟩,⟨(R u126 (R u96 Z1558 96) 126),(R (R Z7468 u77 77) u116 116),(R u126 (R u96 Z1558 96) 126),(R u126 (R u96 Z1558 96) 126)⟩,(R u48 Z2407 48),Z4026⟩,⟨⟨(R Z931 u114 114),(R Z7070 u77 77),(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R u98 Z1846 98),Z7598,(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R (R Z2810 u51 51) u53 53),Z4318⟩⟩,⟨⟨⟨Z172,Z4762,Z172,Z172⟩,⟨Z1191,(R Z7244 u89 89),Z1191,Z1191⟩,⟨Z2083,Z7828,Z2083,Z2083⟩,Z3385⟩,⟨⟨Z380,(R (R Z6325 u77 77) u116 116),Z380,Z380⟩,⟨Z1411,Z7393,Z1411,Z1411⟩,(R u112 Z2274 112),Z3688⟩,⟨⟨Z621,(R (R Z6833 u89 89) u116 116),Z621,Z621⟩,⟨(R u96 Z1600 96),Z7494,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u48 Z2471 48),Z4098⟩,⟨⟨Z988,Z7093,Z988,Z988⟩,⟨Z1924,Z7628,Z1924,Z1924⟩,(R u118 Z2870 118),Z4398⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4913,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u32 Z1216 32),(R Z7304 u77 77),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u98 Z2170 98),Z3460⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z6729,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u96 Z1451 96),(R Z7416 u77 77),(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2318,Z3829⟩,⟨⟨Z724,(R Z6921 u89 89),Z724,Z724⟩,⟨(R u96 Z1645 96),(R Z7518 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u50 (R u49 Z2526 49) 50),Z4178⟩,⟨⟨Z1036,(R Z7125 u89 89),Z1036,Z1036⟩,⟨Z1989,Z7671,Z1989,Z1989⟩,(R Z2996 u114 114),Z4474⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5063,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u9 Z1260 9),(R Z7326 u116 116),(R u9 Z1260 9),(R u9 Z1260 9)⟩,Z2218,Z3519⟩,⟨⟨(R Z511 u66 66),Z6765,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R Z1514 u89 89),(R (R Z7437 u77 77) u89 89),(R Z1514 u89 89),(R Z1514 u89 89)⟩,(R u48 Z2361 48),Z3884⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7042 u89 89),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1797,Z7551,Z1797,Z1797⟩,(R u118 (R u113 Z2714 113) 118),(R Z4250 u127 127)⟩,⟨⟨Z1094,(R Z7173 u77 77),Z1094,Z1094⟩,⟨Z2018,(R (R Z7706 u89 89) u116 116),Z2018,Z2018⟩,Z3081,Z4542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4710,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1161,Z7212,Z1161,Z1161⟩,⟨(R u48 Z2050 48),(R Z7776 u116 116),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3234⟩,⟨⟨Z346,Z6197,Z346,Z346⟩,⟨Z1372,Z7368,Z1372,Z1372⟩,(R u48 Z2243 48),Z3645⟩,⟨⟨Z586,(R Z6807 u89 89),Z586,Z586⟩,⟨Z1572,(R Z7473 u77 77),Z1572,Z1572⟩,(R u48 Z2411 48),Z4050⟩,⟨⟨Z936,(R Z7075 u77 77),Z936,Z936⟩,⟨(R Z1869 u116 116),Z7605,(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z2823,Z4338⟩⟩,⟨⟨⟨Z185,Z4770,Z185,Z185⟩,⟨Z1195,Z7262,Z1195,Z1195⟩,⟨(R Z2130 u97 97),Z7851,(R Z2130 u97 97),(R Z2130 u97 97)⟩,Z3395⟩,⟨⟨Z392,(R Z6425 u116 116),Z392,Z392⟩,⟨(R u32 Z1418 32),(R Z7399 u77 77),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u112 Z2281 112),Z3741⟩,⟨⟨Z634,(R Z6870 u116 116),Z634,Z634⟩,⟨(R u96 Z1606 96),Z7499,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2477 112),(R Z4118 u127 127)⟩,⟨⟨Z993,Z7104,Z993,Z993⟩,⟨Z1954,(R Z7635 u89 89),Z1954,Z1954⟩,(R u113 Z2924 113),(R Z4418 u127 127)⟩⟩,⟨⟨⟨Z262,(R Z4920 u127 127),Z262,Z262⟩,⟨(R u96 Z1229 96),Z7308,(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u98 Z2180 98),Z3467⟩,⟨⟨Z471,Z6735,Z471,Z471⟩,⟨(R u96 Z1458 96),(R Z7421 u77 77),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2332,Z3854⟩,⟨⟨Z749,(R Z6945 u77 77),Z749,Z749⟩,⟨(R (R u96 Z1658 96) u128 128),Z7531,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,(R u113 Z2614 113),Z4198⟩,⟨⟨(R Z1040 u116 116),Z7148,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z2001,(R Z7676 u116 116),Z2001,Z2001⟩,Z3009,Z4490⟩⟩,⟨⟨⟨Z300,Z5070,Z300,Z300⟩,⟨Z1314,(R Z7332 u89 89),Z1314,Z1314⟩,Z2225,Z3527⟩,⟨⟨Z519,Z6771,Z519,Z519⟩,⟨(R u32 Z1520 32),(R (R Z7442 u77 77) u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u126 (R u112 Z2377 112) 126),Z3978⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z7055,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1813 u97 97),Z7561,(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u113 Z2724 113),Z4266⟩,⟨⟨Z1101,Z7184,Z1101,Z1101⟩,⟨Z2022,(R (R Z7712 u89 89) u116 116),Z2022,Z2022⟩,(R (R Z3099 u116 116) u128 128),Z4574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z4734,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1175,Z7223,Z1175,Z1175⟩,⟨(R u112 Z2065 112),Z7796,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z352,Z6257,Z352,Z352⟩,⟨Z1380,Z7375,Z1380,Z1380⟩,(R u48 Z2253 48),Z3658⟩,⟨⟨Z593,Z6814,Z593,Z593⟩,⟨(R u32 Z1576 32),(R (R Z7478 u77 77) u116 116),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2432 112),Z4066⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z7081 u77 77),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z7611,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,(R Z2837 u127 127),Z4358⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4777,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1200,(R Z7294 u77 77),Z1200,Z1200⟩,(R (R Z2135 u73 73) u97 97),Z3434⟩,⟨⟨Z405,(R Z6506 u89 89),Z405,Z405⟩,⟨(R u32 Z1426 32),(R Z7404 u77 77),(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2292,Z3761⟩,⟨⟨Z697,Z6887,Z697,Z697⟩,⟨(R u32 Z1634 32),Z7508,(R u32 Z1634 32),(R u32 Z1634 32)⟩,(R u113 Z2511 113),Z4134⟩,⟨⟨Z1008,Z7114,Z1008,Z1008⟩,⟨(R u118 Z1958 118),(R Z7640 u89 89),(R u118 Z1958 118),(R u118 Z1958 118)⟩,(R u113 Z2936 113),Z4438⟩⟩,⟨⟨⟨Z276,Z4924,Z276,Z276⟩,⟨(R u96 Z1238 96),(R Z7314 u116 116),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2203,Z3503⟩,⟨⟨Z497,Z6745,Z497,Z497⟩,⟨Z1484,(R Z7426 u77 77),Z1484,Z1484⟩,(R Z2343 u77 77),Z3862⟩,⟨⟨Z770,(R (R Z6986 u89 89) u116 116),Z770,Z770⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z7539,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,(R Z2626 u116 116),Z4214⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z7157,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z2007,(R Z7697 u89 89),Z2007,Z2007⟩,Z3035,(R Z4510 u127 127)⟩⟩,⟨⟨⟨Z320,(R Z6005 u116 116),Z320,Z320⟩,⟨Z1327,Z7339,Z1327,Z1327⟩,Z2229,Z3559⟩,⟨⟨(R u9 Z528 9),Z6778,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R u32 Z1531 32),(R Z7458 u77 77),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2387 112),Z3994⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7060,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1818,(R Z7572 u116 116),Z1818,Z1818⟩,(R u118 Z2776 118),Z4282⟩,⟨⟨(R u118 Z1125 118),(R Z7190 u77 77),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z2027,(R Z7717 u89 89),Z2027,Z2027⟩,(R (R Z3104 u116 116) u128 128),Z4626⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4650,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u118 Z1139 118),(R Z7199 u77 77),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u48 Z2035 48),(R Z7727 u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u126 (R u118 Z3189 118) 126)⟩,⟨⟨Z329,(R Z6111 u77 77),Z329,Z329⟩,⟨(R Z1354 u89 89),(R Z7345 u89 89),(R Z1354 u89 89),(R Z1354 u89 89)⟩,Z2234,Z3615⟩,⟨⟨Z557,Z6794,Z557,Z557⟩,⟨(R u126 (R u96 Z1549 96) 126),(R Z7465 u77 77),(R u126 (R u96 Z1549 96) 126),(R u126 (R u96 Z1549 96) 126)⟩,(R u48 Z2404 48),Z4014⟩,⟨⟨(R u50 Z898 50),Z7067,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z1843,(R Z7584 u89 89),Z1843,Z1843⟩,Z2796,Z4302⟩⟩,⟨⟨⟨Z160,Z4754,Z160,Z160⟩,⟨Z1186,(R Z7240 u89 89),Z1186,Z1186⟩,⟨(R u112 Z2074 112),Z7813,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3339⟩,⟨⟨Z377,(R (R Z6306 u77 77) u89 89),Z377,Z377⟩,⟨(R Z1408 u89 89),(R Z7385 u116 116),(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R u48 Z2261 48),Z3677⟩,⟨⟨Z614,(R Z6823 u116 116),Z614,Z614⟩,⟨(R u32 Z1581 32),Z7489,(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u48 Z2460 48),Z4086⟩,⟨⟨Z983,(R Z7089 u116 116),Z983,Z983⟩,⟨(R Z1920 u97 97),(R Z7620 u116 116),(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R Z2864 u54 54),Z4382⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4910,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1210 32),(R Z7300 u77 77),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2165,Z3454⟩,⟨⟨(R u9 (R u1 Z417 1) 9),(R Z6630 u116 116),(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u96 Z1445 96),(R Z7410 u77 77),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2313,Z3824⟩,⟨⟨(R Z720 u77 77),(R Z6906 u89 89),(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R u32 Z1642 32),(R Z7514 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u113 Z2519 113),Z4158⟩,⟨⟨Z1017,(R Z7121 u89 89),Z1017,Z1017⟩,⟨(R u118 (R u98 Z1967 98) 118),Z7665,(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,(R u126 Z2984 126),Z4458⟩⟩,⟨⟨⟨Z288,Z5057,Z288,Z288⟩,⟨(R u96 Z1247 96),Z7323,(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2212,Z3512⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z6761,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1501,(R Z7433 u77 77),Z1501,Z1501⟩,(R u48 Z2349 48),Z3881⟩,⟨⟨Z775,(R Z7025 u116 116),Z775,Z775⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z7548,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R u118 (R u113 Z2708 113) 118),Z4234⟩,⟨⟨Z1090,Z7169,Z1090,Z1090⟩,⟨Z2015,(R Z7703 u89 89),Z2015,Z2015⟩,Z3054,Z4530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4682,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1149,Z7206,Z1149,Z1149⟩,⟨(R u48 Z2044 48),(R Z7732 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3222⟩,⟨⟨Z336,Z6153,Z336,Z336⟩,⟨(R Z1358 u89 89),(R Z7350 u89 89),(R Z1358 u89 89),(R Z1358 u89 89)⟩,Z2239,Z3619⟩,⟨⟨(R Z564 u73 73),Z6802,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u96 Z1559 96),(R Z7470 u77 77),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u48 Z2408 48),Z4034⟩,⟨⟨(R (R Z932 u66 66) u114 114),(R (R Z7071 u77 77) u89 89),(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R u98 Z1848 98),(R Z7599 u116 116),(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R (R Z2813 u51 51) u53 53),Z4322⟩⟩,⟨⟨⟨Z175,(R Z4767 u127 127),Z175,Z175⟩,⟨Z1192,(R Z7245 u89 89),Z1192,Z1192⟩,⟨Z2084,Z7832,Z2084,Z2084⟩,Z3388⟩,⟨⟨Z385,Z6349,Z385,Z385⟩,⟨(R Z1412 u89 89),Z7394,(R Z1412 u89 89),(R Z1412 u89 89)⟩,(R u112 Z2275 112),Z3708⟩,⟨⟨Z622,(R Z6835 u89 89),Z622,Z622⟩,⟨(R u96 Z1601 96),(R Z7495 u116 116),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2472 112),Z4102⟩,⟨⟨Z989,(R Z7096 u89 89),Z989,Z989⟩,⟨(R (R Z1950 u34 34) u54 54),Z7629,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,(R u118 Z2882 118),Z4402⟩⟩,⟨⟨⟨(R Z244 u77 77),Z4915,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u32 Z1218 32),(R Z7305 u77 77),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u98 Z2171 98),Z3462⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z6732,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1452 96),(R (R Z7417 u77 77) u116 116),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2326,Z3830⟩,⟨⟨Z735,Z6930,Z735,Z735⟩,⟨(R u96 Z1648 96),(R Z7519 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u50 (R u49 Z2531 49) 50),(R Z4186 u127 127)⟩,⟨⟨(R Z1037 u116 116),(R Z7126 u89 89),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1990,Z7672,Z1990,Z1990⟩,Z2999,Z4478⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5065,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R (R Z1276 u17 17) u57 57),Z7328,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,Z2219,Z3521⟩,⟨⟨Z512,Z6766,Z512,Z512⟩,⟨(R (R Z1517 u77 77) u89 89),(R (R (R Z7438 u77 77) u89 89) u116 116),(R (R Z1517 u77 77) u89 89),(R (R Z1517 u77 77) u89 89)⟩,(R u48 Z2363 48),Z3885⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z7050,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1799,(R Z7553 u116 116),Z1799,Z1799⟩,(R u113 Z2718 113),Z4254⟩,⟨⟨Z1095,Z7174,Z1095,Z1095⟩,⟨Z2019,(R Z7708 u89 89),Z2019,Z2019⟩,Z3082,(R Z4550 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R Z4718 u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1164,Z7213,Z1164,Z1164⟩,⟨(R u112 Z2058 112),Z7781,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3235⟩,⟨⟨Z347,Z6206,Z347,Z347⟩,⟨Z1374,Z7370,Z1374,Z1374⟩,(R u48 Z2247 48),Z3649⟩,⟨⟨Z588,Z6809,Z588,Z588⟩,⟨(R u32 Z1573 32),(R (R Z7475 u77 77) u116 116),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2428 112),Z4054⟩,⟨⟨Z941,(R Z7078 u77 77),Z941,Z941⟩,⟨Z1871,(R Z7606 u116 116),Z1871,Z1871⟩,(R Z2834 u127 127),Z4342⟩⟩,⟨⟨⟨Z186,Z4771,Z186,Z186⟩,⟨Z1196,Z7275,Z1196,Z1196⟩,(R (R Z2131 u73 73) u97 97),Z3397⟩,⟨⟨Z401,Z6433,Z401,Z401⟩,⟨(R u32 Z1419 32),(R (R Z7400 u77 77) u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2285 112),Z3756⟩,⟨⟨Z671,(R Z6871 u116 116),Z671,Z671⟩,⟨(R Z1624 u127 127),(R Z7501 u89 89),(R Z1624 u127 127),(R Z1624 u127 127)⟩,(R u112 Z2478 112),Z4122⟩,⟨⟨Z996,Z7106,Z996,Z996⟩,⟨(R u98 Z1955 98),(R Z7636 u89 89),(R u98 Z1955 98),(R u98 Z1955 98)⟩,(R u113 Z2927 113),Z4422⟩⟩,⟨⟨⟨Z263,Z4921,Z263,Z263⟩,⟨(R u96 Z1232 96),(R Z7309 u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u98 Z2182 98),Z3498⟩,⟨⟨Z472,Z6736,Z472,Z472⟩,⟨Z1466,(R Z7422 u77 77),Z1466,Z1466⟩,Z2333,Z3855⟩,⟨⟨Z767,Z6957,Z767,Z767⟩,⟨(R u98 Z1749 98),Z7532,(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R u113 Z2615 113),Z4202⟩,⟨⟨(R Z1041 u116 116),Z7151,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z2002,(R Z7677 u116 116),Z2002,Z2002⟩,Z3018,Z4494⟩⟩,⟨⟨⟨Z308,(R Z5072 u127 127),Z308,Z308⟩,⟨Z1315,Z7334,Z1315,Z1315⟩,Z2226,Z3530⟩,⟨⟨Z522,(R Z6773 u116 116),Z522,Z522⟩,⟨(R u32 Z1521 32),(R Z7453 u77 77),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2378 112),Z3982⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z7056,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1814 u97 97),Z7562,(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u113 Z2726 113),Z4270⟩,⟨⟨(R Z1119 u54 54),Z7186,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z2023,(R Z7714 u89 89),Z2023,Z2023⟩,(R (R Z3100 u116 116) u128 128),Z4578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4736,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1180,Z7225,Z1180,Z1180⟩,⟨(R u112 Z2067 112),(R Z7797 u116 116),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z353,Z6285,Z353,Z353⟩,⟨Z1394,Z7376,Z1394,Z1394⟩,(R u48 Z2254 48),Z3660⟩,⟨⟨Z595,Z6815,Z595,Z595⟩,⟨(R u32 Z1577 32),(R Z7483 u77 77),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u112 Z2434 112),Z4070⟩,⟨⟨Z967,Z7082,Z967,Z967⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z7614,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,(R Z2838 u127 127),(R Z4366 u127 127)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4780,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1201,(R Z7295 u77 77),Z1201,Z1201⟩,Z2136,Z3436⟩,⟨⟨(R u9 (R u1 Z408 1) 9),(R Z6525 u89 89),(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u32 Z1430 32),(R (R Z7405 u77 77) u116 116),(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2295,Z3763⟩,⟨⟨Z714,(R Z6890 u89 89),Z714,Z714⟩,⟨(R u32 Z1636 32),Z7509,(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u113 Z2512 113),Z4138⟩,⟨⟨Z1010,Z7115,Z1010,Z1010⟩,⟨Z1959,(R Z7641 u89 89),Z1959,Z1959⟩,Z2946,Z4442⟩⟩,⟨⟨⟨Z277,Z4926,Z277,Z277⟩,⟨(R u96 Z1241 96),Z7316,(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2204,Z3505⟩,⟨⟨Z498,Z6750,Z498,Z498⟩,⟨Z1485,(R Z7427 u77 77),Z1485,Z1485⟩,(R Z2344 u77 77),Z3866⟩,⟨⟨(R Z771 u77 77),(R Z6989 u89 89),(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R Z7540 u116 116),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,Z2645,Z4218⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z7159 u116 116),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z2009,(R Z7698 u89 89),Z2009,Z2009⟩,(R Z3046 u127 127),Z4514⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z6029,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1333,Z7340,Z1333,Z1333⟩,Z2230,Z3566⟩,⟨⟨Z531,(R Z6780 u77 77),Z531,Z531⟩,⟨(R u32 Z1533 32),(R Z7459 u77 77),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u126 (R u112 Z2388 112) 126),Z3998⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z7062 u116 116),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1826,(R Z7579 u89 89),Z1826,Z1826⟩,(R u126 (R u118 Z2780 118) 126),Z4286⟩,⟨⟨Z1126,(R (R Z7191 u77 77) u89 89),Z1126,Z1126⟩,⟨Z2028,(R (R Z7719 u89 89) u116 116),Z2028,Z2028⟩,Z3105,Z4630⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),(R Z4670 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u118 Z1140 118),Z7202,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u48 Z2038 48),(R Z7728 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u126 Z3191 126)⟩,⟨⟨Z330,Z6113,Z330,Z330⟩,⟨(R Z1355 u89 89),(R Z7346 u89 89),(R Z1355 u89 89),(R Z1355 u89 89)⟩,Z2236,Z3616⟩,⟨⟨(R Z559 u73 73),(R Z6795 u89 89),(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u96 Z1556 96),(R Z7466 u77 77),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u48 Z2405 48),Z4018⟩,⟨⟨(R u50 Z901 50),(R Z7068 u77 77),(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R Z1844 u34 34),(R Z7585 u89 89),(R Z1844 u34 34),(R Z1844 u34 34)⟩,Z2797,(R Z4310 u127 127)⟩⟩,⟨⟨⟨Z161,Z4758,Z161,Z161⟩,⟨Z1187,(R Z7241 u89 89),Z1187,Z1187⟩,⟨(R u112 Z2076 112),Z7817,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3351⟩,⟨⟨Z378,(R Z6313 u77 77),Z378,Z378⟩,⟨(R Z1409 u89 89),(R Z7386 u116 116),(R Z1409 u89 89),(R Z1409 u89 89)⟩,(R u112 Z2269 112),Z3683⟩,⟨⟨Z616,(R Z6831 u89 89),Z616,Z616⟩,⟨(R u32 Z1582 32),(R Z7490 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u48 Z2467 48),Z4090⟩,⟨⟨Z985,Z7091,Z985,Z985⟩,⟨(R Z1922 u97 97),(R Z7621 u116 116),(R Z1922 u97 97),(R Z1922 u97 97)⟩,Z2865,Z4390⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4911,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u32 Z1212 32),(R (R Z7301 u77 77) u116 116),(R u32 Z1212 32),(R u32 Z1212 32)⟩,Z2166,Z3455⟩,⟨⟨(R u9 (R u1 Z420 1) 9),Z6642,(R u9 (R u1 Z420 1) 9),(R u9 (R u1 Z420 1) 9)⟩,⟨(R u96 Z1446 96),(R (R Z7412 u77 77) u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2314,Z3825⟩,⟨⟨(R Z721 u77 77),Z6914,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1643 96),(R Z7515 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R (R u113 (R Z2521 u97 97) 113) u114 114),Z4162⟩,⟨⟨Z1018,(R (R Z7122 u89 89) u116 116),Z1018,Z1018⟩,⟨(R u118 (R u98 Z1969 98) 118),Z7666,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,(R u126 Z2985 126),(R Z4466 u127 127)⟩⟩,⟨⟨⟨Z289,Z5058,Z289,Z289⟩,⟨Z1255,Z7324,Z1255,Z1255⟩,Z2214,Z3514⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z6762,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1507,(R (R Z7435 u77 77) u89 89),Z1507,Z1507⟩,(R u48 Z2350 48),Z3882⟩,⟨⟨Z777,Z7034,Z777,Z777⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z7549,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R u118 (R u113 Z2712 113) 118),Z4238⟩,⟨⟨Z1091,Z7170,Z1091,Z1091⟩,⟨Z2016,(R Z7704 u89 89),Z2016,Z2016⟩,Z3075,Z4534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z4690 u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1151,Z7208,Z1151,Z1151⟩,⟨(R u48 Z2047 48),Z7769,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3232⟩,⟨⟨Z340,(R Z6174 u77 77),Z340,Z340⟩,⟨Z1360,(R Z7351 u89 89),Z1360,Z1360⟩,Z2241,Z3620⟩,⟨⟨Z565,Z6803,Z565,Z565⟩,⟨(R u126 (R u96 Z1560 96) 126),(R Z7471 u77 77),(R u126 (R u96 Z1560 96) 126),(R u126 (R u96 Z1560 96) 126)⟩,(R u48 Z2409 48),Z4038⟩,⟨⟨(R (R Z933 u66 66) u114 114),(R Z7073 u77 77),(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R u98 Z1857 98),Z7602,(R u98 Z1857 98),(R u98 Z1857 98)⟩,Z2816,Z4326⟩⟩,⟨⟨⟨Z176,Z4768,Z176,Z176⟩,⟨Z1193,(R Z7246 u89 89),Z1193,Z1193⟩,⟨Z2110,(R Z7837 u116 116),Z2110,Z2110⟩,Z3392⟩,⟨⟨Z386,(R Z6357 u89 89),Z386,Z386⟩,⟨Z1413,Z7395,Z1413,Z1413⟩,(R u112 Z2279 112),Z3716⟩,⟨⟨Z628,(R Z6836 u89 89),Z628,Z628⟩,⟨(R u96 Z1603 96),Z7497,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2473 112),Z4106⟩,⟨⟨Z990,(R Z7101 u116 116),Z990,Z990⟩,⟨(R u98 Z1951 98),Z7630,(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R (R Z2891 u116 116) u128 128),Z4406⟩⟩,⟨⟨⟨Z247,Z4916,Z247,Z247⟩,⟨(R u32 Z1219 32),(R Z7306 u77 77),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2172,Z3463⟩,⟨⟨(R u9 (R u1 Z426 1) 9),(R Z6733 u77 77),(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u96 Z1456 96),(R Z7419 u77 77),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2327,Z3831⟩,⟨⟨Z747,(R Z6934 u77 77),Z747,Z747⟩,⟨(R u96 Z1649 96),(R Z7520 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u113 Z2612 113),Z4190⟩,⟨⟨(R Z1038 u116 116),Z7143,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1993,(R Z7674 u116 116),Z1993,Z1993⟩,Z3005,Z4482⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5067,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1309,Z7329,Z1309,Z1309⟩,Z2223,Z3524⟩,⟨⟨(R u9 Z513 9),Z6767,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R (R Z1518 u77 77) u89 89),(R (R Z7440 u77 77) u89 89),(R (R Z1518 u77 77) u89 89),(R (R Z1518 u77 77) u89 89)⟩,(R u112 Z2375 112),Z3886⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7053 u77 77),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1808,(R Z7555 u116 116),Z1808,Z1808⟩,(R u113 Z2719 113),Z4258⟩,⟨⟨Z1096,Z7175,Z1096,Z1096⟩,⟨Z2020,(R Z7709 u89 89),Z2020,Z2020⟩,Z3088,Z4558⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),(R Z4726 u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1167,(R Z7216 u89 89),Z1167,Z1167⟩,⟨(R u112 Z2061 112),(R Z7784 u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3236⟩,⟨⟨Z348,(R Z6209 u116 116),Z348,Z348⟩,⟨Z1375,(R Z7371 u116 116),Z1375,Z1375⟩,(R u48 Z2248 48),Z3651⟩,⟨⟨Z590,Z6810,Z590,Z590⟩,⟨(R u32 Z1574 32),(R (R Z7476 u77 77) u116 116),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2429 112),Z4058⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z7079 u77 77),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1873,Z7608,Z1873,Z1873⟩,(R Z2835 u127 127),Z4346⟩⟩,⟨⟨⟨Z187,Z4773,Z187,Z187⟩,⟨Z1197,(R Z7280 u116 116),Z1197,Z1197⟩,(R (R Z2133 u73 73) u97 97),Z3399⟩,⟨⟨Z403,(R Z6449 u89 89),Z403,Z403⟩,⟨(R u32 Z1420 32),(R Z7402 u77 77),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2286 112),Z3758⟩,⟨⟨Z694,(R Z6872 u116 116),Z694,Z694⟩,⟨(R u32 Z1629 32),Z7505,(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u112 Z2481 112),Z4126⟩,⟨⟨Z999,(R Z7107 u89 89),Z999,Z999⟩,⟨(R u118 (R u98 Z1956 98) 118),(R (R Z7637 u89 89) u116 116),(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,(R u113 Z2930 113),Z4426⟩⟩,⟨⟨⟨Z267,Z4922,Z267,Z267⟩,⟨(R u96 Z1235 96),Z7311,(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2185,Z3500⟩,⟨⟨Z475,(R Z6737 u89 89),Z475,Z475⟩,⟨Z1477,(R (R Z7423 u77 77) u89 89),Z1477,Z1477⟩,Z2335,Z3860⟩,⟨⟨Z768,(R Z6971 u89 89),Z768,Z768⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R Z7533 u116 116),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,(R u113 Z2616 113),Z4206⟩,⟨⟨Z1042,Z7154,Z1042,Z1042⟩,⟨Z2004,Z7683,Z2004,Z2004⟩,(R (R Z3023 u51 51) u57 57),Z4498⟩⟩,⟨⟨⟨Z309,Z5973,Z309,Z309⟩,⟨Z1316,Z7335,Z1316,Z1316⟩,Z2227,Z3533⟩,⟨⟨(R u9 Z524 9),Z6776,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u32 Z1522 32),(R Z7454 u77 77),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2385 112),Z3986⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z7057 u89 89),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1815 u97 97),Z7564,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u126 (R u118 Z2774 118) 126),Z4274⟩,⟨⟨(R Z1121 u54 54),(R Z7188 u77 77),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z2025,(R Z7715 u89 89),Z2025,Z2025⟩,(R Z3101 u128 128),(R Z4586 u127 127)⟩⟩⟩,⟨⟨⟨⟨Z141,Z4737,Z141,Z141⟩,⟨Z1181,(R Z7227 u89 89),Z1181,Z1181⟩,⟨(R u112 Z2070 112),Z7799,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3328⟩,⟨⟨Z354,Z6287,Z354,Z354⟩,⟨Z1403,Z7381,Z1403,Z1403⟩,(R u48 Z2255 48),Z3663⟩,⟨⟨Z600,Z6816,Z600,Z600⟩,⟨(R u32 Z1578 32),(R Z7484 u77 77),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2436 112),Z4074⟩,⟨⟨Z971,Z7083,Z971,Z971⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7616,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,(R Z2839 u127 127),Z4370⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4904,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u32 Z1203 32),(R (R Z7296 u77 77) u89 89),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2146,Z3437⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z6569,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u32 Z1432 32),(R Z7407 u77 77),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2301,Z3764⟩,⟨⟨Z715,Z6897,Z715,Z715⟩,⟨(R u32 Z1637 32),Z7510,(R u32 Z1637 32),(R u32 Z1637 32)⟩,(R u113 Z2514 113),Z4142⟩,⟨⟨Z1014,Z7117,Z1014,Z1014⟩,⟨(R u118 Z1960 118),Z7659,(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z2962,Z4446⟩⟩,⟨⟨⟨Z281,(R Z4936 u127 127),Z281,Z281⟩,⟨(R u96 Z1242 96),Z7317,(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2205,Z3506⟩,⟨⟨Z501,Z6751,Z501,Z501⟩,⟨Z1486,(R (R Z7428 u77 77) u116 116),Z1486,Z1486⟩,(R Z2345 u77 77),Z3868⟩,⟨⟨(R Z772 u77 77),(R Z6990 u89 89),(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1765,Z7543,Z1765,Z1765⟩,Z2646,Z4222⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z7160 u116 116),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z2010,(R (R Z7699 u89 89) u116 116),Z2010,Z2010⟩,(R Z3047 u127 127),Z4518⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z6035,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1347,Z7341,Z1347,Z1347⟩,Z2231,Z3589⟩,⟨⟨Z544,(R (R Z6782 u77 77) u89 89),Z544,Z544⟩,⟨(R u96 Z1546 96),(R Z7460 u77 77),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2389 112),Z4002⟩,⟨⟨Z883,Z7064,Z883,Z883⟩,⟨Z1827,(R Z7580 u89 89),Z1827,Z1827⟩,(R u118 (R Z2783 u114 114) 118),Z4290⟩,⟨⟨(R u118 Z1128 118),(R Z7193 u77 77),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z2029,(R (R Z7720 u89 89) u116 116),Z2029,Z2029⟩,Z3121,Z4634⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),Z4674,(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97)⟩,⟨Z1142,Z7203,Z1142,Z1142⟩,⟨(R u48 Z2039 48),(R Z7730 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u126 (R u118 Z3193 118) 126)⟩,⟨⟨Z334,Z6115,Z334,Z334⟩,⟨(R Z1356 u89 89),(R (R Z7347 u89 89) u116 116),(R Z1356 u89 89),(R Z1356 u89 89)⟩,Z2237,Z3617⟩,⟨⟨(R Z560 u73 73),Z6799,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u96 Z1557 96),(R Z7467 u77 77),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u48 Z2406 48),Z4022⟩,⟨⟨Z920,(R Z7069 u77 77),Z920,Z920⟩,⟨(R u98 Z1845 98),(R Z7586 u89 89),(R u98 Z1845 98),(R u98 Z1845 98)⟩,Z2807,Z4314⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4760,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1190,(R (R Z7242 u89 89) u116 116),Z1190,Z1190⟩,⟨Z2079,(R Z7820 u116 116),Z2079,Z2079⟩,Z3384⟩,⟨⟨Z379,(R Z6317 u77 77),Z379,Z379⟩,⟨(R Z1410 u89 89),Z7392,(R Z1410 u89 89),(R Z1410 u89 89)⟩,(R u112 Z2273 112),Z3684⟩,⟨⟨Z617,(R Z6832 u89 89),Z617,Z617⟩,⟨(R u96 Z1599 96),Z7492,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u48 Z2469 48),Z4094⟩,⟨⟨Z986,Z7092,Z986,Z986⟩,⟨(R Z1923 u97 97),Z7627,(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R Z2866 u54 54),Z4394⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4912,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1215 32),(R Z7303 u77 77),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u98 Z2167 98),Z3456⟩,⟨⟨(R u9 (R u1 Z421 1) 9),(R Z6657 u116 116),(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u96 Z1450 96),(R Z7415 u77 77),(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2315,Z3828⟩,⟨⟨Z723,Z6915,Z723,Z723⟩,⟨(R u96 Z1644 96),(R (R Z7516 u89 89) u116 116),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u50 (R u49 Z2524 49) 50),Z4166⟩,⟨⟨Z1029,(R Z7124 u89 89),Z1029,Z1029⟩,⟨Z1977,(R Z7667 u116 116),Z1977,Z1977⟩,(R u126 Z2991 126),Z4470⟩⟩,⟨⟨⟨Z293,Z5059,Z293,Z293⟩,⟨(R u9 Z1257 9),Z7325,(R u9 Z1257 9),(R u9 Z1257 9)⟩,Z2217,Z3515⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z6764 u77 77),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R (R Z1513 u77 77) u89 89),(R (R Z7436 u77 77) u89 89),(R (R Z1513 u77 77) u89 89),(R (R Z1513 u77 77) u89 89)⟩,(R u48 Z2359 48),Z3883⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7039,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1796,Z7550,Z1796,Z1796⟩,(R u118 (R u113 Z2713 113) 118),Z4242⟩,⟨⟨Z1093,Z7172,Z1093,Z1093⟩,⟨Z2017,(R Z7705 u89 89),Z2017,Z2017⟩,Z3077,Z4538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R Z4706 u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1160,(R Z7209 u116 116),Z1160,Z1160⟩,⟨(R u48 Z2048 48),Z7775,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3233⟩,⟨⟨Z341,(R Z6190 u89 89),Z341,Z341⟩,⟨Z1362,(R Z7352 u89 89),Z1362,Z1362⟩,Z2242,Z3644⟩,⟨⟨Z567,Z6804,Z567,Z567⟩,⟨(R u126 (R u96 Z1561 96) 126),(R Z7472 u77 77),(R u126 (R u96 Z1561 96) 126),(R u126 (R u96 Z1561 96) 126)⟩,(R u48 Z2410 48),(R Z4046 u127 127)⟩,⟨⟨(R (R Z934 u66 66) u114 114),(R Z7074 u77 77),(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R u98 Z1859 98),Z7603,(R u98 Z1859 98),(R u98 Z1859 98)⟩,Z2819,Z4334⟩⟩,⟨⟨⟨Z184,Z4769,Z184,Z184⟩,⟨Z1194,(R Z7247 u89 89),Z1194,Z1194⟩,⟨Z2115,(R Z7838 u116 116),Z2115,Z2115⟩,Z3394⟩,⟨⟨Z391,Z6417,Z391,Z391⟩,⟨(R u32 Z1414 32),Z7397,(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u112 Z2280 112),Z3719⟩,⟨⟨(R u9 Z630 9),(R Z6850 u116 116),(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1604 96),Z7498,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2474 112),Z4110⟩,⟨⟨Z992,Z7103,Z992,Z992⟩,⟨(R u118 Z1953 118),(R Z7634 u89 89),(R u118 Z1953 118),(R u118 Z1953 118)⟩,(R u113 Z2921 113),Z4410⟩⟩,⟨⟨⟨Z261,Z4917,Z261,Z261⟩,⟨(R u32 Z1221 32),Z7307,(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u98 Z2177 98),Z3465⟩,⟨⟨Z459,Z6734,Z459,Z459⟩,⟨(R u96 Z1457 96),(R Z7420 u77 77),(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2329,Z3832⟩,⟨⟨Z748,(R (R Z6935 u77 77) u89 89),Z748,Z748⟩,⟨(R u96 Z1652 96),(R Z7521 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u113 Z2613 113),Z4194⟩,⟨⟨(R Z1039 u116 116),Z7145,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1996,(R Z7675 u116 116),Z1996,Z1996⟩,Z3006,Z4486⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5069,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1312,Z7330,Z1312,Z1312⟩,Z2224,Z3525⟩,⟨⟨Z518,(R Z6768 u89 89),Z518,Z518⟩,⟨Z1519,(R (R Z7441 u77 77) u89 89),Z1519,Z1519⟩,(R u112 Z2376 112),Z3974⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z7054,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1812 u97 97),(R Z7556 u116 116),(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R u113 Z2720 113),Z4262⟩,⟨⟨Z1100,(R Z7177 u89 89),Z1100,Z1100⟩,⟨Z2021,(R Z7711 u89 89),Z2021,Z2021⟩,Z3094,Z4566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4733,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1173,(R Z7221 u116 116),Z1173,Z1173⟩,⟨(R u112 Z2064 112),Z7792,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z349,Z6237,Z349,Z349⟩,⟨Z1376,Z7374,Z1376,Z1376⟩,(R u48 Z2249 48),Z3654⟩,⟨⟨Z591,(R Z6812 u116 116),Z591,Z591⟩,⟨(R u32 Z1575 32),(R (R Z7477 u77 77) u116 116),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2431 112),Z4062⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z7080 u77 77),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1893 u5 5) u33 33),Z7609,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,Z2836,Z4350⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4775,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1198,(R Z7293 u77 77),Z1198,Z1198⟩,(R (R Z2134 u73 73) u97 97),Z3433⟩,⟨⟨Z404,(R Z6501 u89 89),Z404,Z404⟩,⟨(R u32 Z1424 32),(R Z7403 u77 77),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u112 Z2287 112),Z3759⟩,⟨⟨Z695,Z6878,Z695,Z695⟩,⟨(R u32 Z1630 32),(R Z7506 u116 116),(R u32 Z1630 32),(R u32 Z1630 32)⟩,(R (R u112 Z2487 112) u128 128),Z4130⟩,⟨⟨Z1005,Z7110,Z1005,Z1005⟩,⟨(R u98 Z1957 98),(R Z7639 u89 89),(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u113 Z2933 113),Z4430⟩⟩,⟨⟨⟨Z275,Z4923,Z275,Z275⟩,⟨(R u96 Z1236 96),Z7312,(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2189,Z3501⟩,⟨⟨Z478,(R Z6742 u116 116),Z478,Z478⟩,⟨Z1483,(R Z7425 u77 77),Z1483,Z1483⟩,Z2338,Z3861⟩,⟨⟨Z769,Z6981,Z769,Z769⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z7536,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,(R u113 Z2617 113),Z4210⟩,⟨⟨Z1044,Z7156,Z1044,Z1044⟩,⟨Z2006,Z7684,Z2006,Z2006⟩,Z3029,Z4502⟩⟩,⟨⟨⟨Z310,Z5977,Z310,Z310⟩,⟨Z1317,Z7336,Z1317,Z1317⟩,Z2228,Z3543⟩,⟨⟨(R u9 Z525 9),Z6777,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u32 Z1530 32),(R (R Z7455 u77 77) u116 116),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u126 (R u112 Z2386 112) 126),Z3990⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7059,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1817 u97 97),Z7565,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u126 (R u118 Z2775 118) 126),Z4278⟩,⟨⟨Z1122,(R Z7189 u77 77),Z1122,Z1122⟩,⟨Z2026,(R Z7716 u89 89),Z2026,Z2026⟩,(R (R Z3103 u116 116) u128 128),(R Z4618 u127 127)⟩⟩⟩,⟨⟨⟨⟨Z158,Z4740,Z158,Z158⟩,⟨Z1184,Z7237,Z1184,Z1184⟩,⟨(R u112 Z2071 112),Z7801,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3333⟩,⟨⟨Z374,(R Z6293 u77 77),Z374,Z374⟩,⟨Z1405,Z7382,Z1405,Z1405⟩,(R u48 Z2259 48),Z3668⟩,⟨⟨Z601,Z6817,Z601,Z601⟩,⟨(R u32 Z1579 32),(R Z7485 u77 77),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u48 Z2456 48),Z4078⟩,⟨⟨Z979,(R Z7084 u89 89),Z979,Z979⟩,⟨Z1899,Z7617,Z1899,Z1899⟩,Z2840,Z4374⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4906,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1206 32),(R Z7298 u77 77),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R Z2162 u34 34),Z3451⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z6585,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨(R u96 Z1440 96),(R Z7408 u77 77),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2303,Z3821⟩,⟨⟨(R Z718 u77 77),Z6898,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R u32 Z1638 32),Z7511,(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u113 Z2515 113),Z4146⟩,⟨⟨Z1015,(R Z7119 u89 89),Z1015,Z1015⟩,⟨(R u118 (R u98 Z1962 98) 118),Z7660,(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,(R u126 Z2973 126),Z4450⟩⟩,⟨⟨⟨Z282,Z4967,Z282,Z282⟩,⟨(R u96 Z1244 96),Z7318,(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2209,Z3508⟩,⟨⟨Z504,(R Z6753 u89 89),Z504,Z504⟩,⟨Z1489,(R Z7430 u77 77),Z1489,Z1489⟩,(R Z2346 u77 77),Z3875⟩,⟨⟨(R Z773 u77 77),(R Z6991 u89 89),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1770,Z7545,Z1770,Z1770⟩,Z2647,Z4226⟩,⟨⟨Z1071,Z7167,Z1071,Z1071⟩,⟨Z2013,(R Z7701 u89 89),Z2013,Z2013⟩,(R Z3051 u127 127),Z4522⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z6105,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1350,Z7342,Z1350,Z1350⟩,Z2232,Z3591⟩,⟨⟨Z545,(R (R Z6787 u77 77) u116 116),Z545,Z545⟩,⟨(R u96 Z1547 96),(R Z7461 u77 77),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u126 (R u112 Z2390 112) 126),Z4006⟩,⟨⟨Z894,Z7065,Z894,Z894⟩,⟨Z1828,(R Z7581 u89 89),Z1828,Z1828⟩,Z2787,Z4294⟩,⟨⟨(R u118 Z1131 118),(R Z7195 u77 77),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z2030,(R (R Z7721 u89 89) u116 116),Z2030,Z2030⟩,(R u126 Z3141 126),Z4638⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23862 ok23862)
