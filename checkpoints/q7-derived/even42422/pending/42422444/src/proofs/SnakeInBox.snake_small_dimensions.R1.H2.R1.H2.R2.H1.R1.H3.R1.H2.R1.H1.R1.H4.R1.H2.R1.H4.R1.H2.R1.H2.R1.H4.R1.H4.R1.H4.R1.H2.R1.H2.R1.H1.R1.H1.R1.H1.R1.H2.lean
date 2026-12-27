import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s16061 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 11140382756) (lf 1138823) (lf 1138823)) (lf 138001260044443) (lf 7047274567) (lf 693629112761401352)) (node (node (lf 7674638256168252850312) (lf 945863679390810162) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 57729259986953) (lf 2056315) (lf 1125976880844259340)) (node (node (lf 999903581619609754) (lf 129755928952906) (lf 999903581619609754) (lf 999903581619609754)) (lf 1712209) (lf 3195179) (lf 1062930883168059412)) (node (lf 7010555477762724118670) (lf 14564368537) (lf 3219847) (lf 13153894422))) (node (node (node (lf 900803498022609030) (lf 1062958370958917668) (lf 900803498022609030) (lf 900803498022609030)) (lf 16980091053) (lf 8255266859) (lf 1098953083654127624)) (node (node (lf 117110136316053) (lf 1062960569982206002) (lf 117110136316053) (lf 117110136316053)) (lf 1663051) (lf 1153061708849987774) (lf 765690005334343694)) (node (lf 1324114368627277863) (lf 6107619411) (lf 3195205) (lf 134150351650836)) (node (lf 63225610018867) (lf 120410684874907) (lf 7896026211044618059816) (lf 1107996566926999574))) (node (node (node (lf 1207006484530167821) (lf 108862791794726) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 1564861) (lf 7852679219) (lf 81373255860236)) (node (node (lf 84628054252200188107210772) (lf 15838576690) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 59928551661581) (lf 3178761) (lf 9224416950041839468558)) (node (lf 128104447402121) (lf 119311307530437) (lf 3539285) (lf 127550328438806)) (node (lf 30239992635415) (lf 6376087631) (lf 115454224113686) (lf 16509747222))) (node (node (node (lf 96217938911367) (lf 1107978974740758570) (lf 96217938911367) (lf 96217938911367)) (lf 56630151028807) (lf 139104933028053) (lf 7305604284502109274124)) (node (node (lf 981886983818403978) (lf 8560199086184591867974) (lf 981886983818403978) (lf 981886983818403978)) (lf 8707854107422429315212) (lf 3473693) (lf 693635709831168020)) (node (lf 59926403964941) (lf 135804250415315) (lf 3244397) (lf 11408850966)) (node (lf 12416622761) (lf 1827025) (lf 666607513118081032) (lf 1107970178647736346)))) (node (node (node (node (lf 13355786375) (lf 11408850980) (lf 13355786375) (lf 13355786375)) (lf 1126004372998013082) (lf 6912794663) (lf 747672308289945608)) (node (node (lf 679957) (lf 1107993268392067122) (lf 679957) (lf 679957)) (lf 119310502125765) (lf 139105067032763) (lf 81373390077966)) (node (node (lf 270361) (lf 9224471026222716846154) (lf 270361) (lf 270361)) (lf 7583965201) (lf 3375413) (lf 1125981278890770452)) (node (lf 855780147877691534) (lf 67626072694859) (lf 3359103) (lf 909835981346619414))) (node (node (node (lf 10403029131) (lf 16778215460) (lf 10403029131) (lf 10403029131)) (lf 8523341871) (lf 68726792478765) (lf 8560181037701221892104)) (node (node (lf 116560313385109) (lf 1126010965704917042) (lf 116560313385109) (lf 116560313385109)) (lf 1486246157188972619) (lf 1056881) (lf 945833992576712718)) (node (lf 100066833784966) (lf 119861130461395) (lf 3342661) (lf 882790193923571734)) (node (lf 1482805) (lf 6241869909) (lf 7527091336166825705524) (lf 14093533206))) (node (node (node (lf 918828891648401546) (lf 115459861659686) (lf 918828891648401546) (lf 918828891648401546)) (lf 1548465) (lf 8255332403) (lf 765688905285681164)) (node (node (lf 972878685320454280) (lf 16375513138) (lf 972878685320454280) (lf 972878685320454280)) (lf 121509793849541) (lf 3178765) (lf 747678904554274836)) (node (lf 1342130966160048171) (lf 134705007206611) (lf 3375457) (lf 909818389160312854)) (node (lf 135802505322663) (lf 14967070927) (lf 2105366) (lf 1126035154961088534))) (node (node (node (lf 7600842263877932630150) (lf 9002902914162754109482) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1468229559387799623) (lf 140204310192311) (lf 8560054939110678544396)) (node (node (lf 103914386186389) (lf 127556637229126) (lf 103914386186389) (lf 103914386186389)) (lf 114912858300615) (lf 3195173) (lf 8707556838504631844884)) (node (lf 103915460059277) (lf 135804116164807) (lf 3391859) (lf 111055640870934)) (node (lf 16711622809) (lf 9445732885817342951584) (lf 747672307484508168) (lf 9224254827052323602458)))) (node (node (node (node (lf 891803995215036551) (lf 111055640870948) (lf 891803995215036551) (lf 891803995215036551)) (lf 4094074909) (lf 66527500509225) (lf 8560054936911655288840)) (node (node (lf 417819) (lf 1044943972181000242) (lf 417819) (lf 417819)) (lf 128107668906183) (lf 139654822838458) (lf 945833992576483342)) (node (node (lf 1319065) (lf 135255768875116) (lf 1319065) (lf 1319065)) (lf 14027448465) (lf 3359035) (lf 8707754996888236507156)) (node (lf 7583703057) (lf 121510733439131) (lf 6715371531134182948888) (lf 13288128534))) (node (node (node (lf 11476787339) (lf 882796790993535014) (lf 11476787339) (lf 11476787339)) (lf 17114325179) (lf 13429734148749316948012) (lf 9003056017858387312648)) (node (node (lf 30238650343447) (lf 1098993765584617522) (lf 30238650343447) (lf 30238650343447)) (lf 113263389532298) (lf 2105585) (lf 1098956382189010958)) (node (lf 31338833174565) (lf 1744981) (lf 3293511) (lf 1062934181702746134)) (node (lf 64325524299813) (lf 14832853205) (lf 74775447912456) (lf 15570108438))) (node (node (node (lf 43433863553039) (lf 882798990016790570) (lf 43433863553039) (lf 43433863553039)) (lf 46734412161093) (lf 66528306159669) (lf 909804095509020684)) (node (node (lf 102815008792731) (lf 1126034055449444402) (lf 102815008792731) (lf 102815008792731)) (lf 130305886871693) (lf 3244303) (lf 909808493555531796)) (node (lf 95669055742090) (lf 134704470319253) (lf 3195235) (lf 1125991174495322134)) (node (lf 135252682399910) (lf 17114587351) (lf 1318962) (lf 9224137733462011756570))) (node (node (node (lf 9346855575561) (lf 8707773023381373927466) (lf 9346855575561) (lf 9346855575561)) (lf 113263121064070) (lf 139654554370230) (lf 891789696731332620)) (node (node (lf 8117288054694580748428) (lf 9224434995226674561094) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 113813078204559) (lf 3326245) (lf 9932406804)) (node (lf 1062946280693907596) (lf 5973385289) (lf 3309941) (lf 409622)) (node (lf 67623924949035) (lf 1941737) (lf 891787497707847688) (lf 9224416956638909235226)))) (node (node (node (node (lf 1188989886728962057) (lf 134148203626532) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 16980091067) (lf 8255283307) (lf 945830694041829384)) (node (node (lf 3557007381) (lf 1107994367903711282) (lf 3557007381) (lf 3557007381)) (lf 119310502109321) (lf 9445872513900345000124) (lf 882783596853886990)) (node (lf 160532187676709) (lf 14027399313) (lf 3440961) (lf 115458653700116)) (node (lf 16174686383) (lf 122610245066907) (lf 6715371534432717832222) (lf 1044946171204288534))) (node (node (node (lf 13624500363) (lf 11140481062) (lf 13624500363) (lf 13624500363)) (lf 12819226783) (lf 1153054011328954544) (lf 8559928838321111941132)) (node (node (lf 5838921751) (lf 15570108466) (lf 5838921751) (lf 5838921751)) (lf 59928551710789) (lf 3318163) (lf 8707754993589701623822)) (node (lf 57727112224777) (lf 64327403610181) (lf 3195211) (lf 1125984577425457174)) (node (lf 134152768102548) (lf 14832804045) (lf 81372517908500) (lf 1099008059235991574))) (node (node (node (lf 87420906365063) (lf 1044928579018047530) (lf 87420906365063) (lf 87420906365063)) (lf 117111747322053) (lf 13724936103172250681428) (lf 9395421196)) (node (node (lf 120409073901723) (lf 115461874925636) (lf 120409073901723) (lf 120409073901723)) (lf 130306960629901) (lf 3457297) (lf 9932292116)) (node (lf 26941055131685) (lf 9003002018649834291348) (lf 3342691) (lf 909820588183601174)) (node (lf 3825639465) (lf 729169) (lf 6272523563778688778248) (lf 1044919782925025306))) (node (node (node (lf 114908697059469) (lf 9224434979833511772202) (lf 114908697059469) (lf 114908697059469)) (lf 44535120453701) (lf 136905775554793) (lf 1062926485121548300)) (node (node (lf 1302559) (lf 115462277578826) (lf 1302559) (lf 1302559)) (lf 936862535504150670) (lf 3260711) (lf 891794094777843732)) (node (lf 34637770743847) (lf 14564384969) (lf 3277175) (lf 891820483057057814)) (node (lf 103916399583387) (lf 1941701) (lf 1062924286098063368) (lf 134150754304026))))) (node (node (node (node (node (lf 1130630) (lf 93461844148260) (lf 1130630) (lf 1130630)) (lf 1126004373065261226) (lf 7047274535) (lf 9224065665972369047560)) (node (node (lf 188437) (lf 1044942872669356082) (lf 188437) (lf 188437)) (lf 57729259970569) (lf 68727731871803) (lf 107761535320076)) (node (node (lf 999903581619609742) (lf 9224434997425697816650) (lf 999903581619609742) (lf 999903581619609742)) (lf 5436465229) (lf 3244331) (lf 9932521492)) (node (lf 792729753094504590) (lf 14564270233) (lf 3244411) (lf 1098986069003108374))) (node (node (node (lf 900812294115631238) (lf 1126008766681628708) (lf 900812294115631238) (lf 900812294115631238)) (lf 4228341815) (lf 7181262891) (lf 1107960283043086344)) (node (node (lf 117110136348821) (lf 13556596786) (lf 117110136348821) (lf 117110136348821)) (lf 12175328519692063703115) (lf 1056895) (lf 93468018163726)) (node (lf 1324114369164148775) (lf 7718232147) (lf 3227973) (lf 137448886583316)) (node (lf 7717953587) (lf 138003407855771) (lf 7600977387255553949740) (lf 1126010965704917014))) (node (node (node (lf 112711552868493) (lf 9076689888258703278118) (lf 112711552868493) (lf 112711552868493)) (lf 1564857) (lf 8255365235) (lf 693631310174011404)) (node (node (lf 84628054252200188107194376) (lf 1099008059235991602) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 114912724082885) (lf 3211529) (lf 9224470993237368012814)) (node (lf 1044931881915957384) (lf 134704738771155) (lf 3359067) (lf 294934)) (node (lf 65424633258023) (lf 6376087583) (lf 127550328414230) (lf 16778215446))) (node (node (node (lf 113810124955783) (lf 1125993373518676010) (lf 113810124955783) (lf 113810124955783)) (lf 1468220762757857351) (lf 69827109511271) (lf 891789696731217932)) (node (node (lf 981886983952621706) (lf 111063962566726) (lf 981886983952621706) (lf 981886983952621706)) (lf 1695823) (lf 3522845) (lf 7231817312605183361044)) (node (lf 59926403915789) (lf 135804250415303) (lf 3285391) (lf 1125993373518610454)) (node (lf 12416622745) (lf 1810649) (lf 666607514997129224) (lf 1125984577425653786)))) (node (node (node (node (lf 11208351879) (lf 1125993373518610468) (lf 11208351879) (lf 11208351879)) (lf 4094124085) (lf 1908841) (lf 91268592222216)) (node (node (lf 221207) (lf 1126007667169984562) (lf 221207) (lf 221207)) (lf 110514274869385) (lf 139654890217690) (lf 9002677718788222386190)) (node (node (lf 270353) (lf 9224416987425234813010) (lf 270353) (lf 270353)) (lf 14027448525) (lf 3391797) (lf 8707745989688981749780)) (node (lf 3288719401) (lf 104576584825608357357961242) (lf 3383707) (lf 945864778902454294))) (node (node (node (lf 11476770955) (lf 1126034055449444388) (lf 11476770955) (lf 11476770955)) (lf 12819325111) (lf 59930564993069) (lf 8707754990291166740488)) (node (node (lf 116560313417877) (lf 1044950569250865202) (lf 116560313417877) (lf 116560313417877)) (lf 120410416455883) (lf 2105599) (lf 1044913185855258638)) (node (lf 100067236438150) (lf 14363033811) (lf 3162439) (lf 891797393312530454)) (node (lf 33538661834789) (lf 6241869901) (lf 7527172400960118521908) (lf 1098993765584617494))) (node (node (node (lf 918828892453707914) (lf 127554489745446) (lf 918828892453707914) (lf 918828892453707914)) (lf 1515697) (lf 7718199347) (lf 76969169567756)) (node (node (lf 1269787) (lf 16509747250) (lf 1269787) (lf 1269787)) (lf 112713566560397) (lf 3293453) (lf 765693303332192276)) (node (lf 1342130966965354539) (lf 121510330785941) (lf 3514795) (lf 945847186716147734)) (node (lf 104465954168998) (lf 17114587355) (lf 111059332055090) (lf 91269800181786))) (node (node (node (lf 7600842271574581174410) (lf 9076689890457726533674) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 118211393167559) (lf 139654621749462) (lf 93467883945996)) (node (node (lf 121506572230805) (lf 9076843028238220197958) (lf 121506572230805) (lf 121506572230805)) (lf 114912858300559) (lf 3227941) (lf 84672327663636)) (node (lf 130304812884139) (lf 999917878962176198) (lf 3473779) (lf 115454224252950)) (node (lf 1531963) (lf 942183) (lf 765686706262425608) (lf 9224263834251578359834)))) (node (node (node (node (lf 40134926016521) (lf 127550328553508) (lf 40134926016521) (lf 40134926016521)) (lf 12685107381) (lf 13282160193960348811304) (lf 882780298319118344)) (node (node (lf 679963) (lf 1062958370958917682) (lf 679963) (lf 679963)) (lf 119310502125705) (lf 68727732084845) (lf 9529638926)) (node (node (lf 1319057) (lf 137454792163436) (lf 1319057) (lf 1319057)) (lf 14027432137) (lf 3350935) (lf 108861583835156)) (node (lf 11879702701) (lf 121510733373595) (lf 7895963151853741735960) (lf 1098987168514752534))) (node (node (node (lf 13624270987) (lf 891803990382493734) (lf 13624270987) (lf 13624270987)) (lf 12819292335) (lf 13429788191944845393964) (lf 9224470989938833129480)) (node (node (lf 47830836387863) (lf 1108000964973576242) (lf 47830836387863) (lf 47830836387863)) (lf 119860459298954) (lf 3187075) (lf 1107963581577969678)) (node (lf 22542605918217) (lf 64327135158341) (lf 3342663) (lf 10334978070)) (node (lf 64324987297813) (lf 14832853197) (lf 76969169657868) (lf 1099005860212703254))) (node (node (node (lf 1215997190170869775) (lf 891806189405749290) (lf 1215997190170869775) (lf 1215997190170869775)) (lf 178125984563269) (lf 64329148440629) (lf 945832893064855564)) (node (node (lf 120407194837147) (lf 1126035154961088562) (lf 120407194837147) (lf 120407194837147)) (lf 114912724033677) (lf 3293455) (lf 945837291111366676)) (node (lf 102266125508746) (lf 119311307415701) (lf 3228003) (lf 93461844148246)) (node (lf 3825655849) (lf 14967038111) (lf 2105394) (lf 882790193923768346))) (node (node (node (lf 82209907429036952849072140) (lf 9224281857446180896810) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 117661167575174) (lf 2039929) (lf 909804095509250060)) (node (node (lf 8117414157133615939732) (lf 135253218738246) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 122609439694991) (lf 3162407) (lf 765693303869227028)) (node (lf 1062952877763674252) (lf 8120901717) (lf 3342709) (lf 134148203626518)) (node (lf 67623924949019) (lf 2007273) (lf 909801896485765128) (lf 9003074042152501477402)))) (node (node (node (node (lf 84122371432583) (lf 135247849472036) (lf 84122371432583) (lf 84122371432583)) (lf 12685058221) (lf 7315742795) (lf 1044909887320375304)) (node (node (lf 5704491029) (lf 1126008766681628722) (lf 5704491029) (lf 5704491029)) (lf 7969930299079227113608) (lf 9445872510601273245884) (lf 909805195020763150)) (node (lf 1315079681447624741) (lf 1728595) (lf 3522881) (lf 127553281785876)) (node (lf 11879686289) (lf 122610245001371) (lf 7895963155152276619294) (lf 1062960569982205974))) (node (node (node (lf 7453250302387237781643) (lf 8707745999584586399782) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 17114325167) (lf 7986913395) (lf 78074720927756)) (node (node (lf 47832447049751) (lf 1099005860212703282) (lf 47832447049751) (lf 47832447049751)) (lf 42336231399437) (lf 3350935) (lf 111060204470286)) (node (lf 97318121824393) (lf 64327672045637) (lf 3244363) (lf 108856349065238)) (node (lf 134153036538004) (lf 16980353237) (lf 3355713558) (lf 1108015258624950294))) (node (node (node (lf 96216999387271) (lf 1062942977795964970) (lf 96216999387271) (lf 96216999387271)) (lf 13758963909) (lf 13724936103172250681396) (lf 1098955282677153804)) (node (node (lf 837756402579759242) (lf 9224317900536851087428) (lf 837756402579759242) (lf 837756402579759242)) (lf 8707854109071898132676) (lf 3490065) (lf 1098959680723664916)) (node (lf 33538124898341) (lf 1761367) (lf 3178857) (lf 945849385739436054)) (node (lf 12416639157) (lf 106390194915959185433296928) (lf 630578717978099720) (lf 1062934181702942746))) (node (node (node (lf 114908697059465) (lf 9224471008630530801706) (lf 114908697059465) (lf 114908697059465)) (lf 48933166964805) (lf 136905775456441) (lf 9395650572)) (node (node (lf 86441664369572614550798358) (lf 8707908148962381332554) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 999913480378728590) (lf 3309863) (lf 909808493555761172)) (node (lf 25841409253391) (lf 14564384921) (lf 3408249) (lf 909834881834975254)) (node (lf 138001394393243) (lf 2007237) (lf 9126985736) (lf 137449289236506))))) (node (node (node (node (node (lf 9597689991) (lf 891806189405683748) (lf 9597689991) (lf 9597689991)) (lf 1126004373065261210) (lf 7986798663) (lf 74770146426888)) (node (node (lf 221205) (lf 13153894450) (lf 221205) (lf 221205)) (lf 99135754527527676485877768) (lf 114248139091603013227069530) (lf 8707754992490189996044)) (node (node (lf 270367) (lf 135253487173706) (lf 270367) (lf 270367)) (lf 5436465225) (lf 3309867) (lf 1098959680723894292)) (node (lf 855780697969082510) (lf 16711884953) (lf 3309947) (lf 1107993268392067094))) (node (node (node (lf 900812294652559497) (lf 13556596772) (lf 900812294652559497) (lf 900812294652559497)) (lf 4228341807) (lf 1941613) (lf 1125974681821003784)) (node (node (lf 98966516727957) (lf 1098989367538040882) (lf 98966516727957) (lf 98966516727957)) (lf 1486246156383649867) (lf 1056893) (lf 882783596854001678)) (node (lf 1324114369164197927) (lf 7718264915) (lf 3260741) (lf 84664811470870)) (node (lf 7717969971) (lf 138003407790235) (lf 7822347324439237607470) (lf 1044950569250865174))) (node (node (node (lf 774704907479523466) (lf 9224263840848648126502) (lf 774704907479523466) (lf 774704907479523466)) (lf 1564849) (lf 7986896947) (lf 76968230043660)) (node (node (lf 101715094446217) (lf 1108015258624950322) (lf 101715094446217) (lf 101715094446217)) (lf 130306155323595) (lf 3293449) (lf 693635708220522516)) (node (lf 1044936279962468488) (lf 119311307530389) (lf 3539291) (lf 135247849357334)) (node (lf 65424633159703) (lf 8523604047) (lf 127552006717462) (lf 1108019656671526934))) (node (node (node (lf 113811198828687) (lf 8560181056392919564330) (lf 113811198828687) (lf 113811198828687)) (lf 1468229558850879559) (lf 66528440148023) (lf 765688905822715916)) (node (node (lf 85837127663781805736280084) (lf 9002920943954426413126) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 44535523139655) (lf 3522847) (lf 7305604288900155785236)) (node (lf 97318390292621) (lf 122609976631495) (lf 3457393) (lf 107756703334422)) (node (lf 12416524441) (lf 1810641) (lf 81372987424776) (lf 107762474844186)))) (node (node (node (node (lf 13355835527) (lf 107756703334436) (lf 13355835527) (lf 13355835527)) (lf 4094124061) (lf 57731273269289) (lf 765686706799460360)) (node (node (lf 417815) (lf 909835981346619442) (lf 417815) (lf 417815)) (lf 128107132035271) (lf 139654890217658) (lf 78068681195534)) (node (node (lf 1319071) (lf 9224471030620763357266) (lf 1319071) (lf 1319071)) (lf 14027448521) (lf 3424565) (lf 107762072190996)) (node (lf 3288719377) (lf 121510733439179) (lf 6198817661073102192664) (lf 1044943972181000214))) (node (node (node (lf 13624254603) (lf 1126035154961088548) (lf 13624254603) (lf 13624254603)) (lf 12819325103) (lf 62129722466349) (lf 115457848393736)) (node (node (lf 3691192343) (lf 1062964968028782642) (lf 3691192343) (lf 3691192343)) (lf 119860593524939) (lf 2105597) (lf 1062927584633176078)) (node (lf 1384489) (lf 14631469267) (lf 3211591) (lf 909811792090447894)) (node (lf 29140480991253) (lf 6241869853) (lf 9150485879449511854132) (lf 1126015363751493654))) (node (node (node (lf 918828892453732493) (lf 134151559610406) (lf 918828892453732493) (lf 918828892453732493)) (lf 9445588753034933305504) (lf 111830139851395719213236274) (lf 882782497342144524)) (node (node (lf 3959660571) (lf 16778215474) (lf 3959660571) (lf 3959660571)) (lf 130306960629963) (lf 3326221) (lf 882786895388655636)) (node (lf 1342130966965370923) (lf 134704470319301) (lf 3539297) (lf 1062940778772611094)) (node (lf 135252682408119) (lf 14967070879) (lf 115454224252961) (lf 7305676349792728727578))) (node (node (node (lf 7600842271574581174406) (lf 9224263843047671382058) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 118211393151111) (lf 139654621749430) (lf 9002776796880513089548)) (node (node (lf 121506572230797) (lf 9224416980828165046342) (lf 121506572230797) (lf 121506572230797)) (lf 114912858267791) (lf 3260709) (lf 9002704743684521541652)) (node (lf 130303739125901) (lf 1108007568621101254) (lf 3178869) (lf 127550328553494)) (node (lf 67624193450035) (lf 942187) (lf 74770146312200) (lf 111061009776666)))) (node (node (node (node (lf 40134926082057) (lf 129749620244516) (lf 40134926082057) (lf 40134926082057)) (lf 12685107373) (lf 13282196222757367775272) (lf 891787497708077064)) (node (node (lf 679987) (lf 13288128562) (lf 679987) (lf 679987)) (lf 128106595147913) (lf 139105067245805) (lf 693632411296284686)) (node (node (lf 160531650773029) (lf 137455463252086) (lf 160531650773029) (lf 160531650773029)) (lf 16174948557) (lf 3375425) (lf 111060607123476)) (node (lf 11879702697) (lf 138003542139035) (lf 7527082313574408159256) (lf 1126008766681628694))) (node (node (node (lf 11476885643) (lf 909818389160411174) (lf 11476885643) (lf 11476885643)) (lf 12819292319) (lf 1135039063399170220) (lf 639588114377064460)) (node (node (lf 47832447000599) (lf 1126015363751493682) (lf 47832447000599) (lf 47832447000599)) (lf 119860593516682) (lf 3219847) (lf 1125977980355887118)) (node (lf 57727112241189) (lf 46734814781461) (lf 3539273) (lf 1098962979258581014)) (node (lf 93091568025198314593337364) (lf 16980353243) (lf 76974471397388) (lf 1126027458379579414))) (node (node (node (lf 1216014783430656015) (lf 909820588183666730) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 178126521434181) (lf 66528305913909) (lf 1044912086343401484)) (node (node (lf 120407060603019) (lf 108864805060676) (lf 120407060603019) (lf 120407060603019)) (lf 130306155323533) (lf 3326223) (lf 1044916484389912596)) (node (lf 102266259726474) (lf 121510330671253) (lf 3260771) (lf 882798990016725014)) (node (lf 3825655833) (lf 17114587343) (lf 630578716099051528) (lf 891797393312727066))) (node (node (node (lf 82209907429036952849072136) (lf 8707908131370195288106) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 117661570228358) (lf 66528440393833) (lf 945832893065084940)) (node (node (lf 8117414157133615939724) (lf 137452242026566) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 122609439662223) (lf 3211559) (lf 7453250299084138692628)) (node (lf 1062952877965025420) (lf 5973286937) (lf 3211639) (lf 135247849472022)) (node (lf 67623924883483) (lf 1908933) (lf 945830694041600008) (lf 9076861018447473901594)))) (node (node (node (node (lf 110511187370119) (lf 137447141163044) (lf 110511187370119) (lf 110511187370119)) (lf 12685058205) (lf 7315742763) (lf 1062924286098292744)) (node (node (lf 5704687637) (lf 945866977925742642) (lf 5704687637) (lf 5704687637)) (lf 8560262142083443769480) (lf 14093889002893308837950) (lf 7453232281387094294542)) (node (lf 1368103) (lf 6107603027) (lf 3547567) (lf 9003056024455457079316)) (node (lf 32439284441139) (lf 138003676356763) (lf 6862963506918730334248) (lf 13556596758))) (node (node (node (lf 1155085) (lf 9224254833649393369126) (lf 1155085) (lf 1155085)) (lf 17114325151) (lf 8255348851) (lf 666609712141336588)) (node (node (lf 1253401) (lf 1108013059601662002) (lf 1253401) (lf 1253401)) (lf 59929625469003) (lf 3482023) (lf 115458251046926)) (node (lf 128104984289447) (lf 64327135043605) (lf 3293515) (lf 111055640756246)) (node (lf 1499191) (lf 14832803997) (lf 108856349040662) (lf 1126029657402867734))) (node (node (node (lf 113809185431687) (lf 11408916522) (lf 113809185431687) (lf 113809185431687)) (lf 116561924391109) (lf 13724918087124272185396) (lf 1107962482066112524)) (node (node (lf 981871590655615114) (lf 135253084520516) (lf 981871590655615114) (lf 981871590655615114)) (lf 8707800064226900869260) (lf 3424537) (lf 1107966880112623636)) (node (lf 24741897609229) (lf 65426780905495) (lf 3211625) (lf 1044928579017981974)) (node (lf 12416639129) (lf 1827037) (lf 639585917232857096) (lf 10335174682))) (node (node (node (lf 114908697043081) (lf 891820483057057842) (lf 114908697043081) (lf 114908697043081)) (lf 57729259987013) (lf 9445854497302812360920) (lf 1098955282677383180)) (node (node (lf 105014032031887) (lf 127556905664586) (lf 105014032031887) (lf 105014032031887)) (lf 999913480378695822) (lf 3326247) (lf 945837291111596052)) (node (lf 97318524510375) (lf 14564368585) (lf 3449251) (lf 945863679390810134)) (node (lf 105015911211163) (lf 134156258181316) (lf 1098953083653898248) (lf 9076897047244492931098))))) (node (node (node (node (node (lf 11208302727) (lf 909820588183601188) (lf 11208302727) (lf 11208302727)) (lf 1126003273486385306) (lf 7986798631) (lf 1044909887320260616)) (node (node (lf 417813) (lf 1098986069003108402) (lf 417813) (lf 417813)) (lf 114912455614661) (lf 114248065300118170422165562) (lf 666610813532012558)) (node (node (lf 270365) (lf 137452510462026) (lf 270365) (lf 270365)) (lf 7583965261) (lf 3326251) (lf 1107966880112853012)) (node (lf 855780697969049742) (lf 1794139) (lf 3416479) (lf 1126007667169984534))) (node (node (node (lf 9597722763) (lf 1126010965704917028) (lf 9597722763) (lf 9597722763)) (lf 4228309023) (lf 68726792478797) (lf 9002893888271801679880)) (node (node (lf 116558702772373) (lf 1107996566926999602) (lf 116558702772373) (lf 116558702772373)) (lf 1486246157188956235) (lf 1056889) (lf 909805195020877838)) (node (lf 95668787273862) (lf 120410953392339) (lf 3293509) (lf 84665750994966)) (node (lf 7718002739) (lf 9224371956933029609626) (lf 9150512897748741242926) (lf 1062964968028782614))) (node (node (node (lf 918820095555379338) (lf 111061815083046) (lf 918820095555379338) (lf 918820095555379338)) (lf 1548473) (lf 8255332435) (lf 747674506507763724)) (node (node (lf 828750302635262088) (lf 1126029657402867762) (lf 828750302635262088) (lf 828750302635262088)) (lf 114912724082829) (lf 3326217) (lf 81366276554772)) (node (lf 1400875) (lf 121510330785989) (lf 3318163) (lf 891803990382395414)) (node (lf 135802102669479) (lf 14967070935) (lf 1318934) (lf 1126034055449444374))) (node (node (node (lf 7600770206283894702214) (lf 8707755008982864412714) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1468229559387750471) (lf 113038991888536552793096246) (lf 7305676342096147333132)) (node (node (lf 86322065875085) (lf 115462009143366) (lf 86322065875085) (lf 86322065875085)) (lf 43435743043599) (lf 3178789) (lf 7453178241490100633620)) (node (lf 130304007577771) (lf 135804653068499) (lf 3506545) (lf 108856349179926)) (node (lf 16711622825) (lf 1777873) (lf 693629111150755848) (lf 9076680874462378754074)))) (node (node (node (node (lf 13356032135) (lf 108856349179940) (lf 13356032135) (lf 13356032135)) (lf 4094074925) (lf 62129453998121) (lf 7305676339897124077576)) (node (node (lf 679959) (lf 945864778902454322) (lf 679959) (lf 679959)) (lf 114912455614601) (lf 138555311210682) (lf 882783596853772302)) (node (node (lf 1319069) (lf 135255500439656) (lf 1319069) (lf 1319069)) (lf 16174948559) (lf 3473717) (lf 9224254823753788719124)) (node (lf 7583703087) (lf 138003542139091) (lf 7895918115857467949080) (lf 1062958370958917654))) (node (node (node (lf 10403045515) (lf 93469628776486) (lf 10403045515) (lf 10403045515)) (lf 12819325087) (lf 68726792233005) (lf 127552476479496)) (node (node (lf 5838675991) (lf 14093533234) (lf 5838675991) (lf 5838675991)) (lf 981897982156300426) (lf 2105593) (lf 9529868302)) (node (lf 26940786663461) (lf 14631485651) (lf 3227975) (lf 945840589646282774)) (node (lf 64324987412517) (lf 6241820701) (lf 74769005461512) (lf 1062977062656868374))) (node (node (node (lf 1171471) (lf 137450094542886) (lf 1171471) (lf 1171471)) (lf 1613893) (lf 2007157) (lf 891789696731103244)) (node (node (lf 50031738740763) (lf 1108019656671526962) (lf 50031738740763) (lf 50031738740763)) (lf 121509793849485) (lf 3211535) (lf 891794094777614356)) (node (lf 102816082665643) (lf 117112149942421) (lf 3162467) (lf 11140382742)) (node (lf 135252279746726) (lf 14967038159) (lf 115457378631730) (lf 8707628899397204787226))) (node (node (node (lf 1187857) (lf 8560199070791429079082) (lf 1187857) (lf 1187857)) (lf 117661570236615) (lf 136356019486902) (lf 882782497342373900)) (node (node (lf 121506572181645) (lf 9076861042636729712710) (lf 121506572181645) (lf 121506572181645)) (lf 122609439695047) (lf 3309861) (lf 9224065672569438814228)) (node (lf 1062952877965025450) (lf 5973401625) (lf 3277173) (lf 129749620244502)) (node (lf 32439015923739) (lf 194621209395302) (lf 882780298318888968) (lf 8707908122574102265882)))) (node (node (node (node (lf 1188989886728896521) (lf 409636) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 12685107357) (lf 1117024664621220008) (lf 909801896485994504)) (node (node (lf 1220629) (lf 1098987168514752562) (lf 1220629) (lf 1220629)) (lf 114912455598217) (lf 9445872513900345131196) (lf 78068681310222)) (node (node (lf 160532187643941) (lf 9224480056511715786868) (lf 160532187643941) (lf 160532187643941)) (lf 14027432081) (lf 3408193) (lf 9224281845351552991252)) (node (lf 11879702673) (lf 122610245066955) (lf 9297969746852769595420) (lf 945866977925742614))) (node (node (node (lf 13624369291) (lf 1044926379994791974) (lf 13624369291) (lf 13624369291)) (lf 17114325175) (lf 13577380161132188794928) (lf 639588116256112652)) (node (node (lf 3691241495) (lf 1062977062656868402) (lf 3691241495) (lf 3691241495)) (lf 1679437) (lf 3252619) (lf 107761669537806)) (node (lf 57727112241161) (lf 64327135158293) (lf 3162443) (lf 1107970178647539734)) (node (lf 134153036562613) (lf 14832853149) (lf 81367216168980) (lf 15838576662))) (node (node (node (lf 1216014783430770703) (lf 945849385739501610) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 178126521466949) (lf 68727329169461) (lf 1062926485121318924)) (node (node (lf 120409073885339) (lf 111063828348996) (lf 120409073885339) (lf 120409073885339)) (lf 130305886822541) (lf 3440913) (lf 1062930883167830036)) (node (lf 1417261) (lf 8117540287063797563540) (lf 3309923) (lf 891806189405683734)) (node (lf 8120639543) (lf 17114587295) (lf 6124949611188743929864) (lf 945840589646479386))) (node (node (node (lf 79724190736521) (lf 9003074050948594499626) (lf 79724190736521) (lf 79724190736521)) (lf 1646665) (lf 113643749955258445950812216) (lf 1044912086343630860)) (node (node (lf 8117414157133615890572) (lf 9224471024023693590598) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 8191291231262545068174) (lf 3227943) (lf 882786895388885012)) (node (lf 1433647) (lf 14564384981) (lf 3252619) (lf 137447141163030)) (node (lf 94905178124558541550665754) (lf 2007277) (lf 1044909887320145928) (lf 9224434971037418749978)))) (node (node (node (node (lf 110511187435657) (lf 1044943972181000228) (lf 110511187435657) (lf 110511187435657)) (lf 12684992669) (lf 8255266891) (lf 9127215112)) (node (node (lf 117108525703317) (lf 1044946171204288562) (lf 117108525703317) (lf 117108525703317)) (lf 8560262142083443753096) (lf 1153061709118423230) (lf 91268994875406)) (node (lf 30239724216359) (lf 7718215763) (lf 3178821) (lf 9224434967738883866644)) (node (lf 3691421747) (lf 138003407855819) (lf 7600842277067709333544) (lf 1098989367538040854))) (node (node (node (lf 1207006484530069517) (lf 8560181054193896308774) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 96718788214909369626001440) (lf 7852679251) (lf 666609714020384780)) (node (node (lf 13745439023113) (lf 1126027458379579442) (lf 13745439023113) (lf 13745439023113)) (lf 59928551710733) (lf 3547567) (lf 127552879132686)) (node (lf 101716168335497) (lf 102762974726248130400632852) (lf 3342667) (lf 115454224138262)) (node (lf 31339772698647) (lf 14832738461) (lf 108860308766742) (lf 16375513110))) (node (node (node (lf 113811198713999) (lf 1098971775351799850) (lf 113811198713999) (lf 113811198713999)) (lf 1630279) (lf 13724936101522781667380) (lf 1125976880844029964)) (node (node (lf 981886983952629915) (lf 9224471022924181962820) (lf 981886983952629915) (lf 981886983952629915)) (lf 8707854109071898132620) (lf 3522841) (lf 1125981278890541076)) (node (lf 59926403964965) (lf 119311441748167) (lf 3309929) (lf 1062942977795899414)) (node (lf 16711622839) (lf 1827033) (lf 7231763262812585050120) (lf 1098962979258777626))) (node (node (node (lf 7674638256168252850316) (lf 909834881834975282) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 40136939708425) (lf 9445854496202495295672) (lf 1107962482066341900)) (node (node (lf 122606218076303) (lf 9003056054142271029322) (lf 122606218076303) (lf 122606218076303)) (lf 999912930287337614) (lf 3162411) (lf 1044916484390141972)) (node (lf 105015105904807) (lf 16711885013) (lf 3187075) (lf 1062957271447273494)) (node (lf 138001528610971) (lf 7986815079) (lf 1125974681820774408) (lf 91262820859940))))))
set_option maxRecDepth 524288 in
private def p16061 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xcaa4fdc08d0f6127e61ad8331065127de1d1832e93eb020402449dd857227724f9c719010e22ba4f8c47508b527be15f82b90cdd15e604687a889f315e427c4531812602543ee438b8a620e2a4f6c2e7054926b614189ac93d7070c3ee407f862e01fa253c4a71091271e4e3853e937f07144df49e98e2608ce0438894830b08cc0c244918922122c10c849a93cf0aa44f2c38706590d261a4832c911f223c4f1c08d0f1512de25b84ea83a30adc12e41cf83a2090c0e749d987de149c4ec49e18572277e2a983ef0a76149c4eec2a713b70e1c4ecc32d0662095a07dc3c301f5275e1d1832c93ab0d2c196456f8a4e14f4129856f0549270e20389c293a7123c24d8241094127461a3832c939f0d34195431d8aa60fbc29d85270639249e1f782e7124d273604a89cb811e1dc24e4c4cd0a51271e25d8148938b04cc08a49c3880a21024e0c17b038a04924dfc407024926f60bd81249377022431f49b9931a099a4dbc55302f624940a4431d84ae0c7415349b582f605224d9c08f0f0126c61408266935f02540448702933f06f40968128927711d422e41ff85ce24ec15241fb83f607fa49ac317010107fe0ff824c8b130afc038803e8b0f057c2c0c139022915fe04787b08aef088424d456d825604a40bb812d0ad915be13b82e304e115b60a489530229158e27785050ac515ae15c8935054915a625d8563822a15860a4855d825a05dc093454788ea14762a8857508cd144e01480e701c112a615f82a4894f025441c437585ce09a2082c0e70155030e1ba80c281f7041407d447788060bfa0c7c037133d041e254818e81cb041c072410b894e11da039c10b00e5030608480c0886f12a421b44e38a3a138a266c5130999131e28984c68997151c26544c58a8e1312257c587095d156e2b1856e8aaf15dc2b0454d8b021572261c5810985146e2bf856c896315fc2ad444d8ad61132257c56908990fbe2ab83ee80eb042c03a42ab87920aaa256c409024901fe089807e84b30df412c410f821e16220f0c1e102210206089808081e7043c07940f1821e03c207ac10f01e9040e0868102820304340804439896210e2255c423054d126e256849a88ff12bc23f44a18956128223ec4af08f9127e255849e893312b424c4497895a125a1edc039056908fe11f83db0a9a146a28ac23f03ee144428a42ff826a048a17cc41f08421064438418985fe0f8417c4183830609140c449ad8572094a4d5c265135314b427449a789ce04522a7c54f07dd12e625c82a9070e0cbc494c35b125114e629c82a8934b260413249a392fe094a26ac51309a9134e2a384d28afb10242be49a188ea119a22cc49308b1267e1d082b48af3158c2bc499d800e000a4cdc2690a5a14024ccc15f0295262615c894a92e70464273c3ef12e6139a4aec51f04ad248e09684168b07248c2c1411b826a046a493c50304d115562aa83ee8ba7254409145c98b9202342e9457d92ba04922acc55907dd15462a883ee8a330adc4a444df84fa094a142c3ef124e0992061c0c3050a146426f407f833601fa155c30b05550c4e18983b307d1063e0c7843681ef043c07b44e587ba0f8416f44bf86f20f3c18683e881f703ec1c584bf09c9159e1a8832c8a9700b415744fd881213f4091454584ba0fe416f45359312095228cc51d0a69136e2b3854b09b513760fa814a89b300cc00144d78a3208fa264c4dd0afa135a25ec4bd09b112fe25f8544896714dc25984c90081265e01c80028aeb16042ba4995805a000a4bac97504a926464c882529327095c4c8c975022d263e018892c931b249c1f7491d87de2474152498b84a626264ba81148acb12f42b24987806e000a4c2c4091307099c4c0c25512ff24cc29549219242052a4bec25712f714a44bcc4f1023125de283812292eb13bc293c5470a4d147e1f7851f12e715fc2a74971806a000a4adc0290005250615d8940898315fc26044fd89fa256c133496f805e000a4b6c1b3023116261db80d501e9096618982588a9300a4024449d87b612742c485488537043c1db896c84b3096414d496d87920fa2155c2ab05ed145e28b823e92d70aac16f458b805201122a6c4bf0a9916262c585888a17161c2854969847e142c2c385168a1b15f42864111843606da063c111018d259e1c08964927f24fc0a540c982220e0c06449658222032227ac3ef09ea0482268c57709a114462c58510893b128c24e4963869e0cb22a1c5770b0514c61ed85430b161522281c5470a6112de25b850292c305ec0a64507929e13ca25dc4bb0a0d257e25d84fc92bb13f4134895b897614ca267c581099d2566173841b128f251c1f7453b8aee14ea278c4bb09e1255e0af89558232254e4a784fe92a30fbc27ac4f50b0215424a7c57f09cd25361a780aa9297106c4a4c4b9054d247648e853a804f01dc002802700d1251e2ab89458a7a0aa24a1c2b912830a9c49ac93504a524fe282853d8a8e14f225cc53d07de12e42ab493d804e0034001493b84d214e6296853892730ae449bc2a704ae24d629b89338afe147a25ac501096a13d40904931838a048a497c027125b0014001492b8572095a494c3ef04d2249e2a8852d8b0214b2281c5030295247e1f7891f029924962bb8502924712dc2a9c55307dd24861f7891f8a0624762bb85529237140448cc58109e9) (q (ReplayFast.packedGroup 6 0xad23e8c40910951f3e3e884190f9d242e45584491215158e0af856295df099452584de95db04d427784fb15d7045453889a085ff070417f4ae98f060fd43d9482d9182107442e4813888a112441647ff902604dc3ff442b827210aa573c27f04c92b9614181391315103e1f785530a9e149c2ab894f081e094a14cc353053209724d8c401136110c65728acd1445103e207843095cb0a0409c80be95c709dc12e4ae18472040256fc27d129e24cc258811509be10b42094add86ee0d5a16cc2d904112b6e1e48a0c95b309dc1718a6a832306442094ad781ce029a56ac02d059e082417482b0926b0bbc167404b808a24d40254ad3843605ba10ec1b7043a029a568c1e306f62592567c6af091302343494081843a086c2448249043a086c0408044959b131427746bd812a1af2565c1e3014d2b262498486958f107c0844ac5823210cc2ab84ea839b01f4024413d848a092c09e81cc95870f9c1b6448980960c5c02242cf858e0b3a10cc489043112661af837d0655086610c849894b30ad45498a5895830f741ef8358957f0f941f38358957b001c0944abb800e256a217c419085d2ae611c810281df0d2c07780aa955f065c040468b955e1a2c0d686b0956f0cac19783b106b12ad629482568d2b1a3404586949567063c1d08a3106162ac619783cf05f92abe0d781b30d0d2ab64a789330a36045c12a841108b92aae0448686955309fc12a43b987620ee41594145826a051227cc08d0d65051620381c5024613e40a24aa784fa0f5a552c3a30a25261613f898494e3055c5384a57873e295c52d82b493bb0ec4104457380120a54139455586d20caa215c11708aa1052214c41b13b9109e217842704ae14a429284f10ab610a408c44278856109c2b9442f8aaa15644ae855b09e2117c217811893c3106c4f0451f880209f428f4a6383e226660af8955133129560bb815493e3023c34642cf859e08224dcca63056903264b280c906f609ba4b3c0a512ce02aa233c43b08cd042620089b881870424061493b887627c2184c43b127506460c88308944b106c52a49a1880628920a2c3ff1341050e0a2824b02852a8e21182a487af1024133410d8066043211ec23d07ad29460f48a5089c300d4270446588ca105226dc28304a910de01c82b286130c2403984db086d06060c9818095430f2c24f449b87e2126a54fc54f0a36117a233c47508cd2a761b4832e886f064421b4a9b805a0b441594a1f888a287a509c13514252a0620c8a80953310240914a97832605d2079c3b701e52a560ae81148b9b10242e0c40311d116ee2e08095011e16ea2e0c5c1011a17324dcc27d1371034e06983b701e9266620e8998930309cc1868274896f0fb425b44298852117a131c98104c52a4e159830b05692a461628a30951f12542474a8d87660b7a545c54d09d12a261458a1c950f0e841974a5b861629341978a5b0659044e0b18114821b044c086800d05e2019a542c50702292a0e13f813313152a06249843d140f281c219493f8956108c49f4a7f800e04fc01281dd025101b6141847504aa29fc20a406b80d600040364173852a0024138417182e209240b943d787ae040a1bec37d06ee09ca17dc3dd07ca0bea234c23707a211a42504a7f8a4e157a53ec03305e20ac253dc6af14f3228c173889494ef08ec1188a2c94eb08640a94a63878e298a539c03502a529c60bb815094df080424743bf877e03da536c28304a529ae007827080e301c400b4a69801e09d2170c03905610b7617083e505b90f561ea849e898f131c29440bf817e0062533c39f065d29960aa821502a1283e0a08a0e94c70de41894a4182da2902530c23514bf0f4c0814439845e040a0ccc30f033210e252ec40104fa104c13285030abd296e1bb8a59879e082252bc39f0565295615c82a481b308bc1e680d90201119648c852d04ce119409140f3843e03ca529c41d029129461c2847e949f00ac0a8822d02a529361d983b90659066e0258047033602022e4c3e301de12fe1a583e98156029c0f1896483f717240fd43138b920c4a14dc5c9097d09362e4829a841317241f442078b9209320ddc207048208220dcc1bb048e06e20b3c16702a1292e15b82e3056112de25b811892f3149c2b8457388be25e42b9499f85c609922bac3a301b913861008152897b12f4270446787fe15342ba8415133e119a524c1f5029913f61ae81c509f9291e2048120923f07c448f4a4582c2271a521c15f0572262a520c02b009128fe152853d09dd28f615d891c947700a4073804a881f103c08a4a3988020992142c27d050928de01c8153056607ac1c38486946b04b40bb8a0e946700144b74a31806e0e841594a2f8072054a516c03902a928ae01682cb056128a61a7832a944f146c2a74a25826a0482511c1b3022d28860ae896c938f108c4e382a4943f0ffc2a9497b92f6094a0e6c1cd0251268621d89a0943b00241394a1b8012000a50cc16d0056054228fc51f04a925164a28504942f00d41008154942b25dc08a4a1384fa262a508c02d05a20ac2507c007024d269e0ae89a6934709f44d18264850b100414240f181e203d410e80a8941b0ec41d34a0b801e04aa504c37d06ee09ba503c5570aa52816266853e93cb0cc44f24a03810a022c36c4a01811a1d3a3f2c0910fc927fe1ad89fd8662) (ReplayFast.packedGroup 6 0x103e2018135142a103c08a4523883623e2152c2f7012a023415282b90f2d103e4a781a50a9d0a9617b8095011a103c227878b15fe1cfc3cb82a504a626b413b8a1d0be90a9629085230a4e246429d82a505c629a413a874b0002003457689a10d2205ec3ad440f85ee113c04a8091011a2bfc397873f04fa267c22481a703461eb44cc897b081e1d6a186c2f7010e025404686d285ef0fdc1fd808701220cbc1958385070e0cc42c882f7061a1b8c3778a67161e1b9a2c8c38507ee021c048808d0dae0cbc1c283fb083216441d086cd06560cc41978387070a24e43684591870a1b12186c38713ee0e843878b0f0e2d0bde37489f70e3d0aae1e482ab04ba0c3417b832b071a0a6a2c6c32f092f296419641bb840a06ec11681508443125c1108a7488ff0de41044461952e285c0b8438586a20caa0f4c46108fd02ce0f4838512c902c62c680b10b2602ec2c840b1816202cc2d0458d8b36163405a859882c30584342886702c6199a0b0c8210cc60584402468582be0574342496b861625aa5aac367065d115e22b848696a72b440534b518682082259ec12512361742425c84d035e20e2400c84b0272200241bc79f0e7a06bc3b447ff8ffe04cc09c883695f3178c044861895b7184c13e861495970a04141887c938f057c4e349ef811a232a4bac11703461542481c975023121de4f7887f058219ca376c85b035e21da0d6c6ed035a1f7a38ec71d035a06cc45d471d8e3a06bc37f4879959606da2b0c52909e2148c49280010ac10eee20083ba8c6307e457c413f827604fc10346078c62181c0d7861a90e70cac56d832e85f3240c17c8879083621ca1aac40112b10d4e1aa8352841f0d541074a5986aa2962590c355167906561aa8194856b0d5415a42d586aa0b5256ac35516410bb61aa82ec94af0d5452b42cf86aa0b3a52dc35515a927761aa8a5a83f70d540fd431386aa0c4a14dc355053508261aa8208840f0d54103449986aa09d41e48981065612644ee4b31850e0b0c158800104e10d5e1aa83b106ae0da44c08b3104e92d3e1b489f6969b10641f7438987120a9a5a5c36914d1078620f8449129100960f0802496930aec255495592aa26d25a3c331126d2a8e29f8aa2968b13bc4e24a5d883612a2522c41b1201268e099811692f3057450a45c78b8e25822a3c3ff0a8d252e21d894a928b0afc0bd8a448ba3108c0a445c7923626f22b2c9450291143e0bd8a8489b305ec52343558b8e02342e8435386a60d54104445589b625e4184442d800a13620cac195025608e410343bb84fa260a1c0c2bb126d0656094819502550c1e1bd83810655083e1bb83bb0411075e09a840304fa268c52e842d04ca2694183852b0a66253c258895f022e10540918121041e075c22a819f013a06d428781078aca041a216c9a3085a29725a1c137050213f205ec4c50a4e006412a80bd066202a2283c507148d29661dc8a58968300e40a84af9806a2be406d4b3f87c60db202ec047062201740cd4a5986ee296259ec3b106ee0f1c1044b3b85760a9a59cc22f04052cde1c4841f09092cd6101822f01b92cce200826696630f24104466b82be19aa1c9c19307252cbe0bd885c94e304cc4e28a71024128562018a1480db0ffc03642b580520ad2590c0371641268e20089a29383101c4e04b11922a2c42479c40911e5137621084dc920710744814841880221023e8c4010fa12436225890c949310845244b07806e2c1a578c03715e105ae01a816a873701dc00280228727038c11c8186856b0e4c1cd82b4957b039c06d449583c606da1c9c2b507262b52245c495091501c6141813900e1285609a8a148283050455e4b2d8062054a086c03305e200340864aef84fa2bb4281852715dd2b2620c8ac89387108420c88669087270c42188f3880e23ca575c95f15d52cae327827d0ca92ca620f88cc82d705ac0fc8152964f10843e14b2588462172591c423083e1d8a489c3ff0f8121e648182f910f12406480841f1225240e210842312052c8617482ef04120b341c982b2927f0aec0ae893e963f0b341c98436963b0aec32b4b1b8f86107c3ce4b1982ae05dc5424b1787a2127a086c271021a09d253ec1af14c50f561ea846a937307c449f410d821a0bc44dc8a7c817f0a0c09b84db098e02fa58ac47908d52456222844912292c4e430844310c51ac635a843d0d61128611884a09623232c22188cc961f106c49c440f82ae138216cc2c102c6103a16ac2d505b115060af814889c70ae420d856e85eb138c2a042ed85ea0bb41044b0d8ade13ba17fc40305fd2c2e122816e961305ec4d04b07874a0aca575c13515d52bce45c8403107124d620e88548deb106c20e86f486c705dc1718056856b0ad449a82b285270d8c14982729083100c42047b983e621b21eac46f046e0f520efc1df08fd040611781008a730b9c29c83748f671ee41fb83f10f651ee63d783f30f71267e2008af2804f267c0134b0582c22bd2581c33d15592c0658083f707e222ea580c8b707e6230a57fc7ab07e61e9257dcafb0de5196e32d83fb0c992bf609a8a94950b04d454289a095f7058c4b64af395e6153a57cc21f02a5160e2c18ac895ef1cc41fb87348ac305742b08a9495eb10740a54af39266137a213c33d0366109a217c33d036610f4217490d888211244864af1874a))) (q (q (ReplayFast.packedGroup 6 0xad61d082b5065d0c0e4eb83a309c208041a38577091d07e6224844111bd07b624983ff144e24ea02dc04b010e0254046805b15d207441fa83f90f4a1b542e285c30e821ebc1a78963035e275c1c387b514c61d7401a81ed0232055c0b181530caa07e406b8879020907b6249841b088213bc27584ed129e14f42a1855b0a9e0aa41538ac9090a117c22d8303078a0af40f6837308c612720e8c08d0f01016e025808d012a016c1aa830d03a21e041fc87a70f1e0d3c4b1832b13ae0e1c1cc839106d20d7c3de82090f76107c21241d180960d54186805b012a023420d81d10f061e4c3d5834f12c60cac1c3839907220da41af82090f8a109614383ff0a3209720e8c04b06aa0c3402d84250816012c04a808d07fa12a439f873b069e258c195838707320e441b4835f0e8a08241ff894b050e0742254c41b011a06bc254854f12e6253c0b1815f022e04d409c85630b22003c00485e88b23256c00180350c91158e3a3864f157617c2254c095011a0ffc25487908aab0d3c2aa44a98f520d3c19583690f810d5602d804b010e025404686d30d9a1b3c36d83f908821b1c36b81af08360d541ff84030dba1b2424cc369081f003c1cfc499065d0d562a78973129e058c08b863d027200a450d85e080b7012c043808d0802016c36686db07f2110436386d7035e106c2a78973129e058c08b863d026a04e401486c9133a178202dc04b012a0234186805b0f0210041fc87a7069e258c19589d7070e0d6c3de841f07de252428182b715c62cca186c095011a112422087830f8e1eac16cc34f13ad016e20d8401012a02341f785030a7a016c186877d0c9a12a416c82e7070e1a3c197896f06b6001459982810bdd0c3602d841b0802012c04a808d05b20e1c4b187ab0e7e194c0d7816312e50b6602d841b0802153c4a7808d06aa252415f865b0c8a18d40d7811712de04d409c80050016175a02dc4010836154c2a183ef0a06153c4a7804b012a023401480e700b60b641a78963020a029c1c381e31292044417bc2b714750b660258095011a1eac39f81af022e04d409c874b133a17d202dc0e712b600a43be878300b60cbc06e851306b60f4c59985910871016e014841b08020e1c1d1835512921e1c34782b71592011c0f5805901b5012e043808d089e0fec025835b00b60bdc20782d9073e158c20d86cd0ace0d441c383a30f0e11241868779080214e41f789490d1e140c15f8b330cb61646140892f0bdd0c3620d83690f0a0ffc4a482bf061a196a2b1c04b00b60e7c15a82d907f61046046877a881b1044599439f85b20fec3f242d9881e0bdc02d804b06b6103416c82b908360a940438091011a1b14395856706d20e1c39b82a70a76287a16cc40d081e0bdc02d804b06b6021c048808d0d8a1cb43928567072e0e341cf8739089210642c8872b06d20d7c52d87370c860ffc16c440d881e0bdc02d804b06b6023415a840d0ac609f4599852b1266095419889d70f46164622484190211158e206804b00b60ad420782f7010e023426f83ff088a1e2415a86d10e7a159c1a883a30f46106416c830d0ca1137e3d083690f11103620782f700b6012c1ad8087011a0ae42068449088a0a9426f83690d9e15843ca44df8f92158436e42a584fa0a9426f456186a2275a206c41b06b6042420689e0892f14f4214440d88360ae41ff84030f820da439d86cf0e8e159c1c382a70a6e253c49989ad04a617c42068abb022a058c327440f87e627ea078c0f1014d0bde227808d0f66016c02583f707f6113c0438091011a0bdc1b486d715ee1dfc3dd856706a20ad44eb83ff088a0e1c3cd87bd083e252415d8657061b00a4073810514362d4a17bc3f70122023439883fb07ee02343bf805b010e0fec1fb804b06b60bdc046878f00b6275c02582b507ee02343cd804b06b6023418683f70f790c362248ac685ef0cc41a8870b07761c4215ac3a1006e125a02dc3f7012a02343d38087012a023402d86d2854b25fc599405b80b6012c1ad80950122023415282f70e5e1cfc329895b056a17d400380090e961e2c201813504fa0c3215ac08d0122025439782a50ca6039c4ad873f00960bdc02d835b0ac21e2c136840f056a2824291c37b014d103e04a808d01221cbc152865312b6012c1ad805b05ee1cfc2b0878b001e1d2c01485230f2e103c4d6815f0a4e2bb43ad4561850604e4200830d95be14ac59942f787f61df2152c05b07f6025404682a50efa0b0439f816315ca17d400380090e96284c3c542a5812a0244046872f00b60fec04a808d0e7e1df40b182c10006261c01a85230f2e1d6c207874b0ac615842b784df0f15016e2278095011a2bfa025c44f012a023417b8aff011a025417b804b0e7d014602880168097023404a82f707f61df417b830d054a023404a85910096016c2c980370bea2b9415b82c10562194c4ad805d81ce01722c9c037012a02344ce842d0e961a44542840f02ee05ec20c8761142e1eb202dc08d0122025417b872e80970234048809505ee1cbc046809505ee113c57f808d012a0bdc39f8157011a025417b859107f6058c0af877d054a00dc046809505ee0c342c886530eb6256c0738a3b02a213842c582b70f5a016c0cb84490832012c4cf80090f1516461fb87a6854b0bdc1fb808d012a1e9c17b83fb012a023429182a50ef9) (ReplayFast.packedGroup 6 0x19e0338ae100d1038e01a8201142e000c071806109ad147e0b185888a33057c2e844d78472297a254c76d01161f62251c08d0d8908a6251822909ad125e09981350c21121e34c81330bbd121624288010c15121609981350c5d11f64e588ae86671bf438283330ded0dae1f083e706d511d6161820888db0ba4598423188de11b41188b16814b039c0524463865e0cb4079c365068e0822024c04701e6012222ec3eb1305115617582b0881b0f4c21c42179392095a0dbc21701ed017e188805e810302040db4235887a2d32115c22b046a036a1bec0830e3507561b4839e818309d44c083c907620df410440b583aa02d4060430b87920c2c10443fd805a295a1dfc2e704c90d5620c843d0b050c26196832b071a0d84104430187a62a1a153c0e301ba085c1df405f80be2aba090c15d0ba101460288120854b0a044d5858084c32b3400b425589c22c6450b41a5834a068c02e421d826a030e2a8854f1232253c0618122841f263451c41cf89d225d2084c449123d030e0cf811681470874054405d92ee045a00ac08d01221ccc00a808d06060ad43ce4015802a016e046874280970cbc195838706622c3a00ac04b011a005422087be802b012c04687bf041e0c0c02d804b010e02340d7805d065a0cbc4ea8331068a0d6c00a80c30146073c08485210a521494293852d09e2156c08b845d04aa0aec0ae82610eae1e3401a8aed06aa1d1c4ce85f084c30a943d842558caa10343274109821209520e7c119120613bc293810984ae0aec59540c38052039c28980dd045e0f4c081820900f2162c0238157056e25f2051c3f1011a016c18181af00ba0cb419880c304ae14a42788119090e196200ac32d068a0cc44ea832f056a093c12f836506d20824180819b0212102c1f8828d05ba030c12b89930a4a04b42ad845d08e6105c1878a6b04e2073c000800d04a2028c04f801481870ae458e4015932616a42d5859503a60054061425181ba10e40704109849e04241fe419b8052039c289893d08720372084c1090576095c292855b090a0c243e041098caa1974556845507fe17542a780090846164202ec1af041e0c0c02d804b011a0e1c1d18109161e094420f8937056e0aec13082a700ba195455685370a9e0aa420183ff05c6191c5a5865c80bb00a44ad80e7143624f423a804700ba066c193831904dd0a9e1f886570052256c0738a1b127a11d402e819b064e0a34137426180b60e1c084808d0606083c0d783a3161e094420f893705760adc1c8839900960a9c23183f104c21e3c01480e708ea28ec023834502ae0824481807d04fe17e2231c391073219543c6802901ce11d451d8047068a055c104890300fa09fc2fb42a780b60e1c084808d060606bc1d18b0f04a2107c28f879084a30ad43de83f10f6a2ab458d85370a3e153c154879508060ffc171875116961f22084c30307460e1c0d7820f00b6012c046833106560d6c23a81090cbe0aec1288795054a1ed41f887bd0836118a128c2bb07460a9c1f887b506aa09442ff8b2308b700d450d42a787460e1c3de841b054d04260258303041e0cc423a832b070e06bc02d808d083e042423e8369090a0a9c32b865d13c2125c24985710b0a116a153c2bb054e14dc4a78119090f058c3db448587e21ec223ec08d0f620fc4130447586560e441cc80e7020a029c1838ad1018a082403e81110b150986046805b060606bc20f84630cae193c4f082b9092e124c53182610b0a121c324815703d629ca231c2bb13be0a9c29b894f12660464129816302ba1e3c3af840904fe00d43a6899d0bf1042620f830306620cac0d7820f00b60234128805b083e0d6c084842b811a1e42128c33106560da4489833106560da41ad89df0a9e25cc2a882b7057609444a784b102ae10ac08b8a3b0baa04d4323865d0012119a107c303056a016c0258087011a1b4436d844103721b1c0d784630dae0fc436a820f070e0e641c883a30dbe107c242833106560d6c08486cf06d20d7c36e847d041211d41ff84a913be1784128828f0b59121636d824f155a147c29b84850d9e0aa41958ab705c62822107c6db049e0cb4197833115822afc556820f090a108c20f86cb14de1b7a242c54f0a3e0ffc36783690db9118e15a86d10d8e125c27785710b0a04640ab816302be18f4365802909c2054c36f81eb09262b244f2845e884b10941f7445b890a118c22d44ed8892110448444b985ce12e2275c4490882245a254c2830272045c5458414892f149c24b449d880623aa212c5030a4e099c208c35b13fa09521e2c32b070e2d1a1b9c249049606da130c97b0232098451f4355850604e44c8430d8a06149c1328a4b04a50c0e04a857880b70254046805b0f5107b604a808d0f2d016e02d804b010e023415a81ed061a0fe41aa841906e6106437a83030e2d0dce4b183a30f450d5618683f906a90c3615a805b082107b6046805b056a07b43bd83f50f3107b615a805b0096021c04683730ef60fe43cf88370f361b441868963069e0e8c19587a303da137a1b9c2b500b602341b9835507f21dea1b9c2b500b6021c04686d1056a016c046837312c61dea1b9c2b500b602341b9832b069e1dea1b9c35b0746100415a805b009602343cf88370e7a0c343d1854f07de124c4a7851b0a06116c206811686ab0ad402d808d0f35)) (q (ReplayFast.packedGroup 6 0xdbe0bd84090aee0dbc191899a8e3f11cc49147179236180a388c3a5011e1e72387c0890df51c2e1ad89fd15510d761ae81448a9b27fc553404b8836012a0bec54d02f91be61c38a9c8deb0aec33d404b857207fc1ad804a8ddf1dc42c188ca86af0aec55a417d80122a741b4817d06ae0caa374c0850df11b9e04685f28db719cc04686508d8b106c36245f5913e2c2442a44c782f613ec28286da80e301c42638a6c8583058c160898a8af302342fa43a5939a15c43738af1160e0e944ee85788dcf2c1c1d28af113ba22ba371c08d0eb51b7e20e85588dbb023c3a9465b82aa054c0c981870482196a283c1330a0e271236dc9a106de22da2bbc15f0aed1b5e13f830d0bd11b4e2048aee8d9f032c2b846cd880e100c487460382f60dba25ac403026a107425a449d880e12722fbc92d0c5117ae45586750d52126c42b44c181161d9a258c08d0ead126e0ae850e87831fa422487d2844f151c2ac419188460fbc281854f0962253c26081390502161c00b89a7077e064207dc22701f5099621d82ec82ff09fc132413f82fe04fa057c4c50a060a0409c80af136109964d283c104c9119609c84ef0abe17ac24d438f871e2752139c209051a09ca1e5ca39134a0f0629783310a76279a1c5c34f12c60cac2a083670bed0d06273846483bf0fec1b48a9d06560d0450683cb03bd0cee25d8af486731fc422487d8860b180c2248600853f1fec21e87f8846f0da411b8a9c81830da4197832b10e62834060826f14120f84004829e83170ae40c585270a7a24ac1298a2509560ce419d830507820e2a365c15f02f60dbc4a989c48d931b241a786c78d8e258a364c0c9069e258c526832b06ca0e9a363c59106551b1615c89ec8d33023439540bd835202f2241c2b902be2624503848312411a46041873285db0aec4ef4273801a0bb413946638cc626fa0c5c41b03151a160d789a28cd704cc2e9466392be10a2330c4e70b89197e12389668bef0edc1d345eb88a21052176c2ed04e10f1615c83c48aef10744db447f864e2b7223cc08d0ec1118e35f88fd05ce23a221ac1c303821e82184c3c708fd0bce04685ea85e3186c04685f685db0d7c17642eb8fc2022c3ba42e982be057433c429b8fc6022c3bb41df88d6077c2384199833210d2145c249030d0a1e1848397065906661f8819884d728a41a7829b04b907ce17582f281930d3c514825d051607cc1a7836504ba0a1c135846304120edc06442ad806e0e8417882ae85130e344e841f386820a2412e41ef83de214c3dc87cc83df07cc0f781f5113507ce3ea81f10fd507be0f981ef10d903ce1af836508ea0ab41af82e901e611e2156c46d059a0ab21dcc20907720c22178c2f10aed0ece1d98962896b057c25a465d89220f444e9465b82e2196654b815488eb0b2423a44558066115232bc2f501c910a629f8428878b0da41e28a9c8c8b260432282728cab189420c861c8b13112c2c440c9815603240534653811a194a23cc32d059b0e5c23c42c5859a0b14104464d810a1f9a325c0890e01182642886a502f620c22eec60d0bba05ec30446498c32191e04785ec8193078c0644645852208222b4c15d09e215a2009c15d0576004c0904433857210ca009c50509fe132c293894f007e094c00981148a2b086426ac9010832241a233c00903a90d8e21185150ab215440de80b709aa119c505827706c5190e221841f0ab101b609c806c8c7f0e5c1c68b51065518f609a840302f613d231ac49b135226c2057c0af00310a9600a867a83af075c15245c78842070c0f885c68c5f00dc52b460b86b60e1c29c45ff89de141454a8a35024117a627784fb14e1179e15d8b0d152917862048ae6824f04b40bb81268bbf005458044298a5210a2169c2d304b90dee0b1866a83cb0dec2d440c7862e16a203fc1e512ce031a021c04300fd175e2038951137904060148abc81a301ac08080d1008d0ace54982b3059a0822179c2f3041117461a183610651162621f844711a10d8e1b182708a9b0da4544454789e22baa02ec1c3080e017224fca77093d15062c480aa88f30e34104423788f22c542378237154111960d7849a826f0a0409b84050a9a119202ec13300b90ece1d984e5074d126e09c8116876b0ed424d45158876151a19bc44f066d038e1d180e289d7106c4a1410988420422152c40105490876201821c888b2b2c56d436f883a1502185c447166d02d61b780b48527111427541e986fe07a2112c3b312d508661508a4483b30ecc18541b1876a08620bec0090525059e0be81668317057c2778505022a04640a58a5303b2062c0d781b1044a14521b5c36b164117160b189c4832f060c0cb8a4f030d170e045876e8a470ddc29145ad86f20c64104456588461592049c7dd012622ba19bc333066e0cf444045ab811a1b622ccc5990e3112860e187c087a30f4425045a987660f1c10445a18e9e022c3e5459b8122179a2ccc08f0db11656042872884df0da41374593873208222c8c3c706da0f8c1d341c984fe0f5a0e3c1c9038e081a2c4cb530655161633080910ce1160e2038930896b05ec25a89b4818f07940634127801e049a2c0c0e70b1515de1d08037055e0bbc174832d065e09441bb83bd041115c629285638122156e04687328a4b1dc4290c08b0fb9135e33a808f0c9501a631f80830c95) (ReplayFast.packedGroup 6 0x290c0c882e5015e119427d855f089a26840838412843f11f40a2877101f6087c13282d715fa13bc04180af0ae228cc30982d90bc50b5e10f827588fa1dc400b88830106063437f4265843e11f40a2877104ca09c442882f50c1a02bc27785c507f2216a10fc47d028a09cc0ae827515fa26a410f427584e605740a2801701f60e9444f82bb1506066c30d427388fa09c442e426588fa005c1388858828b03ec0a28895127a19ea0c6c2d90ae105160a2847d031a04d457e84e9123215c444a8b4f0ddd0516132847d031a1dc413880830de615c44fb8b4f0ac20d6c430814510bd099623e827110a506364e6801701f60e944558891113e063437f893d0cee09cc42c84230ae22d3c16c8561117a220c45d840704c909ce00b89cd115609c60718570843f04d413e854d0a69074604286fe831706d42dc85b712d1019629484da80bb04d44d3401780ba03ec2b88017146613840ab8a1702ee038c03285070c59017607d8571002e038c03288e707e2138449e805d08c1019604a8571002e13840ab8a1702ee03ec519818b01f615c400b84e1142e225449e805d07e22a5a02ec00d09c2285c100802f0c62087c03280e104e209d41ca805c8317141c30f414d811222ba068c333066e0cd445840c38e1e227202ec28d0611005e2b880fb074a005c4fb89d706b60cc41bb82f714660b642b0805d018609cc17980d1130a0742068c2d91466034404685ee81a3025c18d80cb029a02341d189d70ac228cc4fb8377063600bc06584810b6216bc2fe85d50316039c4ad85130bf215d416b806100b20b5403180d085e70bcc4c2808d0ea909ce4eb89f706ee0e3c139856105b2032c2588321011a1de2190c08d063612043c985bf0b7a062c1f8878e863b02342f840c381f6005c2b889f713ae0cc41bb82f714660b641c7827306b6225430f8985110901761c7827306b6030c02e86e7130a235a02ec8e5035e0172061c87f0186185a139c36504e50176046805c85ef073c0f6c0870b55079e04185ec839f063438141c981061d920c6c0830ee101762f9805d09bd030e4c2888c816b07fc3b4401787ea005a039c1a50185006608080590b01005e17a82bd03ce0c7400b809505ed005e09980970ae2032c07d804f074a07b404a86e308460c844f1840904fe05340e7852d098624642f081c90032005c54c8a4705ca02d40c684c900e50c8609980fb001a24f4329831f8846179a18ec0950af1079e0f389b311b1079e15e82f5115e03ec2b8802f0c8e1c4418e840904fe1b7421181e7056e0aec33d82618266039c51d804702ae01bc13089c4863b03ec36e842307e20c744e284ef112a003449e84e30ade0aec33c431d82be0ba449e889285ef02343be42f581f6066e5198570829b10240cd814c85af00bc1ce80ff01b90af64d789f284ab26bc37e80830ed507a62a889470a5a0c8413441e7863a0c7c1928936835719cc51088a4834f140c293870b0391068e09a84030ba5066e0ae81a7034612da0c1c08d0d1d0536211855907de133427885270a7a05320b4c0e700520e8c4fb8575081a144a0a6c15d05762d2408c804104ae094c1d481af035603941b882f5067d03ee00a86af02d205341d286cf0ae2060c12a819303d2079c28784b505d222b407d83a313ee224c1b2876f0336020c380423b8de6020c3a941e9880604d40f3817b0846143c26384b509ea055c174853d01120c9438082f70955079e12a885c8327228425a8854830705a40a683a50ae2047444f823b11560e8c4eb8183072621620c1c331116e05ec26387290a4e24ac441834d069e1c720a6c6af032605a41d28571057a22e412a88b9080604d408e8183164a2cbc4d084f509e613dc4a78925022e0b5c42e814d03d60fdc464845314461144191848f03ce2d3c2f585130df9079e53d81890b3e16942d381e703d10c8e1d188ae85af2cbc4d084f7124a13cc4a78403164a04d427a82d7093605340f583f7119210ec51188b30cfe2a9438342d790ae21841d189f708760f4442f42bd832615c411d8255080604d45928b2f09ea10fc1fb88c8847705a4047876c832705a41d285710d4e227c12a85f510aa064c27d849b113a140c33983a313ee0d6c11d888d154e0fe443f423b86ca1da40cd81ff81061bea0c9c89f026a17d442a84fb09e6143c24d8527129e055c3398089022e1bec0d48a3b020a0adc16b833104ae21fa071c0e313ed03ee1738409090222b442d89f702f6108c1ad83750a7207fc2be852f0756134402b80b701f505a61f88725074a1b3c2b8811d02d2097c53d823b006a080450b84e10cb60e4c0c983a3030e08e408082bd15561aa215ec3a3070e1024457864b08362564191853884771abc2048481165e08ec42e88c10c06057c4e38501167a159415e852d099e0dd402b80b901f508ee42e836f118105a61f88571023a10a401a8201142e138432d8393032605a40c3823b07e60ed424644298d5e1c941f88571139610a444a8b4f115d10a659787170cc60fd4460860302be13fc25d894f138a1cbc30c84290c251cbe301850502e600244ad82e309c62514337466390ae216c43083f510a2198c3a947179126214c44c87170ecd1cb621f88c8891727c43544393806a080450b839309c10f4654783d109151cae20388ca8e53255c28c4725874a228a38bc7171381)))) (q (q (q (ReplayFast.packedGroup 6 0x8dc1b4838500b60da44e7838501920cac0be83310c3e1dc405f870280b709943b6405180120004009823706d20e1402d80710215002600486af0012004c5948771162208d2004c48900260194201807100a2204c0044071880604d40d2808d05422c6c10e40658002245422780650026023406040658836177a028c41f10510026046857102e6070c3a2400180260474127818d06d2005400086ab0d6a1a5c358868d0806107c09a85d3037a07542378471001229440a1823d0161000600a8817049e00540c688b9054201c405683f906d20cac1988a9d070e0e7c0008467002601940288261087a09bc3b9426186d20cac1988a9d070e0e7c00084671116189449b8381050604f415b826084df221c3108937017e0e0414182b70e0a098613082a480cb107c199888b0c4a151c0324051802604d4201811d07de156427a826f098a257c2a385dd00a20a0c3044293811a0a4a127c3f10159063612787710542093c58d81df0319093e0ef808d16521abc00982358e5615644af8571119607142eb858310ba205c01a81331436187a056c0ad046a1dc41508515049e021c2aa86d88527112422087c684df1be44a3424f8f6e0f143c04235815a1dc415081df0a2a02b40c6c693002603060608571094205ce2a88919137a1d0c3b0866b006a286c2fd40c1880e1f02056c2a101820da40b98515011a06340de846f08e22944056418d80260474579818d03af232421e88cc838322fc21e88ba831b174c0ea800906c502e642f843d10c502de40c843d103902b611e80b7015a02e42c7417381820234150851506d2075454e832b0ae200041c383990662063413782e307aa0aa4239853d02e60fac19288c9046a23320b9c2a10a2a0aa429b851b1192233422c88c0824f112422086c28183004c15081df018214541b58127011a093c0e281d6824f00240ef8013054205cc2b9829507ea0a4c17d835b06ca0824187836f03820714093436f854214540ef836f011a049e395881b11a62314430812711110dbe203851d0e3e174a127c6b305420be40ef808d1036093c45e41d78012004c20385d3011a075c2eb86ab026a1a5a0ebc08d1006174c09a81d686d7030422d8570869b106c20f88c68183077c00982a101821454366834d0ba60d8e08e808d090a205a127c63d10c10306009834d01820fd4127434d8382071446540c1851a0fd40ef89ef00020304009429387c60f7c1af8644849f077c12784f9011a206c31188c50d962182127c40705420be42e9824f090e023435a86a10d5a049c34b424f880e15644af8125023a270404685dd0cd6200a060c4070182101c20f86430aa6257c2ab812502ee05440ab808d049e19ac40688151032124c219424f8c42184c30e82b91501077e14983268183077c060841b0cd6023431241df811a2072060c08d118d01c60ef80c08027093c13a801300e215c21a4c5c30fb501c600a8071039d096e38080830edd01c624c80150ac201c4464843b119501c62b082d901c6003c24c80151172103c1ad80710eca1a94444888710a20ffc1b140718932005445c88cb001e256c07183ff054a2c941a44013802a09d4038801284a7280c370407180e214920e4c77301061c12038c071039d03260e486f680e3003c4ad80710192096c1fc8a6b044a258a038c49904a60c9c2b3838700e22224221888a80e3003c4ad8b2906d6110c40d86b30cfe0aec59d80710a7e0d34311436b801e256c59486b5103a1a0415d8b3b00e214fc312834d8ad2286c01a8b1284a7221459484991196003c1ff895b0dea094a1a4c2bb04a7153c499891d15b2094a19bc42310b50cd617686368667108c20f8862864f0c9c21e843b11a50c9e467844311a10c96463843d11850c8e0af84ef0a0a04542ae8518849f102c00940eb87c603aa068c24f01a106462008190864306cc581431f880e171a17bc0850d210bd6204849c85e70ec423f4291864e0daa0ebc1d710b20a364b8857083af02342b889710eb9063614682910319004e00981d704eb280441c41d783ae15c2139c743043f023440b41d783ae003c4b841d788f221720dfc08b0f85004e00a801281d703ac25f418d84120e4419483bd04a106161c883488027205c009857082831a340418686827b1ddc04187088027004c24c88388027051c0098009107222e409e8141030a283a009c0130c3d049e21184828027004c083c3f51171004e4428107107219ec0078013024e0c7a076c02907ba03b41c88250820f20e4007895a815f041c057801713f50516046878c8217023404386d4820f06fc0a2818d0216041c07d83a50da215c44fb856114660d6c41b86350be506fe0df8145031a041c1d282710eb106fe07d83a5015e041c0c681450f12003449e81d50ca210d44bc418d820e06343b08271028906360578403026a108c0394145860602ba085c087015d041e04680af88fa05142048771139a0e9424081d704e609d409a821f05022d0c442818d032202bc27784fb0abe11942c384771342105420984af089a06fc2bd810707b2042a0c6c3fb114a10c40c686fa843f075c10f847d0ee203ec16b818d05e624bc04185e285e7066c2ed42d78cde24bc309427583ae09d2132c0830dfd075e10f814508121dc44e6801701f60e942408273117204d413e84fd0cf624bc30f81d71146) (ReplayFast.packedGroup 6 0x18ea03dc03509161af401ac13f00f603cc0338189002a07542b8817f01c6097c53d83f103d22aec10283f703d2001c1938071006a02e411e88a2806b00d40b58128827f0054033888481c72aec07183f113ee275c1ad8331027e220c337885110fe10041ba85030bfd04fe1dd88b8825707443ec412982ce071c0038129027e04aa024c07d009106260c888c101e6062455d8570831301ec0c88067047608d412f8a7b10ba057c0c4817105ba21dc2d1423583aa01ec12f8ab30ae1064603d806701e60c040c8808d0f6d06460c8823504be0624046857115760b740b8879d05ce0ae41bd85a2846b08d40c8825f031215c455d82dd02e2235c1bd868305ce0afc2d14235811a1dfa033cacf07f2019a0c3c9bb0ce901c633e843d0d01019e2b8806707d60fb400a80f3000e01ec12f817f14f6094c55d818707f6228c11a8325017201c433d423593ee0e8c4eb82d906b60d1c1ba84910a5611a44a782350681094e1fd872d115d087617b825280cf0fe42b8801501e60fd403d830100ce061c156821d0972228a033c06711450c06079817f0ae10ab6156841b066d0ab649a88a083d32ca4451406785ce0fd410e806703d222ba136c68b0231098e3e7841d08421fda11dc0f30323061c2b8417f800e261a079c0150d5e01ec11d82e7032203cc00a85710c3e07544428263165205fc20083f11171098e071826d07e22c94102423b8ae2075400a82b51145064603d801501e60644033861f11820a8418641fb83f622ba0e4c88b088e22020c8c0f3002a15c403d847d0322187a0d8c8a5087a22a20c8c25f06ae228c44283a104fe0cb4197833106b6098a09ec589036103ce1fd80f2820f234c20c88c481e70fe40838191002a01ec2b881d50c3e08ec079813d087a072211dc2e701022304156867a81e70d3430f82e701e5064608381d5002a15c403d83f905b2079c4fb835b05b2038c0c883eb06ea140c11d830104b5064642e83f50321079e0f385e2820f0fe42b8801503aa01ec19d83330646097c0eb810706af0ad453c434190be216c57d8664820f20b4079c107080203ca19dc5710326228a199c571056a185a191c62f11450c460ae8672861f0e14305856686070ad418140f981f21632186c88511460b9c13f856a860313bc2c3810685f70c1c4b242ef810e024425142c581ce0e8407080dd045e07fa160c2b5046d0ac656b849502090abe0468788810300a404042ad94ba281428f42ab86a21502040c0e707f60202128c0dd06020942154c16f15a6197a152c24b06e6259a14ac383053908de26087d480f708dc03d889485071ba43ea4237800201ec45789cb00f701ec2154139850604e4160400d884608dc2b483310a7e0034196429189ce044a0c2c033030909961978265065906161d081850ba22d540f982cf055d064645c81910c3d0a3e000889485170234327414b829615c2142c08d16350a06048869884df1014488426d84fe27dc4eb826586b60cc422e421f843e238a130c2e90291093e20288dc847b15a415d8aa2846f15a41ab423585d215b210fc4051209087620088b8841f057c19d86de83ab27340ea4205850a22e20ffc2030426197a0fdc44b088e23320eac7a9011a22ba0e1c8cd084221720decb270ec106ee4d7888e8363243445a843d1161064e01a8001032506ae1c586c8834b0dfc235419984fa10445994081869e02044a64197858e115205bc0b7088211244154195869e24a419540fb869e0a244b182ab072e28ac07d41938742063c5498ab081bf09fc06f418d82da0b4450c8197148105d654b8175145a09141024187806a26720bec039048209240c38a6482e709fc212414b801625ba09dc29106da0f4c06e408195ae078c040410b8362066207dc2e101e20c1c23a40f9859a03de1a2828681e70a0410740ed84fa037e18683ee81930b8c2a540c1806607cc16282b080a703e402940bf835e189a038c07106450176201805c8163112422588da813f05740a5407b80020c0a038c53d14b901b60bd8a4880cf106c460406580f6019a01bc009100d00361c38b3a80030004006896f0ae1003e01c8b41145e08b414581ba8003003c000846d01e618fc197402188820d0200bc1ab0df5003e00b8001001e019444288390ee2233404587dd074200dc4c38a9d16221cac01084190842063c460885d04da0bbc56a816b163e2a6c1948251068a03da032c001056a158a011c08d0f8500861d082ad056e2762007c0010042003c4c3852480430234000800f130e02443994001804200043ce4021800202344514017874a005c00080bf00da03ec0468834802f003c001840f093209c400b800100761e740008021011a07fa010c9d7066200042b0802100ca008c036c08d102101962b0838f07460d941f8865c8047023443f8617113e229c03688a480430d941af838f0412003c1478a6b062229fc010802300e204ec04f401780ca00041fe80b1017e15c44eb80e3074627dc0b480ed06be0d641e880c1011a20d400b881081830304046889f106a064c40840c18d3a03ec34d40bf8e7a03ec3a440b1801e256c2b840ad848e259204fc9d7074607ec04f80de80e3040c5308241032901965a785708027021439a40018026000402dc05b015e1d0a02dc0af043d014604187428013108c20f880a8003004c000800900a2)) (q (ReplayFast.packedGroup 6 0x28a41fa81ab01d600dc0ea801d005600ec1fa81ab01d2091c0758001003e071c1fd80b7004600242a8852d14520d6c1a7836106ce258c2a080d30042097413582770b5a01ac1eb817710462014084880e8043002408e80c7044a01ac0bb84f5002a05fa00fc3f9023a00ec1fa814303aa00740158023069e0004514804d005e03ac0748243048e080c010801f006f00dc1bc80f3053900de12e854509ca2b0a010c171080610240cc85f702c2224443281f10266167200fc1d5003a013401d80e9048e258c1a7854101a603ac0158a2906c20d9c104801f04ba0c64135806b02ee09dc1c383fb07ea008c17c8021036201741498071057e0c92010ca2906b6000401b80210aa615442a789250a5a253c28c83d70469007e0ea801d007603a41238963069e15040698387005628a41b083fb07ea008c00082b7018e0894035817700ba007c20184090332083c0b088911372219202ec2f903620174255853f09760054130405d81721124220887a803f0be41fd80210aa6153c29d894f0956007a026c1d5003a00ac514835b07f60fd401182f900760d3c000838b03be0bd4026827707660972026c5530aa2153c492852d129e0f5c11e81ef0b0a2c1411a403b8336007201bc20f04a60742015c34f05120ad421680e900560b2c1358a2a8057091c07880f503c602aa00ec3f900460754015801d006e0f941f083e7007602041d389628077075408e834f000200441f48003007603541964037803a00ac0ea83f5004600dc04081aa806f07541a7807b014e000408e80370022000a01bc03b01aa258a00ec02300560be40ea83fb07ea09cc1a7800114520d6c00e829704ba0b4c15b8963070e173401b8127036214e408d81c8806f0be42a7894f1292007e17c8191003e04d436d805d022621c200fc8ff10de227c53e88fa803b0754011802b003a0134514801f006d01361fd834f12b62b5c158810501ce006c1248ad30b1500de01586c903a9007e1fd834f06c20d9c4b185a9041209741db80ef014e0dcc569801f009900761a78001003a28a4364803712c609741c88308806f139459f82de803b0d3c195896306c20d9c546820904ba0e441db803b014e0074001402b83aa0fd40118001023a00ac01b80a307c20f9c1b68a2881470ad414483fb069e01ec05180a901e2092c569802d059627d203dc34f00020a5451480d704b900de15a8289069e000414389630a8200441f38003132a03c4056810e8057075415a83fb07ea09cc011834f000201ec14381df05ea28a4081802b0aa214b407d8145026a00da081c34f00f60b2c5158995049a258a01bc2f5006e067411d40fb86b60ad4144834f04ce09a413b82e304ba28ac07880d783ca258a03dc29705860972015c10300f5008e13983f503aa0fec000802b03be0bd401180d70062263c1fc82190ab2093c11382f081d30fec1a782fb0145008e1fc81d501ae263c018800107ea00ac17a83fb03be008c26a81fc80470754018898f00020bd41fd81df056a008c07481c904c6106444940e985ea077c07485510ab204dc127861b0c460d742f640e98caa22e43b88b43020d008e17a81df01f6008c074828a81f71564046824f0b3503a6011809104bd035e1fc81d5000200ac08e80d700220a3206bc1d5000203ec1a7832b12c616441e3836d07ce0a641838ad7151900ae0ea834f07f2258c0ca82a1005600c44c785410716039c07480d70cb22cb2015c1d507f60fd41fc81950432258c1c38001005610240b38ace805708640e485c10056046e224843d112d00ae2a8854f1232253c0a281350236224c44b811306aa09f44d081eb0056295208dc145026a153c28d894f0aa224642a9854305160bfc089879304fa06bc249802b1342117c0bb811a832b07541a7832b06ce0d844b183f907ea0fec00081950062263c2a083b704120a4410784d5036207f2148c47508a906560ea800101f60fec1fa83f909aa06c410781d1032a154448c846314f60bfc3ce41b189da06c20fec559049e07f2011c419004509361e4829906a6093412e801d014d089e2018226851702343c7427d851619c2131c559049e151c314425f8fde1cc43fa835d0fe5094e4c683d68047008c46641fd8dce185a062c1fd014a0314103411b82a205540ab81eb08ae046a0a2c1451121093e278895f14e1083e201840911c1067636f84bb09e215dc20e815f049e01740d1811b041e067431b424f849e027c31c424f8d8207c4355423d90d2183c34288528477224c35c88f1063e23ba11ac161138a18aa010c4970a9e08d44a783fb0042044c37681168043176433280210cd908d630888750cc219a2102c08d11190746157888c83931e54046889a838f100c204881e826f225c45d88cf026e18820ccc403081223b20c8c8a9011a1e8a058c0b10391062612788d4824f049c358418385de08720a5c14b000d05fe3ff860482d70b9c4a340fb856a03ea0b3c34f12c6182c1954129863604a209fc80f0253023439f80010e75040e045826281e70f841b640e380021de203dc07b084210743de407b8ec610643af4067879a040a01bc86d006e199c43389c3052100de43583ff10c900d6200827d0795003629485330331001e00382728013002401b8421104d001e01a86af00f600d403380f3060208ec0c185711576001c35186bb001a) (ReplayFast.packedGroup 6 0x744a44067803a156202fc01d0a9d017600e855280b700741514057803a05ca02ac0e100ce036a027c01d0ba5011600e83ee808300742a8403f8a8e003200ec6cf007e0074181855a807f00743ee8771011e0ad4457401d803a07a400e8284803f0ad403a401d803a016c0a58839012a09c4424401d807e0104057801d007e007c020c0a3038500fe0a5882f094e108c4238421109e18bc2d04033850e03dc1a58209059a2d52017c8410fa220fa016ca1905a22844520818d00ee017a013c28706860ee200bc017000211f200bc89501de09cc0578017089e00bc0278027006600fc01682550082023c34680450a6101062048553124a22d4354806d008a1f5a01fc40901f500ce204854f129e0fbc019892f04aa01043244033889e009c0198409125a00fc0ae80df0bb500fe204854f129e0392013c0270ae200fc0148255008a122a01fc40900aa025c01f89b700ae0c4201fc6a7007e18da02ac4090a9e253c1f784cb0186061c02b806e804f01542b8802702ae017403b858104a90176204854f129e0fbc29e80af04aa28ec02082b70c32185c06b8624804f10242a7894f0aa624944e281150292047c013864880ab15c4204805502ba135a02ac0cb0a9e253c2a98543124a0fbc2658115023205244908131025e05e41058055012e06d42dd85090a1614342888517045207dc25285cf0616172a02ac0c3030e02640c5404f881203bc139802f002e013c02a8079005a041c02e80a7030501761f7850307420cb4197833106b6257402e826880f310241fb82e901e1015602780ef005e00cc083807901de09cc027802f0179013e20480ef04e600bc057804f01261abc25c88a900aa02d2049c409012626dc25c831081270cd4353404f81de09cc204802f02e601e42b88a33081205cc02781e70bb6185c04b803e80d315fc485402f84e602bc01781fa80bb0adc064402f8ae200bc00b805d02ae073c1c2856701ce28ec2c08523018d017602e802f002e03bc13981cf06a204140d4895502320fcc278800d0d550176017801701de09cc03480af013a24bc10e83850ace0f1c14d844305d60d84060834902be024c02e409d830a0e84497826504fe03a2034c0af039e0e142b38053078e24bc2e483a6805f09cc05781fb01de09cc00b802f039e159c1d0857080bb17b40458304805f113c034802f012e159c1c3867b00ba228a049c1a7168901760ae831b1282017449f838104f60ebc10680cd0cae0cfa017c02f00d302bc0fd402f8e0601a404984ef0a4e14f4041802f0ed1024e0ae8afd0232024c15d8099013a085a049c3f3113d005e0778273015e102400b80f307de153c4a780f5005a027c02080ab014e122c0228092814f00b420485511232154c49280af023a03440758695136e25844de8157053607d44f580a701f21f82075c1470bba1894524860081a300b407383a104a102ae0168147085a17b4047808b0c320b14300409f84aa09cc20480ef01e6005c055809f02be03d4016825b05a203b451883f1025502ae20483ef0a4e013c05580d1155203ac57c40ab81ea00b420480af0206041c49780aa820f102406f4103805a0e8449780df1536189431085e3085e187207ac0bd01e903ee26b815d136e122a07ac4090cf60574078c9b70d5d03964e28648817b00cc204854f129e24b406f85db02ba03c204fc54f129e26dc13640558812154c492806d0fda00a402240178ae203bc139801701e6015401480450d5e03bc1398017081203cc2a7894f07de01540208079925e187a02ac4090a9e253c2a98925015e0154454867302ba26dc4e284dd0d4e185c51987ec80ab025c02b803f0cf5005e451825501de03cc13980170812154448c8553124a01e40a0817b136e25844de815700a901e60778409125e05cc30f40178812153c4a7801700f2015e20485511232154c49283ef0a7a134c281817b136e0b9c0b583bf13da25844de84d90242056c0ac805707560f0c13d82790446074c2da85b3047d01e6204854f129e0fbc265867b00df026401f405381ce28cc155404581ce10242a9892507de134c0bd89b712c2055c0f58045020201bc029407594061baa02cc05900f2164c06e4041826609fc05e89a2807f10242a7894f0aa624941f7853d099605744d38a3d057600fc0208b3b013e271408c812f05ca01d406683ad042212f4072409982ba0aec0208099023103ce13980af03ad009e20485510ba614b448c812d095a0e6c0bb8277004d030601980c1071a0aca078c9c50c3d03be4428009039d03ae21686ae81d3188c221862481af107c1c440cf889223d205dc2b5053d015621185530a761544267816b124e0b9c4f6805500ae0adc03780cf0176152439340d580020532048c283010e0242069c4090e2502e621e849308322a7a056c2f3034a0d62048c0910dc902ae2f180850c0102a60fc888b087a221a053c02d058e0732051c08d0379004600080108103110422488f6802300444ad407b8c4210f4312407188821124319405d88460aec2598b3a809b039c0148b350a2500ee00085cc806f0004204842a805f0aec4ed8b48805700041404023811a2212010c4091129002602d8008803f02bc1d28824803b108c404400983aa0fec1a78001003a00ac01d800901d2091c158838b0d8d00261fc803b03aa0074015834f0002))) (q (q (ReplayFast.packedGroup 6 0x4102800b80020b0401d800500120004005801300720e9400780190056063c51883a107ee2a4415b8081008a023429380e304ae0cc419483cf05fa24b418e4013800204a4407400b80020c6c09f800b002600940154013807600e40078001125a004c18e4019801e00ec009c13300e5002e01d8005001200e4000889310fa00644968615001619c409c8012801700e4496803b074a000444d800f032e00cc00540198002009411b401380760e940078001112618544488671003201e2008c0030ae1003e00780370075003e01d8409051d001e01f803a800b007c02882bd000a0fdc002803b001e04740168039000e063c51883a1054e018c4cb4007800a0fe40f6803b003e00a401083a50022077c0038157168200bc0bb82b7002600ea003c007003a225a009c01b002616540e2864c802701d4020833d1232009c4df8012804f02143fe401b80360492003c00712d9004600283f9003e00140078029007200441f9803d0b1a0e5c06083e7004d00f601e81ba802307b400f8005001e0fc41d28011027a00a4008805f007a225c448832110f9004601c83a50b1a0e5c24f8011018100a604380d4801f007c0f68089115e064c10e4005800a003c01481bb0326024200cc89b087a0062014c0010579003e002801f021a08ca002c00f000a010c014801f04e60e9402383f3010a0ce2023c03b00720e9436980850781003e01d82730072102400f80670a8e021c0028043010a0fcc3ec4005808600a401d8273081200e41d2801f000a017c0208087129e2464538800f003a011c02682d70092109c497861c809b02140b187da809319bc340842f0cf1011e461862102c624bc33e401d8812017c4a7801c801f007c01d8273074a04740078157003b04644b68085035900160218029007609cc2048039074a047405481df027a1b5c2c6801d071a0e5c24f80ad00220a1c002817d001e05d4167804880870ad415e403d8076102401c803d00ce021c0448547115500f601d8039074a02c4369806880530fec01d81b9074a00e4110801f04e6102402181b3010e0214014805f00ba019c4a785430a8e04640ab803d04b628bc24980b900de026c16582c9036e165a021c9af003e021c04288b1056a1f7a01ec3f5117d007e2cc800d80761bc40578723003e00f4006803b0002034c02180010e261c342f28715012e023c344892f0c8100160f9800500c900f6006803b0de202bc391870d007a010e2248702807b000438980d300ad003600683f50e35003601d86f1026a100c057803d0086048c4af800c808700f401d86f1026a02bc021811709e200363918447087a1c64390800107f61c4c006870c808700f40d08702807b00ec37881350806017c04a894f022e067c381403b829609d2017c43705c200e40a8810b02a500461c683e701ee0042014c0bb027900960008ab2803b01c403d401b9232010200cc3f3112d0046056828680171d9c30a8899038a04cc221804e800f13c4033400383aa039c014895b000618bc1d080d10a260374519822f03fe018c1ed400392b6039c014800306960d141a88007146600442c58047003203fc16a801b004a144c01480e712b6000c1a58345000e0044023801901fe0b5415b858b02ae002c1a8834f066208040178007003203f4073895b00060d2c1a280110b160094289821502ca081c1a783510052011c07f820104120c540008a3304b20adc0ab800b003a0cc401e8043007602a405b897d04ae06a42948527014a01fc2a385e90166105c3034043800223cc2e6847b0461009601480e712b6000c1a58345000e0044023801901fe0b54030858b14660d4406c8155004900ee03384f100ea09cc4e28119017e0b5a017c84d04e6212c029402581ce006e15282a8803300a4073895b00060d2c1a280070022011c2c58a33020215d406e81d900d6053c11681fe802300a402c400780060d441a2834b069e256c00080e7005205a4003801104e600640ab8025008e006c03e80a5041206a410d839916aa01340ef816d00750096001801100320d140b48043004a00bc0b48055042a2ce202ac0e70052144c02a83990482091416a816e805f004400181690032010c012834f0696001c014805b02da0b6c1f0843902a900961a8834501ce00a408080dd042a0e6418982d5005e059406280a10049016e02d8101042a08b40a7820280b72ae411c83e1030205b416d40198052000c1a2834b0002039c00c820907322d5409d832e8023001c008403b823213bc4a7853d00be23cc34f8843043e0624362826e805f085458582028033160418b8a3a80070064003895b003202740738ad7070a0aac2b380290036011c15b810500020fcc00189d70352055c1c3835b04e600bc01d806d14f6046427484ef0a5a14f4134805b111901b62b3838707f601b403b80990d6e284c35f407791fa284c46b406d80020abc067806c805f159c1c38001108e1a7c017809910660784422405392fa20ec41e849300ed00660828ad703c6256c02982b10222084c00c40038052160400d8002813b00a415880e7020a09041098054803b039c014822b039607740ed80a4802f007400b4099803a0c3a01ac01d0069025e00e84b8812b00740d14093803a2502047c01d05d901ce00e807280f300743304077803a2b1203ac01d12b901be00e8a3680db) (ReplayFast.packedGroup 3 0x4433c401d87ee006200dc08d0016221200cc08d01e600ea009c00b007609cc0578005001e000400c844f088210f405481271136012c1738013118d006604680190d5e0a3c002800f0132020c00f4019801600ec13980af000a003c00080a9024e023444b804b05ce0c94009c03507e20702005c0830076002400f400584e600ec00980050012006c00a800b001e22143b880190a41006e00983a500360ad400e843d037e0a7a00ec013074a006c15a829f0036022c3df401b80260fcc1fd82b5002a002c01c803b09521b4c4424019808214b40c78a3107420b8c15b826913f201d2009c0151145002e00580010f12)) (q (ReplayFast.packedGroup 2 0x543b8803b00020234002800f010615c400680090046023c00680030cf5000600c83f30036004c000800b002227a41398031000d00461be800b8036023400c8013006200140008567125a0e1c00588910c3609fc04980110ced002e00c8567070e004c018892d00360234005800500021114049801d09d6) (ReplayFast.packedGroup 0 0xea80010076005400b885c8003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16061 : (runProg 6 (evenMask 217) (s16061,get4 s16061 0) p16061).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 10] [15] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 10] [63] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6271 := (m.poolC false [10, 51] [63] 0 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h55 h66 h75 h82 h89 h114 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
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
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have good : Claims4 f s16061 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z7497 u55 55) u82 82) u119 119),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1512,(R u49 Z2578 49),(R Z6782 u89 89)⟩,⟨⟨Z404,(R Z7690 u89 89),Z404,Z404⟩,Z1828,Z3105,(R Z6991 u89 89)⟩,⟨⟨(R Z773 u75 75),(R (R Z7808 u55 55) u119 119),(R Z773 u75 75),(R Z773 u75 75)⟩,Z2030,Z3519,(R Z7243 u89 89)⟩,⟨Z1195,(R u112 Z2281 112),Z3868,(R (R (R Z7358 u55 55) u75 75) u119 119)⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z7534 u82 82),(R Z189 u66 66),(R Z189 u66 66)⟩,(R u96 Z1560 96),(R u49 Z2699 49),(R Z6836 u89 89)⟩,⟨⟨Z501,(R Z7707 u89 89),Z501,Z501⟩,Z1871,(R Z3262 u119 119),(R Z7107 u89 89)⟩,⟨(R (R Z959 u3 3) u17 17),(R u9 Z2096 9),Z3633,(R (R Z7287 u55 55) u119 119)⟩,⟨Z1258,Z2339,Z5357,(R Z7375 u75 75)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R (R Z7601 u55 55) u119 119),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R u96 Z1643 96),(R u49 Z2902 49),(R (R Z6913 u55 55) u119 119)⟩,⟨⟨Z588,(R (R (R Z7723 u55 55) u89 89) u119 119),Z588,Z588⟩,Z1943,Z3351,Z7162⟩,⟨Z1025,Z2164,Z3715,(R (R Z7314 u75 75) u82 82)⟩,⟨Z1374,(R u48 Z2403 48),(R Z6265 u75 75),(R (R (R Z7393 u55 55) u75 75) u119 119)⟩⟩,⟨⟨⟨Z343,(R Z7641 u89 89),Z343,Z343⟩,Z1771,Z2984,Z6937⟩,⟨⟨(R Z669 u73 73),Z7770,(R Z669 u73 73),(R Z669 u73 73)⟩,Z1975,Z3455,(R Z7191 u89 89)⟩,⟨Z1105,Z2218,Z3813,(R (R (R Z7339 u55 55) u75 75) u119 119)⟩,⟨(R u96 Z1450 96),(R u112 Z2474 112),(R Z6748 u75 75),(R Z7442 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R (R (R Z7508 u55 55) u82 82) u119 119),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1518 u89 89),(R u49 Z2591 49),(R Z6807 u89 89)⟩,⟨⟨(R u9 (R u1 Z415 1) 9),(R Z7695 u89 89),(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,Z1846,Z3141,(R (R Z7049 u55 55) u119 119)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z7816,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u48 Z2050 48),Z3563,(R Z7247 u89 89)⟩,⟨(R Z1200 u119 119),Z2312,Z3880,(R Z7362 u75 75)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R Z7563 u55 55) u82 82) u119 119),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u32 Z1581 32),Z2743,Z6850⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R Z7711 u89 89),(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R (R Z1897 u5 5) u33 33),(R u48 (R u32 Z3284 32) 48),(R Z7121 u89 89)⟩,⟨(R (R Z986 u81 81) u115 115),(R (R Z2130 u97 97) u121 121),Z3641,(R Z7297 u75 75)⟩,⟨Z1307,(R u48 Z2349 48),Z5589,(R (R (R Z7379 u55 55) u75 75) u119 119)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z7614 u55 55) u119 119),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u96 Z1649 96),(R u49 Z2911 49),(R Z6920 u75 75)⟩,⟨⟨(R Z616 u75 75),(R (R (R Z7727 u55 55) u89 89) u119 119),(R Z616 u75 75),(R Z616 u75 75)⟩,Z1955,Z3372,(R Z7175 u75 75)⟩,⟨(R (R Z1065 u5 5) u17 17),Z2168,Z3758,(R Z7324 u75 75)⟩,⟨Z1404,(R u112 Z2429 112),(R (R (R Z6280 u55 55) u75 75) u119 119),(R Z7397 u75 75)⟩⟩,⟨⟨⟨Z349,Z7657,Z349,Z349⟩,(R (R Z1791 u3 3) u33 33),Z3044,Z6976⟩,⟨⟨Z703,(R (R Z7783 u55 55) u119 119),Z703,Z703⟩,Z2004,Z3489,Z7197⟩,⟨Z1129,Z2229,Z3835,(R (R Z7345 u75 75) u89 89)⟩,⟨(R u96 Z1458 96),(R u112 Z2487 112),(R Z6766 u75 75),Z7452⟩⟩⟩,⟨⟨⟨⟨(R Z139 u75 75),(R (R Z7514 u82 82) u89 89),(R Z139 u75 75),(R Z139 u75 75)⟩,(R u32 Z1531 32),Z2648,Z6823⟩,⟨⟨(R u9 (R u1 Z423 1) 9),(R Z7699 u89 89),(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,Z1852,(R (R Z3157 u117 117) u121 121),(R Z7061 u75 75)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z7844 u55 55) u119 119),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u112 Z2065 112),Z3589,Z7260⟩,⟨(R u32 Z1221 32),Z2328,Z4940,(R (R (R Z7366 u55 55) u75 75) u119 119)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z7578 u89 89),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u96 Z1602 96),(R Z2757 u50 50),Z6871⟩,⟨⟨Z518,(R Z7715 u89 89),Z518,Z518⟩,(R (R Z1920 u97 97) u117 117),(R u112 (R u96 Z3310 96) 112),(R Z7125 u89 89)⟩,⟨Z991,Z2136,Z3649,(R Z7302 u75 75)⟩,⟨Z1325,(R u112 Z2375 112),(R Z5967 u75 75),(R (R (R Z7384 u55 55) u75 75) u119 119)⟩⟩,⟨⟨⟨Z310,(R Z7633 u89 89),Z310,Z310⟩,Z1723,Z2950,(R Z6924 u75 75)⟩,⟨⟨Z647,(R Z7731 u89 89),Z647,Z647⟩,Z1960,Z3385,(R Z7180 u75 75)⟩,⟨(R (R Z1091 u81 81) u117 117),Z2172,Z3767,(R Z7331 u75 75)⟩,⟨(R (R Z1412 u75 75) u89 89),(R u112 Z2433 112),(R (R (R Z6518 u55 55) u89 89) u119 119),Z7433⟩⟩,⟨⟨⟨Z354,Z7662,Z354,Z354⟩,(R (R Z1814 u97 97) u115 115),(R (R Z3051 u115 115) u121 121),(R Z6983 u89 89)⟩,⟨⟨Z719,Z7790,Z719,Z719⟩,Z2016,Z3496,(R (R (R Z7211 u55 55) u82 82) u119 119)⟩,⟨(R Z1144 u82 82),(R u48 Z2253 48),Z3848,(R (R (R (R Z7349 u55 55) u75 75) u89 89) u119 119)⟩,⟨Z1484,(R u114 (R u113 Z2549 113) 114),(R Z6770 u75 75),Z7478⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),(R (R Z7519 u82 82) u89 89),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,(R u96 Z1549 96),(R u49 Z2686 49),(R Z6832 u89 89)⟩,⟨⟨(R u9 Z465 9),(R Z7703 u89 89),(R u9 Z465 9),(R u9 Z465 9)⟩,Z1859,Z3207,(R Z7085 u82 82)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R u112 Z2074 112),Z3616,(R (R Z7274 u55 55) u119 119)⟩,⟨(R u96 Z1236 96),Z2334,Z5196,(R Z7371 u75 75)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R Z7584 u55 55) u89 89) u119 119),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u96 Z1606 96),(R Z2891 u119 119),Z6895⟩,⟨⟨(R u9 Z528 9),(R (R (R Z7719 u55 55) u89 89) u119 119),(R u9 Z528 9),(R u9 Z528 9)⟩,Z1930,Z3326,Z7140⟩,⟨Z1005,Z2150,Z3663,(R Z7306 u75 75)⟩,⟨(R (R Z1357 u82 82) u89 89),(R u112 Z2385 112),(R Z6191 u89 89),(R Z7389 u75 75)⟩⟩,⟨⟨⟨Z331,(R Z7637 u89 89),Z331,Z331⟩,Z1749,(R Z2967 u50 50),(R (R (R Z6928 u55 55) u75 75) u119 119)⟩,⟨⟨Z660,(R (R Z7750 u55 55) u119 119),Z660,Z660⟩,Z1970,Z3395,(R (R (R Z7184 u55 55) u75 75) u119 119)⟩,⟨Z1096,Z2188,Z3774,(R Z7335 u75 75)⟩,⟨(R u32 Z1424 32),(R u48 Z2465 48),Z6719,(R Z7438 u89 89)⟩⟩,⟨⟨⟨Z383,Z7681,Z383,Z383⟩,Z1819,Z3080,(R Z6987 u89 89)⟩,⟨⟨Z724,(R (R Z7799 u55 55) u119 119),Z724,Z724⟩,(R Z2026 u119 119),Z3503,(R Z7239 u89 89)⟩,⟨Z1159,(R u112 Z2273 112),Z3855,(R Z7353 u75 75)⟩,⟨Z1500,(R u114 (R u113 Z2554 113) 114),(R Z6774 u75 75),(R (R Z7483 u55 55) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R (R Z7501 u82 82) u89 89),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,(R Z1514 u89 89),(R u49 Z2579 49),Z6792⟩,⟨⟨(R u9 (R u1 Z408 1) 9),(R Z7691 u89 89),(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,Z1834,Z3115,(R (R Z6997 u55 55) u119 119)⟩,⟨⟨(R Z775 u75 75),Z7811,(R Z775 u75 75),(R Z775 u75 75)⟩,(R u48 Z2032 48),Z3521,(R (R (R Z7244 u55 55) u89 89) u119 119)⟩,⟨(R Z1197 u119 119),(R u112 Z2286 112),Z3869,(R Z7359 u75 75)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z7538 u82 82),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u32 Z1573 32),(R u49 Z2700 49),(R Z6837 u89 89)⟩,⟨⟨Z504,(R (R (R Z7708 u55 55) u89 89) u119 119),Z504,Z504⟩,(R Z1892 u33 33),(R u48 (R u32 Z3274 32) 48),(R (R Z7114 u55 55) u119 119)⟩,⟨(R (R Z960 u3 3) u17 17),(R u9 Z2099 9),Z3635,(R (R Z7289 u55 55) u119 119)⟩,⟨(R u9 Z1264 9),Z2340,Z5473,(R Z7376 u75 75)⟩⟩,⟨⟨⟨Z289,Z7603,Z289,Z289⟩,(R u96 Z1644 96),(R u49 Z2904 49),(R Z6917 u75 75)⟩,⟨⟨Z591,(R Z7724 u89 89),Z591,Z591⟩,Z1951,Z3352,Z7171⟩,⟨(R Z1038 u82 82),Z2165,Z3733,(R (R (R (R Z7316 u55 55) u75 75) u82 82) u119 119)⟩,⟨Z1375,(R u48 Z2405 48),(R Z6269 u75 75),(R (R (R Z7394 u55 55) u75 75) u119 119)⟩⟩,⟨⟨⟨Z344,(R Z7642 u89 89),Z344,Z344⟩,(R (R Z1787 u3 3) u33 33),Z3004,(R Z6950 u82 82)⟩,⟨⟨(R Z670 u73 73),(R (R Z7772 u55 55) u119 119),(R Z670 u73 73),(R Z670 u73 73)⟩,Z1977,Z3458,Z7192⟩,⟨Z1114,Z2223,Z3823,(R Z7342 u75 75)⟩,⟨(R u96 Z1451 96),(R u112 Z2477 112),(R Z6753 u89 89),(R Z7443 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R Z7511 u82 82),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1520 32),Z2628,(R (R Z6814 u55 55) u119 119)⟩,⟨⟨(R u9 (R u1 Z417 1) 9),(R Z7696 u89 89),(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,Z1848,(R (R Z3152 u117 117) u121 121),Z7050⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7822,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u112 Z2058 112),Z3564,Z7252⟩,⟨(R u32 Z1206 32),Z2318,Z3881,(R Z7363 u75 75)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z7565 u82 82),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u96 Z1599 96),Z2744,Z6851⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z7712 u89 89),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,Z1899,(R u112 (R u96 Z3300 96) 112),(R Z7122 u89 89)⟩,⟨(R (R Z988 u81 81) u115 115),(R (R (R Z2133 u73 73) u97 97) u121 121),Z3642,(R Z7298 u75 75)⟩,⟨Z1312,(R u48 Z2350 48),Z5608,(R Z7380 u75 75)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z7619 u55 55) u119 119),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u96 Z1652 96),(R u49 Z2913 49),(R (R Z6921 u75 75) u89 89)⟩,⟨⟨Z618,(R (R (R Z7728 u55 55) u89 89) u119 119),Z618,Z618⟩,Z1957,Z3378,(R Z7176 u75 75)⟩,⟨(R (R Z1067 u5 5) u17 17),Z2169,Z3763,(R Z7325 u75 75)⟩,⟨(R (R Z1407 u75 75) u89 89),(R u112 Z2430 112),(R Z6503 u89 89),(R (R Z7419 u55 55) u119 119)⟩⟩,⟨⟨⟨Z350,Z7658,Z350,Z350⟩,Z1796,(R (R Z3046 u115 115) u121 121),(R (R Z6978 u55 55) u119 119)⟩,⟨⟨Z704,Z7785,Z704,Z704⟩,Z2007,Z3491,(R (R Z7198 u55 55) u119 119)⟩,⟨Z1130,(R Z2237 u75 75),Z3839,(R (R Z7346 u75 75) u89 89)⟩,⟨Z1466,(R u49 Z2496 49),(R Z6767 u75 75),Z7460⟩⟩⟩,⟨⟨⟨⟨Z160,(R (R Z7516 u82 82) u89 89),Z160,Z160⟩,(R u96 Z1546 96),(R Z2651 u50 50),(R Z6829 u89 89)⟩,⟨⟨(R u9 (R u1 Z424 1) 9),(R Z7700 u89 89),(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,Z1853,Z3163,(R (R (R Z7064 u55 55) u75 75) u119 119)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z7845 u55 55) u119 119),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u112 Z2067 112),Z3613,(R (R Z7261 u55 55) u119 119)⟩,⟨(R u96 Z1229 96),Z2330,Z4946,(R Z7367 u75 75)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z7579 u89 89),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u96 Z1603 96),(R Z2759 u50 50),Z6882⟩,⟨⟨Z519,(R Z7716 u89 89),Z519,Z519⟩,(R (R Z1922 u97 97) u117 117),Z3318,(R Z7126 u89 89)⟩,⟨Z992,Z2144,Z3651,(R (R (R Z7303 u55 55) u75 75) u119 119)⟩,⟨Z1327,(R u112 Z2376 112),(R Z6057 u89 89),(R Z7385 u75 75)⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),(R Z7634 u89 89),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),Z2956,(R Z6925 u75 75)⟩,⟨⟨Z648,(R Z7732 u89 89),Z648,Z648⟩,Z1963,Z3388,(R Z7181 u75 75)⟩,⟨(R (R Z1093 u81 81) u117 117),Z2177,Z3769,(R (R Z7332 u75 75) u89 89)⟩,⟨(R u32 Z1418 32),(R u112 Z2434 112),(R (R (R Z6520 u55 55) u89 89) u119 119),(R Z7434 u89 89)⟩⟩,⟨⟨⟨Z377,Z7666,Z377,Z377⟩,(R (R Z1815 u97 97) u115 115),Z3052,(R Z6984 u89 89)⟩,⟨⟨Z720,(R (R Z7792 u55 55) u119 119),Z720,Z720⟩,Z2018,Z3498,(R Z7227 u89 89)⟩,⟨(R Z1146 u82 82),(R u48 Z2254 48),Z3849,(R (R Z7350 u75 75) u89 89)⟩,⟨Z1485,(R u114 (R u113 Z2550 113) 114),(R Z6771 u75 75),Z7480⟩⟩⟩,⟨⟨⟨⟨Z172,(R (R Z7520 u82 82) u89 89),Z172,Z172⟩,(R u96 Z1556 96),(R u49 Z2687 49),(R Z6833 u89 89)⟩,⟨⟨(R u9 Z466 9),(R Z7704 u89 89),(R u9 Z466 9),(R u9 Z466 9)⟩,Z1866,Z3210,(R Z7087 u82 82)⟩,⟨(R (R Z909 u2 2) u50 50),Z2083,Z3619,(R (R Z7279 u55 55) u119 119)⟩,⟨(R u96 Z1241 96),Z2336,Z5202,(R Z7372 u75 75)⟩⟩,⟨⟨⟨Z244,Z7592,Z244,Z244⟩,(R u96 Z1607 96),(R u49 Z2895 49),(R (R Z6897 u55 55) u119 119)⟩,⟨⟨Z531,(R Z7720 u89 89),Z531,Z531⟩,Z1931,Z3328,(R (R Z7148 u55 55) u119 119)⟩,⟨Z1021,Z2153,Z3665,(R (R Z7311 u75 75) u82 82)⟩,⟨(R (R Z1358 u82 82) u89 89),(R u112 Z2386 112),(R (R Z6249 u75 75) u89 89),(R Z7390 u75 75)⟩⟩,⟨⟨⟨Z332,(R Z7638 u89 89),Z332,Z332⟩,(R u114 Z1750 114),(R Z2968 u50 50),(R Z6929 u75 75)⟩,⟨⟨(R Z665 u73 73),Z7753,(R Z665 u73 73),(R Z665 u73 73)⟩,Z1971,Z3397,(R Z7185 u75 75)⟩,⟨Z1100,Z2189,Z3793,(R Z7336 u75 75)⟩,⟨(R u96 Z1440 96),(R u48 Z2471 48),(R Z6720 u89 89),(R Z7439 u89 89)⟩⟩,⟨⟨⟨Z386,Z7686,Z386,Z386⟩,Z1820,Z3087,(R (R (R Z6988 u55 55) u89 89) u119 119)⟩,⟨⟨Z747,Z7803,Z747,Z747⟩,(R Z2027 u119 119),Z3505,(R Z7240 u89 89)⟩,⟨Z1160,(R u112 Z2275 112),Z3859,(R Z7354 u75 75)⟩,⟨Z1502,(R u114 (R u113 Z2556 113) 114),(R (R (R Z6775 u55 55) u75 75) u119 119),(R (R Z7485 u55 55) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z115 65),(R Z7503 u82 82),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1515 u89 89),(R u49 Z2589 49),(R (R Z6795 u82 82) u89 89)⟩,⟨⟨(R u9 (R u1 Z411 1) 9),(R (R (R Z7693 u55 55) u89 89) u119 119),(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,Z1843,Z3126,Z7004⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7813 u55 55) u119 119),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u48 Z2035 48),Z3524,(R Z7245 u89 89)⟩,⟨(R Z1198 u119 119),(R u112 Z2287 112),Z3871,(R Z7360 u75 75)⟩⟩,⟨⟨⟨(R Z193 u66 66),(R (R (R Z7542 u55 55) u82 82) u119 119),(R Z193 u66 66),(R Z193 u66 66)⟩,(R u32 Z1574 32),Z2734,(R Z6838 u89 89)⟩,⟨⟨(R (R Z506 u66 66) u73 73),(R Z7709 u89 89),(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,(R (R Z1894 u5 5) u33 33),(R u48 (R u32 Z3280 32) 48),(R Z7118 u89 89)⟩,⟨(R (R Z962 u3 3) u17 17),(R u9 Z2102 9),Z3637,(R (R Z7293 u75 75) u82 82)⟩,⟨(R u9 Z1270 9),Z2341,Z5559,(R Z7377 u75 75)⟩⟩,⟨⟨⟨(R Z294 u66 66),Z7604,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u96 Z1645 96),(R u49 Z2908 49),(R (R Z6918 u75 75) u82 82)⟩,⟨⟨Z605,(R Z7725 u89 89),Z605,Z605⟩,Z1953,Z3357,(R Z7173 u75 75)⟩,⟨(R Z1039 u82 82),Z2166,Z3741,(R (R Z7318 u75 75) u82 82)⟩,⟨Z1380,(R u48 Z2409 48),(R Z6271 u75 75),(R Z7395 u75 75)⟩⟩,⟨⟨⟨Z346,Z7654,Z346,Z346⟩,(R (R Z1788 u3 3) u33 33),Z3009,(R Z6971 u89 89)⟩,⟨⟨Z694,Z7773,Z694,Z694⟩,Z1978,Z3467,Z7193⟩,⟨Z1124,Z2226,Z3829,(R (R Z7343 u75 75) u89 89)⟩,⟨(R u96 Z1456 96),(R u112 Z2478 112),(R (R Z6760 u55 55) u119 119),(R (R Z7449 u55 55) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),(R (R Z7512 u82 82) u89 89),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1522 32),Z2638,(R Z6818 u89 89)⟩,⟨⟨(R u9 (R u1 Z420 1) 9),(R Z7697 u89 89),(R u9 (R u1 Z420 1) 9),(R u9 (R u1 Z420 1) 9)⟩,Z1850,(R (R Z3153 u117 117) u121 121),(R (R Z7057 u75 75) u89 89)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z7831,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u112 Z2061 112),Z3566,(R (R Z7253 u55 55) u119 119)⟩,⟨(R u32 Z1209 32),Z2326,Z4921,(R Z7364 u75 75)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z7566 u82 82),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u96 Z1600 96),Z2750,(R (R Z6865 u55 55) u119 119)⟩,⟨⟨(R u9 Z515 9),(R Z7713 u89 89),(R u9 Z515 9),(R u9 Z515 9)⟩,(R (R Z1918 u97 97) u117 117),(R u112 (R u96 Z3306 96) 112),(R Z7123 u89 89)⟩,⟨Z989,(R (R (R Z2134 u73 73) u97 97) u121 121),Z3644,(R Z7299 u75 75)⟩,⟨Z1315,(R u48 Z2352 48),Z5614,(R Z7382 u75 75)⟩⟩,⟨⟨⟨(R Z299 u66 66),(R (R Z7627 u55 55) u119 119),(R Z299 u66 66),(R Z299 u66 66)⟩,(R u96 Z1658 96),Z2916,(R Z6922 u75 75)⟩,⟨⟨(R u9 Z624 9),(R (R (R Z7729 u55 55) u89 89) u119 119),(R u9 Z624 9),(R u9 Z624 9)⟩,Z1958,Z3380,(R Z7178 u75 75)⟩,⟨(R (R Z1068 u5 5) u17 17),Z2170,Z3764,(R Z7327 u75 75)⟩,⟨(R (R Z1409 u75 75) u89 89),(R u112 Z2431 112),(R Z6505 u89 89),Z7425⟩⟩,⟨⟨⟨Z351,Z7659,Z351,Z351⟩,Z1809,(R (R Z3047 u115 115) u121 121),Z6979⟩,⟨⟨Z706,Z7786,Z706,Z706⟩,Z2010,Z3493,Z7199⟩,⟨Z1131,(R Z2240 u75 75),Z3842,(R (R Z7347 u75 75) u89 89)⟩,⟨Z1479,(R u49 Z2499 49),(R (R Z6768 u75 75) u89 89),(R (R Z7464 u55 55) u119 119)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z7517 u82 82) u89 89),Z161,Z161⟩,(R u96 Z1547 96),(R Z2652 u50 50),(R Z6830 u89 89)⟩,⟨⟨(R u9 (R u1 Z426 1) 9),(R (R (R Z7701 u55 55) u89 89) u119 119),(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,Z1854,Z3189,(R Z7071 u89 89)⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z7851 u55 55) u119 119),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,(R u112 Z2070 112),Z3614,(R (R Z7268 u55 55) u119 119)⟩,⟨(R u96 Z1232 96),Z2331,Z4982,(R Z7369 u75 75)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z7580 u89 89),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u96 Z1604 96),(R Z2784 u117 117),(R Z6885 u75 75)⟩,⟨⟨Z522,(R Z7717 u89 89),Z522,Z522⟩,(R (R Z1923 u97 97) u117 117),Z3320,(R Z7127 u89 89)⟩,⟨Z993,Z2145,Z3660,(R Z7304 u75 75)⟩,⟨Z1330,(R u112 Z2377 112),(R Z6059 u89 89),(R Z7387 u75 75)⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R Z7635 u89 89),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),Z2962,(R Z6926 u75 75)⟩,⟨⟨Z653,(R (R Z7737 u55 55) u119 119),Z653,Z653⟩,Z1966,Z3390,(R Z7182 u75 75)⟩,⟨(R (R Z1094 u81 81) u117 117),Z2180,Z3771,(R Z7333 u75 75)⟩,⟨(R u32 Z1419 32),(R u112 Z2435 112),(R Z6715 u75 75),(R Z7435 u89 89)⟩⟩,⟨⟨⟨Z378,Z7673,Z378,Z378⟩,(R (R Z1817 u97 97) u115 115),Z3054,(R Z6985 u89 89)⟩,⟨⟨Z721,(R (R Z7793 u55 55) u119 119),Z721,Z721⟩,Z2021,Z3500,Z7230⟩,⟨(R Z1147 u82 82),(R u48 Z2260 48),Z3852,(R (R Z7351 u75 75) u89 89)⟩,⟨Z1486,(R u114 (R u113 Z2551 113) 114),(R Z6772 u75 75),Z7481⟩⟩⟩,⟨⟨⟨⟨Z176,(R (R Z7521 u82 82) u89 89),Z176,Z176⟩,(R u96 Z1557 96),(R u49 Z2688 49),(R Z6834 u89 89)⟩,⟨⟨(R u9 Z469 9),(R Z7705 u89 89),(R u9 Z469 9),(R u9 Z469 9)⟩,Z1869,(R Z3236 u55 55),Z7099⟩,⟨Z936,(R u9 Z2090 9),Z3620,Z7280⟩,⟨Z1255,Z2337,Z5316,(R (R (R Z7373 u55 55) u75 75) u119 119)⟩⟩,⟨⟨⟨Z247,Z7596,Z247,Z247⟩,(R u96 Z1608 96),(R u49 Z2898 49),(R Z6901 u75 75)⟩,⟨⟨Z565,(R Z7721 u89 89),Z565,Z565⟩,Z1932,Z3335,(R (R Z7154 u55 55) u119 119)⟩,⟨Z1022,Z2156,Z3668,(R (R Z7312 u75 75) u82 82)⟩,⟨Z1360,(R u112 Z2387 112),(R Z6257 u75 75),(R Z7391 u75 75)⟩⟩,⟨⟨⟨Z333,(R (R (R Z7639 u55 55) u89 89) u119 119),Z333,Z333⟩,(R (R Z1760 u66 66) u97 97),(R Z2970 u50 50),(R Z6930 u75 75)⟩,⟨⟨(R Z666 u73 73),(R (R Z7764 u55 55) u119 119),(R Z666 u73 73),(R Z666 u73 73)⟩,Z1973,Z3434,(R Z7186 u75 75)⟩,⟨Z1101,Z2209,Z3794,(R Z7337 u75 75)⟩,⟨(R u96 Z1445 96),(R u112 Z2472 112),(R Z6737 u89 89),(R (R (R Z7440 u55 55) u89 89) u119 119)⟩⟩,⟨⟨⟨Z392,(R Z7688 u89 89),Z392,Z392⟩,Z1821,Z3099,(R Z6989 u89 89)⟩,⟨⟨Z764,(R (R Z7804 u55 55) u119 119),Z764,Z764⟩,(R Z2028 u119 119),Z3506,(R Z7241 u89 89)⟩,⟨Z1175,(R u112 Z2279 112),Z3861,(R Z7355 u75 75)⟩,⟨Z1506,(R u114 (R Z2574 u82 82) 114),(R Z6776 u75 75),Z7486⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z117 65),(R Z7504 u82 82),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1517 u89 89),(R u49 Z2590 49),(R Z6800 u82 82)⟩,⟨⟨(R u9 (R u1 Z414 1) 9),(R Z7694 u89 89),(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,Z1845,Z3130,(R Z7042 u89 89)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7814 u55 55) u119 119),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u48 Z2044 48),Z3525,(R Z7246 u89 89)⟩,⟨(R Z1199 u119 119),Z2295,Z3875,(R Z7361 u75 75)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z7545 u82 82),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u32 Z1578 32),Z2742,Z6845⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R Z7710 u89 89),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,(R (R Z1896 u5 5) u33 33),(R u48 (R u32 Z3283 32) 48),(R Z7120 u89 89)⟩,⟨(R (R Z985 u81 81) u115 115),Z2110,Z3639,(R (R Z7296 u75 75) u89 89)⟩,⟨(R u9 Z1273 9),Z2345,Z5563,(R Z7378 u75 75)⟩⟩,⟨⟨⟨(R Z295 u66 66),(R (R Z7608 u55 55) u119 119),(R Z295 u66 66),(R Z295 u66 66)⟩,(R u96 Z1648 96),(R u49 Z2910 49),(R Z6919 u75 75)⟩,⟨⟨(R Z612 u75 75),(R Z7726 u89 89),(R Z612 u75 75),(R Z612 u75 75)⟩,Z1954,Z3359,(R (R Z7174 u75 75) u82 82)⟩,⟨Z1042,Z2167,Z3756,(R Z7323 u75 75)⟩,⟨Z1395,(R u112 Z2428 112),(R (R (R Z6278 u55 55) u75 75) u119 119),(R Z7396 u75 75)⟩⟩,⟨⟨⟨Z348,Z7655,Z348,Z348⟩,(R (R Z1789 u3 3) u33 33),Z3023,Z6973⟩,⟨⟨Z702,(R (R Z7778 u55 55) u119 119),Z702,Z702⟩,Z1990,Z3488,Z7194⟩,⟨Z1125,Z2227,Z3831,(R (R Z7344 u75 75) u89 89)⟩,⟨(R u96 Z1457 96),(R u112 Z2481 112),(R Z6764 u75 75),Z7451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),(R (R Z7513 u82 82) u89 89),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1530 32),Z2647,Z6820⟩,⟨⟨(R u9 (R u1 Z421 1) 9),(R Z7698 u89 89),(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,Z1851,(R (R Z3156 u117 117) u121 121),(R Z7058 u75 75)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z7838 u55 55) u119 119),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u112 Z2064 112),Z3568,Z7256⟩,⟨(R u32 Z1210 32),Z2327,Z4931,(R Z7365 u75 75)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z7574 u55 55) u119 119),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u96 Z1601 96),Z2754,(R (R Z6870 u55 55) u119 119)⟩,⟨⟨(R u9 Z516 9),(R (R (R Z7714 u55 55) u89 89) u119 119),(R u9 Z516 9),(R u9 Z516 9)⟩,(R Z1919 u97 97),(R u112 (R u96 Z3309 96) 112),(R (R (R Z7124 u55 55) u89 89) u119 119)⟩,⟨Z990,(R (R (R Z2135 u73 73) u97 97) u121 121),Z3645,(R Z7300 u75 75)⟩,⟨Z1316,(R u48 Z2361 48),(R Z5965 u75 75),(R Z7383 u75 75)⟩⟩,⟨⟨⟨Z300,(R (R Z7629 u55 55) u119 119),Z300,Z300⟩,Z1712,Z2946,(R Z6923 u75 75)⟩,⟨⟨Z634,(R Z7730 u89 89),Z634,Z634⟩,Z1959,Z3384,(R Z7179 u75 75)⟩,⟨Z1070,Z2171,Z3765,(R (R (R Z7328 u55 55) u75 75) u119 119)⟩,⟨(R (R Z1410 u75 75) u89 89),(R u112 Z2432 112),(R Z6507 u89 89),Z7429⟩⟩,⟨⟨⟨Z353,Z7661,Z353,Z353⟩,(R (R Z1812 u97 97) u115 115),(R (R Z3049 u115 115) u121 121),(R Z6982 u89 89)⟩,⟨⟨Z715,Z7789,Z715,Z715⟩,Z2014,Z3495,Z7201⟩,⟨(R Z1143 u82 82),(R u48 Z2249 48),Z3847,(R (R Z7348 u75 75) u89 89)⟩,⟨Z1483,(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R Z6769 u75 75),Z7474⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),(R (R (R (R Z7518 u55 55) u82 82) u89 89) u119 119),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R u96 Z1548 96),(R Z2679 u115 115),(R Z6831 u89 89)⟩,⟨⟨Z459,(R Z7702 u89 89),Z459,Z459⟩,Z1857,Z3206,(R (R Z7084 u82 82) u89 89)⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z7852,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,(R u112 Z2071 112),Z3615,Z7271⟩,⟨(R u96 Z1235 96),Z2332,Z5125,(R Z7370 u75 75)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z7582 u89 89),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u96 Z1605 96),(R Z2864 u55 55),(R Z6890 u89 89)⟩,⟨⟨(R u9 Z524 9),(R Z7718 u89 89),(R u9 Z524 9),(R u9 Z524 9)⟩,Z1924,Z3322,(R (R Z7133 u55 55) u119 119)⟩,⟨Z999,Z2146,Z3661,(R Z7305 u75 75)⟩,⟨(R (R Z1355 u82 82) u89 89),(R u112 Z2378 112),(R Z6189 u89 89),(R (R (R Z7388 u55 55) u75 75) u119 119)⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R Z7636 u89 89),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),Z2965,(R Z6927 u75 75)⟩,⟨⟨Z654,(R (R Z7744 u55 55) u119 119),Z654,Z654⟩,Z1969,Z3394,(R Z7183 u75 75)⟩,⟨Z1095,Z2184,Z3773,(R Z7334 u75 75)⟩,⟨(R u32 Z1420 32),(R u112 Z2437 112),Z6718,(R Z7437 u89 89)⟩⟩,⟨⟨⟨Z380,Z7679,Z380,Z380⟩,Z1818,Z3075,(R Z6986 u89 89)⟩,⟨⟨Z723,Z7795,Z723,Z723⟩,Z2025,Z3501,(R Z7238 u89 89)⟩,⟨Z1148,(R u112 Z2269 112),Z3854,(R (R Z7352 u75 75) u89 89)⟩,⟨Z1489,(R u114 (R u113 Z2553 113) 114),(R Z6773 u75 75),Z7482⟩⟩⟩,⟨⟨⟨⟨Z185,(R Z7533 u82 82),Z185,Z185⟩,(R u96 Z1559 96),(R u49 Z2698 49),(R (R (R Z6835 u55 55) u89 89) u119 119)⟩,⟨⟨Z498,(R Z7706 u89 89),Z498,Z498⟩,Z1870,(R Z3261 u119 119),(R (R Z7103 u55 55) u119 119)⟩,⟨Z941,(R u9 Z2093 9),Z3632,Z7286⟩,⟨(R u9 Z1257 9),Z2338,Z5332,(R Z7374 u75 75)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z7599,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R u32 Z1642 32),(R u49 Z2901 49),(R Z6906 u89 89)⟩,⟨⟨Z567,(R Z7722 u89 89),Z567,Z567⟩,Z1934,Z3339,(R (R Z7159 u55 55) u119 119)⟩,⟨Z1023,Z2159,Z3670,(R (R Z7313 u75 75) u82 82)⟩,⟨Z1368,(R u112 Z2389 112),(R Z6259 u75 75),(R (R (R Z7392 u55 55) u75 75) u119 119)⟩⟩,⟨⟨⟨Z336,(R Z7640 u89 89),Z336,Z336⟩,Z1765,(R Z2971 u50 50),(R Z6931 u75 75)⟩,⟨⟨(R Z667 u73 73),Z7767,(R Z667 u73 73),(R Z667 u73 73)⟩,Z1974,Z3439,(R Z7187 u75 75)⟩,⟨Z1102,Z2217,Z3799,(R Z7338 u75 75)⟩,⟨(R u96 Z1446 96),(R u112 Z2473 112),Z6738,(R Z7441 u89 89)⟩⟩,⟨⟨⟨Z403,(R Z7689 u89 89),Z403,Z403⟩,Z1822,Z3104,(R Z6990 u89 89)⟩,⟨⟨Z765,Z7805,Z765,Z765⟩,(R Z2029 u119 119),Z3517,(R Z7242 u89 89)⟩,⟨Z1185,(R u112 Z2280 112),Z3866,(R Z7357 u75 75)⟩,⟨Z1508,(R u49 Z2577 49),(R Z6778 u75 75),(R (R Z7490 u82 82) u89 89)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16061 ok16061)
