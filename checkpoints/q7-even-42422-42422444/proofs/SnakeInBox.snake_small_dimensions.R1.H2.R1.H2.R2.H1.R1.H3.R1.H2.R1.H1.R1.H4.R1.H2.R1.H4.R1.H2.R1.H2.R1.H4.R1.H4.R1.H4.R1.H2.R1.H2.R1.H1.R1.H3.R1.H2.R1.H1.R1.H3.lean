import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s20258 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 10805788698) (lf 1138823) (lf 1138823)) (node (lf 7583703087) (lf 7231889378995314442276) (lf 7583703087) (lf 7583703087)) (lf 16980353243) (lf 3342701)) (node (node (lf 96216999387271) (lf 6272523563778688778248) (lf 96216999387271) (lf 96216999387271)) (node (lf 8389107757) (lf 13556875338) (lf 8389107757) (lf 8389107757)) (lf 1695919) (lf 7527091320773662916632)) (node (node (lf 2080612379) (lf 9002776796880513089548) (lf 2080612379) (lf 2080612379)) (lf 57729259986953) (lf 1153060609606975676) (lf 9372062974519473537064)) (node (node (lf 12080971941) (lf 9932685332) (lf 12080971941) (lf 12080971941)) (lf 16174948497) (lf 3162411) (lf 1157502079175065608))) (node (node (node (lf 92919001391241) (lf 1318950) (lf 92919001391241) (lf 92919001391241)) (node (lf 64324987297813) (lf 93465736462374) (lf 64324987297813) (lf 64324987297813)) (lf 14966972575) (lf 3277175)) (node (node (lf 82209907429036952849055752) (lf 90169080578056) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8523341879) (lf 68727329169461) (lf 9371765730346996776988)) (node (node (lf 981886983818403978) (lf 666610817424326670) (lf 981886983818403978) (lf 981886983818403978)) (lf 120410416455883) (lf 2105585) (lf 7600959378354602573878)) (node (node (lf 101166882300068) (lf 93461307244566) (lf 101166882300068) (lf 101166882300068)) (lf 16443416773) (lf 3408193) (lf 141296639721484))) (node (node (node (lf 13624500363) (lf 13557309514) (lf 13624500363) (lf 13624500363)) (node (lf 11437512784544503480342) (lf 7919697958) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 2105553) (lf 6420151563962208682000)) (node (node (lf 5704491029) (lf 9127690248) (lf 5704491029) (lf 5704491029)) (lf 1548449) (lf 65428660084791) (lf 7896026205547059920926)) (node (node (lf 8117414157133615890572) (lf 78072305205262) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 121509793849541) (lf 3195149) (lf 8855337977568157040698)) (node (node (lf 26941055131685) (lf 1126007667169984534) (lf 26941055131685) (lf 26941055131685)) (lf 14564368585) (lf 3424585) (lf 141296773808142))) (node (node (node (lf 112711552868493) (lf 111061479538758) (lf 112711552868493) (lf 112711552868493)) (node (lf 11585104751533025091610) (lf 9224281857446180896810) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 8255266891) (lf 7822320286348798918672)) (node (node (lf 47830836387863) (lf 9395421196) (lf 47830836387863) (lf 47830836387863)) (lf 116561924391109) (lf 68727731871803) (lf 7896026211044618059816)) (node (node (lf 270365) (lf 9932292116) (lf 270365) (lf 270365)) (lf 14966972619) (lf 3440925) (lf 9298140910026889052236)) (node (node (lf 103915460010125) (lf 134150754304026) (lf 103915460010125) (lf 103915460010125)) (lf 16846119115) (lf 3473761) (lf 141297177165844)))) (node (node (node (node (lf 1122313) (lf 909815645750247450) (lf 1122313) (lf 1122313)) (node (lf 3288670225) (lf 111061680865316) (lf 3288670225) (lf 3288670225)) (lf 14832803997) (lf 3441009)) (node (node (lf 113811198697607) (lf 5460875831733246869512) (lf 113811198697607) (lf 113811198697607)) (node (lf 12685107357) (lf 884840) (lf 12685107357) (lf 12685107357)) (lf 13577380161131920359472) (lf 7822338305145354944536)) (node (node (lf 6107144219) (lf 111060070252556) (lf 6107144219) (lf 6107144219)) (lf 114912455598217) (lf 14093889002893577273406) (lf 8043699245025388494892)) (node (node (lf 161631833489447) (lf 134150351650836) (lf 161631833489447) (lf 161631833489447)) (lf 1786068) (lf 3326251) (lf 765700456466169864))) (node (node (node (lf 900803498022609030) (lf 141300800765990) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 101716973625493) (lf 13556596774) (lf 101716973625493) (lf 101716973625493)) (lf 1827037) (lf 3473785)) (node (node (lf 114908697043081) (lf 882780298319020040) (lf 114908697043081) (lf 114908697043081)) (lf 17114325179) (lf 13724936101522781667380) (lf 7600977378459460927516)) (node (node (lf 85837127663781805736280084) (lf 9529638926) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 119860459298954) (lf 3318163) (lf 9371846809433940754486)) (node (node (lf 1342104577880981547) (lf 137447141064726) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 9003002018649834291348) (lf 3178821) (lf 882794047046451212))) (node (node (node (lf 42333143965709) (lf 2105448) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825655849) (lf 111062083518506) (lf 3825655849) (lf 3825655849)) (lf 23757471850) (lf 7600761199080276983824)) (node (node (lf 99516339658901) (lf 882780300735184904) (lf 99516339658901) (lf 99516339658901)) (lf 2105529) (lf 13798732086116386258998) (lf 9371783745845017919518)) (node (node (lf 52228882915343) (lf 107761669537806) (lf 52228882915343) (lf 52228882915343)) (lf 121509793800333) (lf 3211535) (lf 9372026955618059157562)) (node (node (lf 59926403964965) (lf 765696601867206682) (lf 59926403964965) (lf 59926403964965)) (lf 1794139) (lf 3195211) (lf 10805690382))) (node (node (node (lf 918828891648401546) (lf 141304022384710) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 855787295844155546) (lf 13154189380) (lf 855787295844155546) (lf 855787295844155546)) (lf 68726792478765) (lf 9150548910053085855760)) (node (node (lf 47832447049751) (lf 90169349013516) (lf 47832447049751) (lf 47832447049751)) (lf 14228750533) (lf 114248139087094465260372026) (lf 7379535391378320605224)) (node (node (lf 1319069) (lf 7231817312605183361044) (lf 1319069) (lf 1319069)) (lf 5436465169) (lf 3522847) (lf 8855419053356566134862)) (node (node (lf 846773498580074636) (lf 9224254827052323602458) (lf 846773498580074636) (lf 846773498580074636)) (lf 9224371956933029609626) (lf 3162467) (lf 141298250317846)))) (node (node (node (node (lf 1188989886728896521) (lf 1157559254988521498) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11879702697) (lf 11006820388) (lf 11879702697) (lf 11879702697)) (lf 6376087583) (lf 3539313)) (node (node (lf 7600842271574581174410) (lf 9002650693891923230728) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 16980091061) (lf 16375513196) (lf 16980091061) (lf 16980091061)) (lf 8255348851) (lf 6420178592157042720796)) (node (node (lf 50031738740763) (lf 9396207628) (lf 50031738740763) (lf 50031738740763)) (lf 972891882211803272) (lf 2105473) (lf 9372080991117006307372)) (node (node (lf 22542605918217) (lf 1125981278891212820) (lf 22542605918217) (lf 22542605918217)) (lf 12544308438262711230484) (lf 3391797) (lf 141296371859464))) (node (node (node (lf 10403029131) (lf 17248370730) (lf 10403029131) (lf 10403029131)) (node (lf 134702322458773) (lf 966694) (lf 134702322458773) (lf 134702322458773)) (lf 1826977) (lf 3244411)) (node (node (lf 188437) (lf 93467615510536) (lf 188437) (lf 188437)) (lf 96718788214909369626001440) (lf 1135043461982617780) (lf 9371927859933582409756)) (node (node (lf 121506572230805) (lf 84671925010446) (lf 121506572230805) (lf 121506572230805)) (lf 59928551710789) (lf 3482023) (lf 9150512902146787754038)) (node (node (lf 102816082665643) (lf 573462) (lf 102816082665643) (lf 102816082665643)) (lf 8120901719) (lf 3293509) (lf 1157536164304470028))) (node (node (node (lf 1207006483456327693) (lf 17248977012) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 8120639513) (lf 11409473578) (lf 8120639513) (lf 8120639513)) (lf 66527500509225) (lf 7526983229984559317008)) (node (node (lf 98966516727957) (lf 9224281838754483224584) (lf 98966516727957) (lf 98966516727957)) (lf 9445588753034933305504) (lf 66528440295481) (lf 9371864810638310735902)) (node (node (lf 86441664369572614550798358) (lf 9530343438) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 990906280989720716) (lf 3440913) (lf 9150512912042392404040)) (node (node (lf 90671650296583557193433100) (lf 1125984577425555482) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 12765696389844770185242) (lf 3490125) (lf 1157536164438687758))) (node (node (node (lf 25840603766799) (lf 141300801126474) (lf 25840603766799) (lf 25840603766799)) (node (lf 1126003273486385306) (lf 137452107808836) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 62129722466349) (lf 9297861658262689251352)) (node (node (lf 84628054252200188107210760) (lf 9395552268) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 179226167279687) (lf 139654890217658) (lf 7600959370658021179432)) (node (node (lf 29140078370853) (lf 90169885884436) (lf 29140078370853) (lf 29140078370853)) (lf 5436416017) (lf 3326245) (lf 9372026969911710318676)) (node (node (lf 25841409253391) (lf 1098962979259252762) (lf 25841409253391) (lf 25841409253391)) (lf 6241869853) (lf 3309923) (lf 10805100566)))) (node (node (node (node (lf 110510650499207) (lf 1125990077601628196) (lf 110510650499207) (lf 110510650499207)) (node (lf 16174686377) (lf 11408850982) (lf 16174686377) (lf 16174686377)) (lf 14967070879) (lf 3277173)) (node (node (lf 9346855575561) (lf 9126985736) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228341815) (lf 137455329034356) (lf 4228341815) (lf 4228341815)) (lf 66528306159669) (lf 8043492070646436053020)) (node (node (lf 120409073901723) (lf 1098955282677547020) (lf 120409073901723) (lf 120409073901723)) (lf 1486237360290627659) (lf 1056881) (lf 9371864822732938641460)) (node (node (lf 89464347790445215167578120) (lf 765702099425329174) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 14564368533) (lf 3309881) (lf 1157506477490077708))) (node (node (node (lf 11476787339) (lf 93469293772842) (lf 11476787339) (lf 11476787339)) (node (lf 31339772698647) (lf 6979895334) (lf 31339772698647) (lf 31339772698647)) (lf 1810593) (lf 3506557)) (node (node (lf 1220629) (lf 107761266884616) (lf 1220629) (lf 1220629)) (lf 1564833) (lf 66528440377399) (lf 7527046288075924013086)) (node (node (lf 6936696433977169445004) (lf 738668411193950222) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 59928551661581) (lf 3211529) (lf 9150666024534118629430)) (node (node (lf 95669055742090) (lf 16375513110) (lf 95669055742090) (lf 95669055742090)) (lf 14564384981) (lf 3227975) (lf 1157559254048997388))) (node (node (node (lf 95118293049483) (lf 17249026170) (lf 95118293049483) (lf 95118293049483)) (node (lf 12416524441) (lf 9224254835848416624682) (lf 12416524441) (lf 12416524441)) (lf 1621361843598065704) (lf 7379517363785671557136)) (node (node (lf 2080579607) (lf 7231763265011608305676) (lf 2080579607) (lf 2080579607)) (lf 178125984563269) (lf 140754200232120) (lf 9372080983420424912926)) (node (node (lf 999903581619609754) (lf 882783599270068238) (lf 999903581619609754) (lf 999903581619609754)) (lf 52232104534087) (lf 3408153) (lf 9372081006510169096264)) (node (node (lf 103915460059301) (lf 10335338522) (lf 103915460059301) (lf 103915460059301)) (lf 14967070923) (lf 3539291) (lf 1157559254183215118))) (node (node (node (lf 1216014783430656015) (lf 141303619682412) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 4094074925) (lf 16375513158) (lf 4094074925) (lf 4094074925)) (lf 13429734148749316948012) (lf 7379454317788934766616)) (node (node (lf 972878685320454292) (lf 93467883945996) (lf 972878685320454292) (lf 972878685320454292)) (lf 48933166964805) (lf 68727732084845) (lf 9150512894450206359592)) (node (node (lf 160532187676709) (lf 81370840088596) (lf 160532187676709) (lf 160532187676709)) (lf 14027432137) (lf 3309863) (lf 9372063014101892137072)) (node (node (lf 12819226795) (lf 11006165028) (lf 12819226795) (lf 12819226795)) (lf 6241755165) (lf 3309929) (lf 141303619682326))))) (node (node (node (node (node (lf 1130630) (lf 17248239642) (lf 1130630) (lf 1130630)) (node (lf 3288703017) (lf 765702101304426532) (lf 3288703017) (lf 3288703017)) (lf 14832853149) (lf 3285391)) (node (node (lf 113809185431687) (lf 76974940848136) (lf 113809185431687) (lf 113809185431687)) (node (lf 8389107741) (lf 134153975529546) (lf 8389107741) (lf 8389107741)) (lf 139654084542638) (lf 7600878297068635340824)) (node (node (lf 32437673631771) (lf 9224137725765430362124) (lf 32437673631771) (lf 32437673631771)) (lf 48933166948361) (lf 1153060609606779068) (lf 9372080988917983051816)) (node (node (lf 12081004709) (lf 111060607123476) (lf 12081004709) (lf 12081004709)) (lf 14698602709) (lf 3195179) (lf 1157506477221642248))) (node (node (node (lf 110512261177481) (lf 2105382) (lf 110512261177481) (lf 110512261177481)) (node (lf 11363716799950966136868) (lf 93466407551014) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 17114587295) (lf 3408249)) (node (node (lf 79724190736521) (lf 738665110377365512) (lf 79724190736521) (lf 79724190736521)) (lf 12819325111) (lf 13724936103172250681428) (lf 8043618171436002656284)) (node (node (lf 981886983952621706) (lf 9224038647673139658766) (lf 981886983952621706) (lf 981886983952621706)) (lf 119860593524939) (lf 3187075) (lf 7896107283534492270646)) (node (node (lf 101166882300040) (lf 311318) (lf 101166882300040) (lf 101166882300040)) (lf 14295802005) (lf 3473729) (lf 9395511308))) (node (node (node (lf 7453250302387237781643) (lf 17248632906) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12752191671) (lf 137447141638182) (lf 12752191671) (lf 12752191671)) (lf 1712289) (lf 7526956208386795044880)) (node (node (lf 5704687637) (lf 134149546344456) (lf 5704687637) (lf 5704687637)) (lf 2105533) (lf 69826975031351) (lf 9150404802561591132190)) (node (node (lf 1302559) (lf 1098956382188912654) (lf 1302559) (lf 1302559)) (lf 112713566560397) (lf 3244301) (lf 7600977394952135344186)) (node (node (lf 59926672416811) (lf 137447141326870) (lf 59926672416811) (lf 59926672416811)) (lf 14564368537) (lf 3457353) (lf 1157509776159227918))) (node (node (node (lf 112711552966797) (lf 17247830086) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015911211163) (lf 1125993373519151146) (lf 105015911211163) (lf 105015911211163)) (lf 8255266859) (lf 9150485859658302554128)) (node (node (lf 47832447000599) (lf 76972793446412) (lf 47832447000599) (lf 47832447000599)) (lf 116561924391109) (lf 69827243499579) (lf 8855256902879259574312)) (node (node (lf 270361) (lf 882786895388655636) (lf 270361) (lf 270361)) (lf 13893197967) (lf 3473693) (lf 9372026965513663807564)) (node (node (lf 6936768500368374268044) (lf 10335731738) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14698504347) (lf 3490145) (lf 1157559254585868308)))) (node (node (node (node (lf 22541666230281) (lf 1157536165243994138) (lf 22541666230281) (lf 22541666230281)) (node (lf 7583703081) (lf 11006705700) (lf 7583703081) (lf 7583703081)) (lf 14832738461) (lf 3457393)) (node (node (lf 6420178585566483398790) (lf 639585916427550728) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16980091067) (lf 16375513192) (lf 16980091067) (lf 16980091067)) (lf 111225898279994892218925104) (lf 9371864807339775852568)) (node (node (lf 50031738724379) (lf 9396092940) (lf 50031738724379) (lf 50031738724379)) (lf 119310502109321) (lf 17114816735) (lf 9371864818334892130348)) (node (node (lf 161631833538599) (lf 9933078548) (lf 161631833538599) (lf 161631833538599)) (lf 1786070) (lf 3391789) (lf 10805641224))) (node (node (node (lf 900812294652502150) (lf 11408850977) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 134702591025317) (lf 852006) (lf 134702591025317) (lf 134702591025317)) (lf 1827033) (lf 3506553)) (node (node (lf 7674638256168252850316) (lf 74771488620552) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819226783) (lf 139104664330421) (lf 7822338307344378200092)) (node (node (lf 85837127663781805736280076) (lf 882783596853772302) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 119860593516682) (lf 3350935) (lf 9371864823832450269238)) (node (node (lf 1342130966160048171) (lf 11408850966) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 1761367) (lf 3195205) (lf 1157532865769537548))) (node (node (node (lf 42334217707533) (lf 1319020) (lf 42334217707533) (lf 42334217707533)) (node (lf 8120639543) (lf 11409358890) (lf 8120639543) (lf 8120639543)) (lf 66528037642313) (lf 8043483056850111528976)) (node (node (lf 117108525703317) (lf 882780301003620360) (lf 117108525703317) (lf 117108525703317)) (lf 1450145) (lf 2039929) (lf 9150485867354883948574)) (node (node (lf 34636696838159) (lf 9530032142) (lf 34636696838159) (lf 34636696838159)) (lf 990906280989769924) (lf 3244303) (lf 9372062984415078187066)) (node (node (lf 59927477723179) (lf 10335076378) (lf 59927477723179) (lf 59927477723179)) (lf 67626206978123) (lf 3244363) (lf 17248141326))) (node (node (node (lf 918828892453707914) (lf 141300801011786) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1126004373065261226) (lf 13154222148) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 59930564993069) (lf 9372026932528314974224)) (node (node (lf 1253401) (lf 738667311682322444) (lf 1253401) (lf 1253401)) (lf 1468220762757857351) (lf 140204713140443) (lf 8855274917277769089064)) (node (node (lf 1319065) (lf 693635713723482132) (lf 1319065) (lf 1319065)) (lf 7583965261) (lf 3178789) (lf 9298140911126400680014)) (node (node (lf 1433647) (lf 1125984577425817626) (lf 1433647) (lf 1433647)) (lf 6241869909) (lf 3195235) (lf 93469293232150)))) (node (node (node (node (lf 1188989886728962057) (lf 1157562553523453978) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11879686313) (lf 137449960325156) (lf 11879686313) (lf 11879686313)) (lf 14967070935) (lf 3391859)) (node (node (lf 7600842271574581174406) (lf 81372987424776) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12684992669) (lf 966764) (lf 12684992669) (lf 12684992669)) (lf 8255365235) (lf 6862900449926877265948)) (node (node (lf 6107389979) (lf 137448349712396) (lf 6107389979) (lf 6107389979)) (lf 1663051) (lf 1056895) (lf 9372026949020989390894)) (node (node (lf 57727112241189) (lf 84664945688598) (lf 57727112241189) (lf 57727112241189)) (lf 102762974726248130400518164) (lf 3424565) (lf 1098953083653988360))) (node (node (node (lf 11476770955) (lf 93469293461546) (lf 11476770955) (lf 11476770955)) (node (lf 1098981675520925860) (lf 16778215462) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 1810649) (lf 3391869)) (node (node (lf 221205) (lf 765686708141637640) (lf 221205) (lf 221205)) (lf 1564861) (lf 136355885252788) (lf 9372026939125384740892)) (node (node (lf 121506572230797) (lf 7231817309306648477710) (lf 121506572230797) (lf 121506572230797)) (lf 42336231399437) (lf 3514795) (lf 9371900852629469298742)) (node (node (lf 96218878664843) (lf 13556596758) (lf 96218878664843) (lf 96218878664843)) (lf 8120901717) (lf 3342661) (lf 141296640262156))) (node (node (node (lf 1207006484530069517) (lf 1319030) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 94300641405253634983526424) (lf 137450362978346) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 1621361844068098120) (lf 7600770206279531741200)) (node (node (lf 116558702772373) (lf 639588115450806284) (lf 116558702772373) (lf 116558702772373)) (lf 1613893) (lf 113643749955258445950943320) (lf 9150548917749667250206)) (node (node (lf 105014032031887) (lf 134149948997646) (lf 105014032031887) (lf 105014032031887)) (lf 1695823) (lf 3457297) (lf 9298239987019668127816)) (node (node (lf 90673421238059478307602444) (lf 93468823470106) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 14832853195) (lf 3391829) (lf 141296774479886))) (node (node (node (lf 43432789811215) (lf 1157562556744679498) (lf 43432789811215) (lf 43432789811215)) (node (lf 1126004372998013082) (lf 13556596806) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 68726792233005) (lf 6420178589958019465240)) (node (node (lf 84628054252200188107194376) (lf 882782497342275596) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 179226167328839) (lf 138555311210682) (lf 9371846801737359360040)) (node (node (lf 1315079681447624741) (lf 738671709728833556) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 7583965201) (lf 3162407) (lf 9372026971011221946454)) (node (node (lf 34637770711055) (lf 84670315069466) (lf 34637770711055) (lf 34637770711055)) (lf 8389369941) (lf 3342691) (lf 111061479538710)))) (node (node (node (node (lf 92919001325703) (lf 1157562554194542628) (lf 92919001325703) (lf 92919001325703)) (node (lf 16174686353) (lf 882798990016725030) (lf 16174686353) (lf 16174686353)) (lf 14967038159) (lf 3342709)) (node (node (lf 26939175837705) (lf 74771488489480) (lf 26939175837705) (lf 26939175837705)) (node (lf 4228341807) (lf 16778215542) (lf 4228341807) (lf 4228341807)) (lf 68727597867093) (lf 9371657643955939688476)) (node (node (lf 837756402579759242) (lf 666610812726706190) (lf 837756402579759242) (lf 837756402579759242)) (lf 1486246156383649867) (lf 2105599) (lf 9372026952319524274228)) (node (node (lf 89464347826477860678565896) (lf 11006148630) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 14832804037) (lf 3522875) (lf 141296639590412))) (node (node (node (lf 13624270987) (lf 13154656324) (lf 13624270987) (lf 13624270987)) (node (lf 65424767508519) (lf 134148203790374) (lf 65424767508519) (lf 65424767508519)) (lf 1777873) (lf 3539325)) (node (node (lf 1946361877) (lf 9127378952) (lf 1946361877) (lf 1946361877)) (lf 2105535) (lf 69827109511255) (lf 7600842271570151194654)) (node (node (lf 8117288054694580748428) (lf 9002749776382260445198) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 100344827939109294114897932) (lf 3293449) (lf 9372026953419035902006)) (node (node (lf 102266125508746) (lf 966678) (lf 102266125508746) (lf 102266125508746)) (lf 14564384969) (lf 3260743) (lf 141296640376844))) (node (node (node (lf 112710479093899) (lf 141300398358596) (lf 112710479093899) (lf 112710479093899)) (node (lf 16711622825) (lf 1125993373518839850) (lf 16711622825) (lf 16711622825)) (lf 8255283307) (lf 7896026197850478526480)) (node (node (lf 3691192343) (lf 81373255860236) (lf 3691192343) (lf 3691192343)) (lf 178126521434181) (lf 2056315) (lf 6862963506918730334248)) (node (node (lf 8191210140627843104910) (lf 78072305467406) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 43435743043599) (lf 3424537) (lf 8043708269816829296716)) (node (node (lf 95119232770189) (lf 111061009776666) (lf 95119232770189) (lf 95119232770189)) (lf 16846151899) (lf 3318163) (lf 1157562552718147598))) (node (node (node (lf 1216014783430770703) (lf 141304022384748) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 4094074909) (lf 966726) (lf 4094074909) (lf 4094074909)) (lf 13429788191944845393964) (lf 7527046284777389129752)) (node (node (lf 972878685320454280) (lf 7231889365801174908940) (lf 972878685320454280) (lf 972878685320454280)) (lf 57729259987013) (lf 114852675792889672658288700) (lf 9298239969427482083368)) (node (node (lf 99517413531813) (lf 93468420816916) (lf 99517413531813) (lf 99517413531813)) (lf 16174948557) (lf 3326247) (lf 9372081028500401651824)) (node (node (lf 11745452175) (lf 90166933110820) (lf 11745452175) (lf 11745452175)) (lf 8389369885) (lf 3178861) (lf 738678859909857306))))) (node (node (node (node (node (lf 9597689991) (lf 88521021374490) (lf 9597689991) (lf 9597689991)) (node (lf 3288702993) (lf 107763145932836) (lf 3288702993) (lf 3288702993)) (lf 14832804045) (lf 3375473)) (node (node (lf 96217938911367) (lf 630578721870413832) (lf 96217938911367) (lf 96217938911367)) (node (lf 12685107381) (lf 13556957258) (lf 12685107381) (lf 12685107381)) (lf 1974385) (lf 7896026202248525037592)) (node (node (lf 50029859676187) (lf 107761535320076) (lf 50029859676187) (lf 50029859676187)) (lf 57729259970569) (lf 1153060609204125884) (lf 9371765739143089799212)) (node (node (lf 30239724216359) (lf 9932963860) (lf 30239724216359) (lf 30239724216359)) (lf 14631485652) (lf 3244331) (lf 88519813021704))) (node (node (node (lf 110512261243017) (lf 10805100582) (lf 110512261243017) (lf 110512261243017)) (node (lf 11363716799950966136852) (lf 13153894438) (lf 11363716799950966136852) (lf 11363716799950966136852)) (lf 729169) (lf 3424633)) (node (node (lf 97316511015053) (lf 765686706262556680) (lf 97316511015053) (lf 97316511015053)) (lf 12819325103) (lf 13724936103172250681396) (lf 9371783744745506291740)) (node (node (lf 1286173) (lf 738668406630432782) (lf 1286173) (lf 1286173)) (lf 981897982156300426) (lf 3219847) (lf 8855337975369133785142)) (node (node (lf 828759099802157192) (lf 4697931798) (lf 828759099802157192) (lf 828759099802157192)) (lf 16443416725) (lf 3522881) (lf 10805673996))) (node (node (node (lf 1155085) (lf 852001) (lf 1155085) (lf 1155085)) (node (lf 12752191671) (lf 107763548586026) (lf 12752191671) (lf 12752191671)) (lf 9445732885817342951584) (lf 7600743184681767469072)) (node (node (lf 29139004497941) (lf 9127772168) (lf 29139004497941) (lf 29139004497941)) (lf 1515697) (lf 13798732086666477846614) (lf 9371765731446508404766)) (node (node (lf 17044242358287) (lf 93468018163726) (lf 17044242358287) (lf 17044242358287)) (lf 121509793849485) (lf 3293453) (lf 9371927876426256826426)) (node (node (lf 33538124898341) (lf 90170288537626) (lf 33538124898341) (lf 33538124898341)) (lf 16711885001) (lf 3539273) (lf 738678859104550926))) (node (node (node (lf 774704907479523466) (lf 17247862854) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 138001528610987) (lf 13153910852) (lf 138001528610987) (lf 138001528610987)) (lf 7181262891) (lf 8043699229632225706000)) (node (node (lf 3691241495) (lf 84671790792716) (lf 3691241495) (lf 3691241495)) (lf 13691846853) (lf 114248139091603013227069530) (lf 9150404808059149271080)) (node (node (lf 270353) (lf 693635709025861652) (lf 270353) (lf 270353)) (lf 999913480378728590) (lf 3490077) (lf 9372062994310682837068)) (node (node (lf 846773498580123812) (lf 137449289236506) (lf 846773498580123812) (lf 846773498580123812)) (lf 16846119067) (lf 3514795) (lf 141297177247764)))) (node (node (node (node (lf 40133852274697) (lf 141297579786266) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703057) (lf 11006738468) (lf 7583703057) (lf 7583703057)) (lf 16980353181) (lf 3482023)) (node (node (lf 7600770206283894702214) (lf 6272532570977943535624) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12685058221) (lf 966760) (lf 12685058221) (lf 12685058221)) (lf 140753663295664) (lf 9372026936926361485336)) (node (node (lf 3959676955) (lf 9396125708) (lf 3959676955) (lf 3959676955)) (lf 118761216090308) (lf 17114816703) (lf 8043708252224643252268)) (node (node (lf 1384489) (lf 137448886583316) (lf 1384489) (lf 1384489)) (lf 1744981) (lf 3506477) (lf 88519813693448))) (node (node (node (lf 900812294652559497) (lf 11409825834) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 103915996881045) (lf 884774) (lf 103915996881045) (lf 103915996881045)) (lf 1827025) (lf 3187075)) (node (node (lf 7674638256168252850312) (lf 74773770321928) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 17114325167) (lf 138555110105300) (lf 9371864809538799108124)) (node (node (lf 85837127663781805736230924) (lf 78072305074190) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1679437) (lf 3416479) (lf 7896134305132256542774)) (node (node (lf 1342130966965354539) (lf 909820588183601174) (lf 1342130966965354539) (lf 1342130966965354539)) (lf 65426780905495) (lf 3227973) (lf 88520081850380))) (node (node (node (lf 42334217805837) (lf 2105452) (lf 42334217805837) (lf 42334217805837)) (node (lf 8120639541) (lf 11409391658) (lf 8120639541) (lf 8120639541)) (lf 66528037642281) (lf 6346391609265000529936)) (node (node (lf 117110136316053) (lf 74773770584072) (lf 117110136316053) (lf 117110136316053)) (lf 2105521) (lf 66528440393833) (lf 7600977379558972555294)) (node (node (lf 52228882882575) (lf 111060204470286) (lf 52228882882575) (lf 52228882882575)) (lf 8117504253868195217548) (lf 3293455) (lf 9371864833728054919240)) (node (node (lf 59926403964941) (lf 84669643407386) (lf 59926403964941) (lf 59926403964941)) (lf 67626341195851) (lf 3293515) (lf 88520216068110))) (node (node (node (lf 918828892453732493) (lf 141300801044554) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1126004373065261210) (lf 134153572876356) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 68727060930637) (lf 9372080975723843518480)) (node (node (lf 13745439023113) (lf 738667311950757900) (lf 13745439023113) (lf 13745439023113)) (lf 1468220762757857351) (lf 140204578660539) (lf 9150422822457658785832)) (node (node (lf 1319057) (lf 9224065672569438814228) (lf 1319057) (lf 1319057)) (lf 5436448785) (lf 3195173) (lf 9150666037728258162766)) (node (node (lf 26941189349415) (lf 84669643948058) (lf 26941189349415) (lf 26941189349415)) (lf 6241869901) (lf 3228003) (lf 1318934)))) (node (node (node (node (lf 84122371432583) (lf 1157536165915082788) (lf 84122371432583) (lf 84122371432583)) (node (lf 11879686289) (lf 909817289648947236) (lf 11879686289) (lf 11879686289)) (lf 14967070927) (lf 3473779)) (node (node (lf 7600842271574514024582) (lf 738665108095549448) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16980091053) (lf 16778215532) (lf 16980091053) (lf 16980091053)) (lf 1666398940256174195) (lf 7526983236581629083676)) (node (node (lf 102815008792731) (lf 882782499758440460) (lf 102815008792731) (lf 102815008792731)) (lf 50033081294923) (lf 1056893) (lf 9371765743541136310324)) (node (node (lf 57727112241161) (lf 10334978070) (lf 57727112241161) (lf 57727112241161)) (lf 14564368581) (lf 3473717) (lf 1157559253780561928))) (node (node (node (lf 13624254603) (lf 93467145977898) (lf 13624254603) (lf 13624254603)) (node (lf 1098981675520925844) (lf 107756837699622) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 1810641) (lf 3416479)) (node (node (lf 221207) (lf 7453250292487068925960) (lf 221207) (lf 221207)) (lf 1564857) (lf 138554908508340) (lf 9372080982320913285148)) (node (node (lf 103914386137229) (lf 90169483231246) (lf 103914386137229) (lf 103914386137229)) (lf 59929625469003) (lf 3547567) (lf 8855401025763917086774)) (node (node (lf 102816082649227) (lf 851990) (lf 102816082649227) (lf 102816082649227)) (lf 8120901705) (lf 3162439) (lf 141296640294924))) (node (node (node (lf 1207006484530167821) (lf 2105462) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12416622761) (lf 7453367404769078444074) (lf 12416622761) (lf 12416622761)) (lf 1621361844068098088) (lf 8043555114444149587984)) (node (node (lf 116560313385109) (lf 6272532573176966791180) (lf 116560313385109) (lf 116560313385109)) (lf 46734412161093) (lf 113643749955258445950812216) (lf 9371927861033094037534)) (node (node (lf 122606218076303) (lf 9530425358) (lf 122606218076303) (lf 122606218076303)) (lf 44535523139655) (lf 3490065) (lf 9372026963314640552008)) (node (node (lf 97318390292645) (lf 765696606027989018) (lf 97318390292645) (lf 97318390292645)) (lf 16846135515) (lf 3424597) (lf 141296774512654))) (node (node (node (lf 43433863553039) (lf 17247862888) (lf 43433863553039) (lf 43433863553039)) (node (lf 4094124061) (lf 852038) (lf 4094124061) (lf 4094124061)) (lf 13429788193594314408012) (lf 7526983234382605828120)) (node (node (lf 101715094446217) (lf 76972793577484) (lf 101715094446217) (lf 101715094446217)) (lf 1646665) (lf 139654822838458) (lf 9371864816135868874792)) (node (node (lf 160531650773029) (lf 9932423188) (lf 160531650773029) (lf 160531650773029)) (lf 14027448525) (lf 3211559) (lf 9372026973210245202010)) (node (node (lf 11142112670088899641358) (lf 9224470999834437779482) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 6241820701) (lf 3178857) (lf 17247830038)))) (node (node (node (node (lf 110511187370119) (lf 93469293232166) (lf 110511187370119) (lf 110511187370119)) (node (lf 1482805) (lf 909820588183601190) (lf 1482805) (lf 1482805)) (lf 17114587351) (lf 3211639)) (node (node (lf 82209907429036952849072140) (lf 74773770190856) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4228341791) (lf 1126010965705195594) (lf 4228341791) (lf 4228341791)) (lf 68727597867061) (lf 7600842270470639566876)) (node (node (lf 981871590655615114) (lf 81373390077966) (lf 981871590655615114) (lf 981871590655615114)) (lf 1486246157188956235) (lf 2105597) (lf 7896044233139708969014)) (node (node (lf 97318121808009) (lf 90164651393046) (lf 97318121808009) (lf 97318121808009)) (lf 16443482325) (lf 3350935) (lf 725164211797442572))) (node (node (node (lf 11476885643) (lf 1318982) (lf 11476885643) (lf 11476885643)) (node (lf 65425170161703) (lf 111057922768934) (lf 65425170161703) (lf 65425170161703)) (lf 2105561) (lf 3383707)) (node (node (lf 3556974613) (lf 111059801817096) (lf 3556974613) (lf 3556974613)) (lf 1548473) (lf 69827109511223) (lf 7527091324072197799966)) (node (node (lf 8117414157133615939732) (lf 9529769998) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 114912724082885) (lf 3326217) (lf 9372062982216054931510)) (node (node (lf 102266259726474) (lf 16778215446) (lf 102266259726474) (lf 102266259726474)) (lf 16711885015) (lf 3293511) (lf 1157562552583929868))) (node (node (node (lf 112711552835723) (lf 141300398391364) (lf 112711552835723) (lf 112711552835723)) (node (lf 1531963) (lf 909820590197129258) (lf 1531963) (lf 1531963)) (lf 7315742795) (lf 9150404794865009737744)) (node (node (lf 5838675991) (lf 666609717912698892) (lf 5838675991) (lf 5838675991)) (lf 178126521466949) (lf 69827377979451) (lf 9297933724652820332584)) (node (node (lf 999903581619609742) (lf 1098956382189174798) (lf 999903581619609742) (lf 999903581619609742)) (lf 14027448523) (lf 3490073) (lf 9371900864724097204300)) (node (node (lf 103915460059277) (lf 10335617050) (lf 103915460059277) (lf 103915460059277)) (lf 14967070875) (lf 3408225) (lf 10805739540))) (node (node (node (lf 87420906365067) (lf 5460866824533992112136) (lf 87420906365067) (lf 87420906365067)) (node (lf 8389107765) (lf 16778215494) (lf 8389107765) (lf 8389107765)) (lf 2089167) (lf 7600842268271616311320)) (node (node (lf 7969822190145161560200) (lf 765688907164893196) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 40136939708425) (lf 114852675792886373586534460) (lf 9372026945722454507560)) (node (node (lf 98967590600869) (lf 7453250299084138692628) (lf 98967590600869) (lf 98967590600869)) (lf 14027432081) (lf 3457321) (lf 9372081032898448162936)) (node (node (lf 855780697969082510) (lf 90167201546276) (lf 855780697969082510) (lf 855780697969082510)) (lf 14832853205) (lf 3244397) (lf 1157515274522755098))))) (node (node (node (node (node (lf 9530572935) (lf 141297579507738) (lf 9530572935) (lf 9530572935)) (node (lf 7583703085) (lf 11006427172) (lf 7583703085) (lf 7583703085)) (lf 16980353237) (lf 3408241)) (node (node (lf 113810124955783) (lf 9002641686692668473352) (lf 113810124955783) (lf 113810124955783)) (node (lf 12685107373) (lf 137452510462026) (lf 12685107373) (lf 12685107373)) (lf 13577380161132188794928) (lf 9371765728147973521432)) (node (node (lf 3959660571) (lf 9395814412) (lf 3959660571) (lf 3959660571)) (lf 99135754527527676485861384) (lf 2089087) (lf 7600977387255553949740)) (node (node (lf 161631296618535) (lf 9932996628) (lf 161631296618535) (lf 161631296618535)) (lf 1753300) (lf 3309867) (lf 74769341095944))) (node (node (node (lf 756688309946753158) (lf 111061479538726) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 93091568025198314593222676) (lf 573478) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 106390194915959185433296928) (lf 3449251)) (node (node (lf 114908697059469) (lf 9127116808) (lf 114908697059469) (lf 114908697059469)) (lf 12819325087) (lf 13724918087124272185396) (lf 7822320292945868685340)) (node (node (lf 15944730714125) (lf 78067875889166) (lf 15944730714125) (lf 15944730714125)) (lf 113263389532298) (lf 3252619) (lf 9150485880549023481910)) (node (node (lf 1400875) (lf 7248068630) (lf 1400875) (lf 1400875)) (lf 134704470204565) (lf 3547567) (lf 9396297740))) (node (node (node (lf 24740957921293) (lf 1319016) (lf 24740957921293) (lf 24740957921293)) (node (lf 12752191671) (lf 11409080362) (lf 12752191671) (lf 12752191671)) (lf 942187) (lf 5829873768000938803216)) (node (node (lf 46731190542357) (lf 137448081276936) (lf 46731190542357) (lf 46731190542357)) (lf 1515681) (lf 13798705064518622036022) (lf 8043618172535514284062)) (node (node (lf 34636696870927) (lf 765690006676520974) (lf 34636696870927) (lf 34636696870927)) (lf 114912724033677) (lf 3326221) (lf 9150666026733141884986)) (node (node (lf 24741897609229) (lf 738675005982015514) (lf 24741897609229) (lf 24741897609229)) (lf 14564270233) (lf 3162443) (lf 765700456868823054))) (node (node (node (lf 918820095555379338) (lf 17247944774) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 138001260044443) (lf 111063828348996) (lf 138001260044443) (lf 138001260044443)) (lf 68726792478797) (lf 9371864802941729341456)) (node (node (lf 5838921751) (lf 6272631652368769122316) (lf 5838921751) (lf 5838921751)) (lf 14228717765) (lf 114248065300118170422165562) (lf 9371765736944066543656)) (node (node (lf 1319071) (lf 84672327663636) (lf 1319071) (lf 1319071)) (lf 7583965263) (lf 3522845) (lf 9372081008709192351820)) (node (node (lf 846773498580123788) (lf 882790196608270362) (lf 846773498580123788) (lf 846773498580123788)) (lf 138003407790235) (lf 3539297) (lf 90170758299670)))) (node (node (node (node (lf 40134926082057) (lf 141297579819034) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702701) (lf 134151425392676) (lf 11879702701) (lf 11879702701)) (lf 6376087631) (lf 3506545)) (node (node (lf 7600842263877932630150) (lf 78074452492296) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12685058205) (lf 16778215528) (lf 12685058205) (lf 12685058205)) (lf 7986913395) (lf 6346391615862070296604)) (node (node (lf 6107160603) (lf 134149814779916) (lf 6107160603) (lf 6107160603)) (lf 118761216090248) (lf 1153061709118423230) (lf 9372026947921477763116)) (node (node (lf 26940786663461) (lf 81371109064724) (lf 26940786663461) (lf 26940786663461)) (lf 64327135043605) (lf 3359023) (lf 141296371826696))) (node (node (node (lf 9597722763) (lf 11409563690) (lf 9597722763) (lf 9597722763)) (node (lf 134702859460773) (lf 16375513126) (lf 134702859460773) (lf 134702859460773)) (lf 2105567) (lf 3219847)) (node (node (lf 7674638256168252833928) (lf 1098953083654029320) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 17114325151) (lf 138555110105268) (lf 8043708243428550230044)) (node (node (lf 86322065875085) (lf 1098956382188781582) (lf 86322065875085) (lf 86322065875085)) (lf 59928820162635) (lf 3449251) (lf 8855364996966898057270)) (node (node (lf 1342130966965370923) (lf 13153894422) (lf 1342130966965370923) (lf 1342130966965370923)) (lf 14899937495) (lf 3260741) (lf 141296639983628))) (node (node (node (lf 1206988891270283277) (lf 16375881844) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 8120639529) (lf 134151828045866) (lf 8120639529) (lf 8120639529)) (lf 62129453998121) (lf 6420178585559972954128)) (node (node (lf 117110136348821) (lf 909801898767892488) (lf 117110136348821) (lf 117110136348821)) (lf 2105505) (lf 66528440295513) (lf 8043699237328807100446)) (node (node (lf 52231030431767) (lf 9530310670) (lf 52231030431767) (lf 52231030431767)) (lf 990906280989769868) (lf 3408145) (lf 8855365006862502707272)) (node (node (lf 59926403915789) (lf 84670314496026) (lf 59926403915789) (lf 59926403915789)) (lf 67626072629275) (lf 3342667) (lf 909815644944941070))) (node (node (node (lf 1171471) (lf 1157559258209747018) (lf 1171471) (lf 1171471)) (node (lf 9224227824150619963546) (lf 13154304068) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 68727060930605) (lf 7526974227183351070744)) (node (node (lf 84628054252200188107210772) (lf 9002749775282748817420) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 179225630408775) (lf 139654890217690) (lf 9371783751342576058408)) (node (node (lf 1351717) (lf 6272631656766815633428) (lf 1351717) (lf 1351717)) (lf 7583965257) (lf 3309861) (lf 9372026966613175435342)) (node (node (lf 26941189316623) (lf 1125984577426096154) (lf 26941189316623) (lf 26941189316623)) (lf 8389369947) (lf 3260771) (lf 2105366)))) (node (node (node (node (lf 92918464454791) (lf 141298250874916) (lf 92918464454791) (lf 92918464454791)) (node (lf 16174686381) (lf 90166933372964) (lf 16174686381) (lf 16174686381)) (lf 17114587355) (lf 3178869)) (node (node (lf 1187857) (lf 74769341005832) (lf 1187857) (lf 1187857)) (node (lf 16980091037) (lf 16375529588) (lf 16980091037) (lf 16980091037)) (lf 2007157) (lf 7600770212876601507868)) (node (node (lf 120409073885339) (lf 76972793839628) (lf 120409073885339) (lf 120409073885339)) (lf 58829174317131) (lf 1056889) (lf 7822338320538517733428)) (node (node (lf 57727112224777) (lf 882790193923571734) (lf 57727112224777) (lf 57727112224777)) (lf 16443449557) (lf 3359031) (lf 1157503178955145228))) (node (node (node (lf 10403045515) (lf 909820594022334506) (lf 10403045515) (lf 10403045515)) (node (lf 9002857885867424645268) (lf 107759119400998) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 2105565) (lf 3441021)) (node (node (lf 150634838016020) (lf 9224137723566407106568) (lf 150634838016020) (lf 150634838016020)) (lf 1564849) (lf 1135043461982617780) (lf 7379454321087469649950)) (node (node (lf 121506572181645) (lf 738668408912248846) (lf 121506572181645) (lf 121506572181645)) (lf 59928551710733) (lf 3178761) (lf 9150548930943806783542)) (node (node (lf 837765199746654346) (lf 884758) (lf 837765199746654346) (lf 837765199746654346)) (lf 8120901657) (lf 3211591) (lf 1098955282677243916))) (node (node (node (lf 95117487743115) (lf 16778535034) (lf 95117487743115) (lf 95117487743115)) (node (lf 12416622745) (lf 9002893906963499352106) (lf 12416622745) (lf 12416622745)) (lf 1621357445551554600) (lf 7600842263873569800208)) (node (node (lf 116560313417877) (lf 78074720927756) (lf 116560313417877) (lf 116560313417877)) (lf 1459212463857270853) (lf 113643749955257345633878072) (lf 9372026940224896368670)) (node (node (lf 855771900802187406) (lf 137448483930126) (lf 855771900802187406) (lf 855771900802187406)) (lf 44535523139599) (lf 3358995) (lf 9372062992111659581512)) (node (node (lf 97318390292621) (lf 107762474844186) (lf 97318390292621) (lf 97318390292621)) (lf 14832853147) (lf 3539285) (lf 1098956382188871694))) (node (node (node (lf 1215997190170869775) (lf 141303619682408) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 8389107771) (lf 884806) (lf 8389107771) (lf 8389107771)) (lf 13429788193594314407980) (lf 7600770210677578252312)) (node (node (lf 119307280490633) (lf 1098955282677284876) (lf 119307280490633) (lf 119307280490633)) (lf 44535120453701) (lf 2072701) (lf 8855364989270316662824)) (node (node (lf 160532187643941) (lf 81368558387220) (lf 160532187643941) (lf 160532187643941)) (lf 14027448521) (lf 3260711) (lf 9298276037806919712880)) (node (node (lf 11879702699) (lf 1125984577426210842) (lf 11879702699) (lf 11879702699)) (lf 8389369933) (lf 3211625) (lf 17247862806)))) (node (node (node (node (lf 110512261111943) (lf 141298653020198) (lf 110512261111943) (lf 110512261111943)) (node (lf 64325524299813) (lf 93465468026918) (lf 64325524299813) (lf 64325524299813)) (lf 14967038111) (lf 3252619)) (node (node (lf 82209907429036952849072136) (lf 84671522357256) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4228309023) (lf 66528305913909) (lf 7896026204447548293148)) (node (node (lf 981886983952629915) (lf 666610817155891214) (lf 981886983952629915) (lf 981886983952629915)) (lf 1486246157188972619) (lf 2105593) (lf 9150422830154240180278)) (node (node (lf 101716168319113) (lf 90166933094422) (lf 101716168319113) (lf 101716168319113)) (lf 14832803989) (lf 3375425) (lf 1157509776025010188))) (node (node (node (lf 13624369291) (lf 2105414) (lf 13624369291) (lf 13624369291)) (node (lf 65424633159703) (lf 7248609318) (lf 65424633159703) (lf 65424633159703)) (lf 1777825) (lf 3506559)) (node (node (lf 3557007381) (lf 9127657480) (lf 3557007381) (lf 3557007381)) (lf 1548465) (lf 66528440148023) (lf 7600878300367170224158)) (node (node (lf 8117414157133615939724) (lf 882783596853903374) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 114912724082829) (lf 3178765) (lf 9372080996614564446262)) (node (node (lf 1417261) (lf 107759387836438) (lf 1417261) (lf 1417261)) (lf 14564384921) (lf 3342663) (lf 88520215674894))) (node (node (node (lf 95118293082253) (lf 1157559257807093828) (lf 95118293082253) (lf 95118293082253)) (node (lf 67623924883483) (lf 909820590465564714) (lf 67623924883483) (lf 67623924883483)) (lf 7315742763) (lf 9371765723749927010320)) (node (node (lf 30238650343447) (lf 9224038646573628030988) (lf 30238650343447) (lf 30238650343447)) (lf 117111747322053) (lf 68727732068411) (lf 7379517376979811090472)) (node (node (lf 270367) (lf 81366410772500) (lf 270367) (lf 270367)) (lf 14027448463) (lf 3391773) (lf 8855419052257054507084)) (node (node (lf 97318390243469) (lf 10335649818) (lf 97318390243469) (lf 97318390243469)) (lf 122610245001371) (lf 3440993) (lf 141297177133076))) (node (node (node (lf 87420906365063) (lf 630578717172793352) (lf 87420906365063) (lf 87420906365063)) (node (lf 4094009373) (lf 13556842570) (lf 4094009373) (lf 4094009373)) (lf 2089135) (lf 7379517368183718068248)) (node (node (lf 1269787) (lf 7453250294686092181516) (lf 1269787) (lf 1269787)) (lf 57730333745223) (lf 139105067245757) (lf 9298275998224501112872)) (node (node (lf 11544101029) (lf 107762072190996) (lf 11544101029) (lf 11544101029)) (lf 16174948553) (lf 3522857) (lf 17247830049)) (node (node (lf 3288719377) (lf 93469494558756) (lf 3288719377) (lf 3288719377)) (lf 14832853197) (lf 3309933) (lf 88521021112346))))))
set_option maxRecDepth 524288 in
private def p20258 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x144412880c509ae1c54314817b0a621b9c2be820b001e066a362c1e305ce146c39984370882146c28e873f0a421cec0f1872910ba1cac1a88045069600d428f873d08960b34164887508de1c1403080630cbe1a84362824f04a2093437386870e2a05ec0d28b2d8036000a42ec46d05aa217243bc51f0a3a12b2041c441059e0b3405680818102020c241479581da1fda0a4c51d0a361cfc14183fb0a421cec1b9820d02ca147c39e8511059e0522362c51d0a361cfc14183fb0a421cec1b9820d02ca147c39e8511059e126c1d9814989ae188c312852d0a5e157c2a885df0256027421380ff029201bc59186c483c7078c00484b7888210f418741e38a36147c39e85210e76147439f8441087a0b341648877089a1b9c0f1879106220694237846d0e0a1cac0bd82df0e2a12dc24e879483c7146c290873b0a3e1cf443b844d0dce147439f85111692009400f80230d0e197c0b1837303c61cac2368b2d008a02842aa85330c1e121a596c51b0a421cec28e873f08da10dc16782cd05861ed4024804b0d421c14596813e83c7146c290873b0a3e1cf443b844d0dce008c32f80250d0e007c5a58b49088210dc16782c316760d441a782df168e078c38280470d4204fc5a9c03f0005078e28d85210e76147c39e844d0dce147416682c303d2078c0bd84b6968f147428d873f0a3e1cf4399849b0a421cec16682c30f6a1ee423784b70e0a2d0e0bd81e89677146c290873b06e6147c39e83b702c60114050854f0aa2154c296852f0a62157c2ad85a30bc203c40a786a100b6000a0a7c51d0a361cfc288842f059e0aec1fd8283084e04ac158814f01fe056436248778a36147c39e85210e76147439f8441087a10dc16782c910ea11bc23687050e562d4c43b8b4706a2011403080630cbe1a840b2820d07f60a0c5a0854f0a5a157c095812d01722cec5a14b538a36147c39e843d059209445a58b110d0d21de3c7851b0a3e1cf439983b30a3a1cfc24d851109ae18a4298857d0c4a14bc2a885210e7621d4236872b08de1c1416682c316922d040f4816f10ee066c25b817b0dcd2d0602280610cbe05945a04b5185e22d3e16d8b4d957616d25a5c24f04a21b9c01286869693082c10686e70046197a5a3c51b0a421cec28e873f05be2d16395846d10e92d0e07f851b0a3e1cf4290873b0a3a1cfc2888441087a10dc16782c301720ea409e84970d42135c59f81270c4a11bc236852f0e0a1cac2a8835100c2197c1068b4186e6028259fc28307f6135c27e8623167b18d43194b3b876e2cce07c868695572aac0d64afd88820b3c1668061015d205e16e85b30fb32bb40bc45b18ade15c62ed85b082e7205c42d81730ae22bf416e41e38a3a146c39f851f0e7a1ccc24d85210e76112c394844d0dce007c01287d903c6035459947e58fca13343ef4b3987f604b259bc4490b522cd631685e896671f8c28d82c3086e0b3c0a086a1166202ec3434b31887a0b3c16480f88fb32cac408851b085e0b3c15d87f902b21b140a287d9165f00e40014b2d83ce2cae01e8002965300c40014ac986662b2229bc62d0a6d2bce28e851b09de0f94572457b8af62bcc1784b27806e000a592c22102f12c8e15d842f02b52c7e01880689637164411347ab80ea01cc339448d86ee105458f8b1b088a0c841e082e886ff14841bf848c8f531ea43d582d0964314842464b1f87fa0ffc1744b1d86420d9233bc67700e219f2554c449155206aa58dc37706c9179e01880648bc714d42f345dd8a5e18922e8c4270abe18d42ee458d82d2102c031813e87ef14cc2f1842686770fdc23981d3067616342f285d0903718d42c843c5878a13620f1c213051a05ec0f148199032206c1684b1982d62c4421e82d08c4f04b411385610c4e164a58bc17b103f0a34119481d903a207c16842a3854609a258ac0d101ae0f0c5884b1386362b1e56381ac962305ac07d415782ce0a9c0ab45498a9218bc2e44ae788922b9c0c34b0f80f6152c2dc4b0d95461722585c2831615152e30f854a961714541fd82b1025a168431a855e9613146424482b10c1618342d14b0787460e22582c6350c0d2c0e30f8630960300cc0ed80648bf718b42fd4aff8462060a375c441059e0b3403080aa8dd3148428f86ed0dd2112c37545bd8bb616f22c4c1f1035d15ce56e85728a5714ac2c44afd8a5616ca57dc465063e2b1c0d74af995860bba57bc52b0af52bd62bd82f315e714ac2df4af18c5e1522577c35b15dd1ce6290851f089e114439c4aef88ba2b3e56784488b97187c2e54aed8a5615c2575c1c902f2160656e858095d31124573c5750c5e17aa572c80315c702d43f74ae1866e2b6256fc3a109592b76316856a95b718b429f4ad988ba2b5e294831c954f2a9c2e54ad58a3e14741d284ac95a700640564ad1805e023a567c5f1159b173418f4acb86622b2618e8abd05b12b1e2c385cd8bb61732435c815032621aa294c5cd089214a42f84ac585e62b0e2db85c895830cc455fc31d05ba2af62e38abb8c5a16a2051c02f0146023a292c5830a4a15d40c34ab9847e062255bc02f156b00140014ab3805e000a558c33105b92abe22482f3155b17ac2dbc62f0b6d161630f85848a4f149c2f6c5ed08912aae2248aa98b0a2a9e30f85ec954b160c551c62f0ae92a861c782dc953f0dbc105844f0911) (ReplayFast.packedGroup 6 0x81c11880d100360602041c5c50592020c1188b14810700040a3808300ce1782041c51b0a42020a2f0c51d0a3614843bd8441059e0b3416180af03d219b4388804b08e21ed22e2c2cd05920b0c15d83a501a6035c1188b190002051c16682c3002a019c0f4884d0b83148428d85c08b87148428f851b0ef21a3437e875508a2003c3c745c188da11cc38745b1874e21da011c0230a3614743b385210ec60b3416181e90e1611bc426448b80722ad2111c2430291051e28f851b0eca14843b181470046081e16682c90341074e55684488047147c28d87650a421d8c01181478dea113442440238b8201140b7851b0a3e1d9428e87670a421d8c28880230e9a0ed41b7844b028e1c2c0bd8719093a09f412684d70446188a0a3c20708de0a040e9848b160a162a011c5c1008a05bc28d851d0ece14843b181470012008c3338165041a0dcc050854f0a5a162c2d8871902f61c2c237828103a516c628d8147004a1a2c01186670a3e1d9428e8767093a170a0a3c5c10a36147c3b2851d0ece14843b1843d059e0b240a3849d09361c643ae817b0e1611bc3c885b1019e17122d8c441059e0b34036806b005e02b20a3c5c1008a05bc28f851b0eca14743b38441087a0b3c16682c9028e199c056802f0bc21ab403583fb050605ec38c824d0c1602e406285b08c17058431345e1859e170428d851d0ece14843b1843d0592017c385846f10f21e440c182310b8b03f43f087950d15051e2e0851b0a3a1d9c2908763086e0b3c1618097028e05ec385806d00d211bc0188879046204f20a3c5210a361d8c1b9820d02ca1704022816f0a3e1d9428e87670a2210f416782c90e3209f412685c30d1603f405c82270b22164c296852f0a9e16842b0809d0562051c59c86ac828f01bc28f851d0a360b3c09780cb164612c436881471021170e28d85c1086e0b3c16185c301720314356813d00621712111c52d0b22088a2e2c5e10005170e28f851b0eca0edc126851d0ece09f4290876306e608340b285c1008a05bc288842f059e0aec11385910a5a153c2ac85a1013a03bc158806f0296057436845c182de147c28d87650a3a1d9c2908763088210f421b82cf05862124225844d0e9a1bd42e086670b8605942e2817b0e3209f430581410d5a0c3c1268009004a1a2c1db80c501e6089c40d85588c17147c28d8765049a14743b3827d0a421d8c22686f508961d3405c82270b2214b42ac84b70012009434583b701e5178616682c9003e068a2e2c5c30a36147c3b285210ec62124225874d089a1bd42e086670a3a1d9c21b82cf05861c2c23787b510f2011c3568aff0281170e28d851f0eca14843b1884908961d3422686f50b82199c28e8767086e0b3c161849d09361c643ae817b0e16066c35680cf0281170622082cf059a008c05745b181fa1a2a2d1c449154e0c6a2bec2d9060f16c40ba42378abe18d42ac420b8a62182a0f1c2cd058607a401981e4833704940df846f008e01b43da417389ae0c1c314860d0b85053e16682c9156a068a0a4c5210a3e147428d8511087a10dc39f873b0e7a078c394836f076a112c362817302921a1c0b1825103361c14103846f09161824297855b0b82053c079820b060d053e0a780450a36052434381e30e52110416782cd00120034057865e829f146c290873b03c61ca41b7851f0e7a112c28e873f03361c142378511040e122c30585310bc2168c304852f0ab6181c296858b0abe05cc43c849d0e2a0a040a4868704a2058c36283b505920b0c0e9816f046e02e406780ef029e1a820cdc51b0a421cec28f873d03c61ca4225851d0e7e066c5a2420b85a602e41d4419b8a36147c39e81490d0e09440b181e30e520ed4290873b06de1ccc0cd804500c60184350865f041a2d042a785510aa614b429785310abe156c2d185e1029e03c20cdc7330a36147c39e851d0e7e15f424e871502921a1c12885210e76078c394844b076a0dbc2208437059a0b0c1a881e905a605bc0bd83070dce1714105819b0aff14d42bf457d8a36147c39e81490d0e09440b985210e76078c394844b076a0dbc28e873f0a22110421b887909ae11b4314872b0a62170c39983070afa0b4c1a847338a36052434381e30e5200240068afd0cbd0526362851b0a421cec28f873d03c61ca422583b50a3a1cfc28882cd05861ccc42e8b310172033406587150d4209f412684d70292188c0f4852d02de2c6a42ec6c50a36147c39e851d0e7e127431287148e67146c290873b0a3e1cf40f187290896147439f870508de21d2312c0cd166115f6022851b0a421cec28f873d03c61ca422583b506de144412884d70c4a14bc0a481630aa21a8402f865f041a02820a4c0450a36148439d851f0e7a078c394844b076a147439f8511167e0524236865f00c21caa0b9c4970d8a0e3428d85210e76147c39e81e30e52112c1da851d0e7e110421b887508de11b4382872b0afa0d44022806100c6197c3508149049e0934373871502f605ca2bec51b0a421cec28e873f0a3e1cf40f18729089621d4236872b08de1c1424b86c5076a10f416782c9074e15f4022806100c6197c350814904a22cca2bec51b0a421cec28f873d03c61ca422587df0a3a1cfc43a846f0e0a10f421b82cf059a0b2416181e902821a84599816f0a36148439d851f0e7a078c394844b076a)) (q (ReplayFast.packedGroup 6 0x52e2d482dc81df0f24040803f024a10bc16782bb065604740ae80870005020628d8521003a110421e8437059e0b24077814b0d1a03e402b8811010602041a8414b8056146c29082bb085e0b3c0ac80d90dad03c628d8521057610bc01582cf02b21b5c07083830ee503be05a802b803a1e6c3fb851b0a42007416182cd005607a438781cf0fd100ae01580ef0a5a174c28e851b0a421dec1fd801d0a3e1de4220843d086e0b3c16480f106a20b4c16f877109360ecc1c9812d8172031c07c868c81e303c40158147003a1e6c00cc01d0a42146c22082cf059a0b0c024804d0cd61c3c055801900fb2cbc0f3402b81de14b4319851d0a3614843bd828307f6007428f87790a22110421b875500561dc424d84fd05ce0d440a382d507f2217c258817b00f9016e1a783f9028d00ae28d8521005602e403e805b0e360314598868c80fb148428d851f0ef205343fa405b805602e4078816f01de14b4319858b0a3a146c290877b05060fec00e851102f61c3c02d8005025a125c27e83f9004601f4001412d887a10dc1d482e500fa053a02dc51d0a3614843bd8283003a110416782cd015619ac02382050f4207443cb81a700b501f600e8441086e00ec1a7402b81e205bc077852d0b22157c28e851b0a421dec14183fb02c2007428f877908820b3c16682c30576081c09480ff034a1c6c096866b01560014015814f007201f4134814b0dad00ae015814d019a1f7a0ffc03b000504b6290851b012e011c096870e834b12741268226825b05ec312802c81e3148428d80ef0a5a03c43b8855f03fe069428d8521059e0b2421e80b901fa1a34062871b08820b3400e80af0cd61d542e1812d02f6011c38741ff8a36148422082cd059e0074057866b0a3a1dec1fd8161086e081c024802306a20b7c3aa83a30a36148422082cd059e0074057866b087a0b2407e8783001a1a32078c51b0a42110416682cf003a02bc33585d30abe14743bd83fb02c2147c3bc843709360ecc0ff82070726012416980f083ff148428d843d059e0b2405c80c703fd04b628d852108820b34167801d015e19ac28e877b05060fec0b0843d059204b43c080b9001a07fe07e868c834b146c2908441059a0b3c00e80af0cd603bc296855f0a3a1dec14183fb02c2069416f814700922b8c09541a58a36148422082cd059e0074057866b086e1e6c02480f186a2008a077c51d0a3614843bd828302c2007428f8779088210f416782cd0ab207fc38d82030d1a0edc12880f101de002406380af0ee219ac005800d0dfa1d540d2816f02f61c3c0238311040a0b4c16f814706da0cea0d2c2cd05920692101c51b0a4207fc38d851f0a3a10f416782c901f2015c06684ad0ff107fe28d851f0a421de42ac81ff0d1a080c59842098ee612fc0a442038a3a146c290877b0a3e1de424e821d0ff20e9425841ff849a05841db80c501dd052e081874881431f943f140818a3e147456f401d803a000c0188ae480b7148428d82cd057601bc0f885c4803b146c290801d0d1a016c040851b0a3e14843bc8441085e0b3c16682c9057602b400c801702ba053436b814b0fe9016e28d85210cd607fc101801f0eaa0dc4217800505760b3c0ae86d70012007434682cd0592068405081fd0e2601c402d87c0814305bc28d8521003a1a340b180450a3a1dec0d381db0e1e0a0410281d10142162c31a854e840707fc16682c9034507fe00e81ff096e170a0ffc51b0a4219ac37e8209003a1a34005851f0ef209441db8163008a10bc16782c905760014016815d0dae07fc05085510a5e156c0a580f083ff146c2908441087a10bc1b68369028e1dbc1b283430619052e06f822281971dc4067871a80b7148428d843d085e0b2415d83af048e1dcc071814880af147428d85210ef6147c3bc849b093a1dc4066871a804318f42cb401d859a0b2416182bb16320114290851b0a3a1dec28f8779087a0b3c16480f901720084001801b003a170400a80050dfa053436b866b049e1dfc3fa87d30412052c0a28b0b101a04bc3594021859e0b2421e80f90172147428d85210ef6147c3bc842f057600bc0ae86d700421acc06580c900b601643b881470e1e126c23988788043057c0188033008a147428d85210ef6147c3bc851105860fec14182070abe14b42d080570e1e008437e824f04060ac414f829d02920a8c3a440218a36148401280210eaa19ac102855c80af147428d85210ef60fec0af8045040e157c296854f005e00cc00482cd0576015c02e866b028e0db405081ff0b8b07f4389455d8a42146c1b881610a9e10f416480a100120034588868c8aa7094426a80f30c5617942ae4207850604b20a6c5210a3605342258206829b148428d814d0ea914c629885528b8310f421782cf05920aec588800502b914d629a85d88a7f171c291853f00a9078e0208002810721341d2851d0a3e12c4118808303c6051a2d8c62f0c39078e1fc81e300050fe6290851d0a3617042f0877a840f114437e414d889a1bca064c51f0a3a032c06484b08107020c28f851d095e033c25640838b62125c0a385210a3e147428d85c50ef61df435a836b02c20fe40418005040e1c0c127844d0a3a146c21782bb059e057436c851f0efa1444220843d061a1f4c42d88630fea1d640a682f9084e135c2ee85de8bc311c438842078106) (ReplayFast.packedGroup 6 0x1882126c5210a3e0932127c5210a3e093a1c9c51d0a360b0c15d826b04d20f9c2774371831a2b9a1b7c33115b10db626e86fe86d305e41a6c449166a15aa19dc1270d3d0c4655185aa861b2cdc16e430788c20f3c18f429d89d2053e293863081f31f2c15d82c9048a008c0a780f9046e0a044244237853a208a00cc0191091066e00c85210a3e066c26e86e90e8e11443a0419b8a42147c28e819a829b16f417940198a3e146c00c814d046e113c3ab42df81da19e216ac3e307150a8e2f784488503148428f82810e721c942268726853b215411f87ee8503148428f86e30dca112c36f425195d20622127c7350dc2113439b424d8dee1be422586f0846f147c28d814d0e01089e57a818a836b17cc22441b38bd611220cdc7770df611443a940f98046110421e80f8828f0cb456b410588ca2c4a055c2fb05b1008e1138441085e00e402083650046146c28e84f10a4206d42414023859e00e401e8b2300660b3422080ab0082148428d8437085e0fa41b2848303d606cc0da834f046e008c0828873105221c4436845b092611242f5862f0aea061c0c6817f10d5041621b82c3059e04fc1268147020a0f3c32a8665009a192a011c039007a010401985210a3611042178365090606cc11b8437069e06d40f583e9059e2c8c011818d033621cc414887110da116c0c3849315d1066e21b82c3059e04fc0cd824d8f6a1e7c3de87bb049a1eba0cdc147020a0f3c14e870d0d5e01343ad410590d221ec1ad83370eb61aa408286cc828f204c403880f06b60cdc0a3875b09c61d0a011c039007a010401985210a3611042178365090606cc28e8237086e0d3c0da83e9059e2c8c161813f059a02ac0bf824f0336202c439882910da2054011886b039e1b7426e86da833710dc16182cf027e066c140424f849e1eba0cdc5210a3a09441e7829d0ed21dac357819b0e190a761ad807310ca0cdc3674251859a0b2416182bb10d221ec128881885031e7c403880f0ffa09461ad8337039e1c1a127c7b50f3e1ec43de87bb049b0f3c2498aee846f110421b834f085e0fa4290851d0f2e1f443e187db0faa0f3c19b8236844f089c077803715c908de3b0875f08de1c22113c03f15c903be220842f06ca148428d82cd057603ba111c215015503ee07a80d48037006c07d420986ea2c72103c37907fe1112102c5190911080e1008486828305a40a041d1885210b41a741a58776106c1bb844482a305441e885350ad105ce110898082c70e941c4412d806a0c92095c57b031103e60018005061d03ce18382da81e300cc00140ef83fa120a065c60f0bca1552064c2cf08820b3456940c786de112c1da817281070f8c19440818c7201f62f285648047008c35886a502221a6a011c0230d9204143a2405b8f66203409387de80af200c42c825f106100ae00c851f0a361d2c22686ee8047042c08186d4803b097c0d640198a36147c29087790586007421b82cf00321acc0a080b90056015c064868d02c6008c0048511076e154c21e842f05920aec12383af0411008e02b8023003a146c29080190d660b0c21b82cf0282147428f844100b612c41d3835080b7148428d82c3003a10dc16780190d6605040678023088210f41a8830f05cd015e01588508047008c015c2c3003a10dc167851b0a42006435981410a3a1dec28f8779093612740654023886e007416182cf0a36148400c86b30282020c3dc814710f20ce442f83a305d1006600e851d0a3614843bd851f0ef2110416782cd05920b0c15d802b003202bc58c866b0d1a008c0a380490f0203b400587990dfa020c3dc849d0e36015c1fc87b480af0b341618b428047110400e8081086e0d3a00cc0810a36148400e8441086e0024063877100ae006401183a1069900660b0851d0a3614843bd83fb05060024063877101e20064095801d08820b3c16682c300920134335870f0156001403e40578a3a146c290877b07f60a0c00480c70ee203c402b868d0a3e1de41db825100b602e4062871b05920b0c11a40198a36148400480c70ee2015c346851d0ef60fec14180f10a3e1de41db825100b6031438d80b905920b0c00c8497046900662b285330c72157c29686230a36148400480c70ee2015c346851d0ef60fec14180f10a3e1de41db825100b6031438d8081003a14442208437059a0b2416182bb09ae135427d84fd0926116c224834f0bd2051c29183f90b5207a40bd86fd029a114416d80190f720e843d44019803a020421b8441069e00640a3405b82c203ba02bc0f10102147428d85210ef60a0c1fd8161003a147c3bc8511088210f421b82cf059a0b2416180f900ae033405c871b025215842b2852f0a66164c31c81a509fa05bc0f4805a81e3020400e85210a36110421e8437085e0b3c16482bb01fe056436b81050eea03c434680f900ae2b541d187b910be21bc1a68333028d031e040851d0a3614843bd828307f6147c3bc8511087a10dc21782cf05920aec24d83b3018e03fc0ac86d7020a1dd41f484db09f618dc29785d5025a0e42063c51b0a3e14843bc83b30a3a1dec24d808105060fec0b0801d0a22110421e8437059e0b24063868d01f202e409485610aca14bc29985d50c720e4c27e82d3069a051c04183390f71031e1d9816104a2031c077c0f3046e04a2040c51b0a42020407783e30ee9))) (q (q (ReplayFast.packedGroup 6 0x144c0e481ab03e207ac0d6825d02962b7412682cf117224140518948830b2bcc126818505ca0ba41e083a307420c5418482eb02d60b2c0b682c70342009a18ac315156621f45928886862b22445928888830b13d4283838b07560612175c3d507b61112021c1c90bda16140d581eb035a09740a58add036616c421b85bd0962172c2748513008628dc51a88f30a3e22a42ad83c9062a13d4279850709ee11dc1c583ab098a112c175455b8bda172c18f8aef06a6028c49f40438bda12c42c285cb09d20cb40e481ad04ba052c56e84370b7a006417282e900860e0c1dd83ab05ea13d4279850b07120e6c1d083d10582111418482f10ab9010e17a85ed096216142e584e9065a144c0a5844d15ba06cc24a856b0ad20c541c583e507aa0f6c1c3838d0782000c0218ab311ea114c47b40438626069c021858f088a0c242ae8aef0ab5163e16582c102d205b40f2806c859f0d4c23e82cf063d163627b8483090a11da2c5c3a10969160611f82ba8af708fc494457587360e222b5c3a1070d15a618f856787920e2a0a6c43706b60532181c3030ba1159608e8169026611122b0c4d70b65157e29581aa849b06440ba41f5849a07d22aeca390a3e22aa274c1c909d1156e4a0851f1115156655281aa8aaf07c40c54555847a08ec1584185830a13222a9c42704ba0b3a2a8c1d305e1153e19885a28a9b2cdc12743e787ce138c59e86068a8f097408d454587920cea2a1cabd063514f62f681f10b0a06aa29dc2f505c914e648b8ab312b5144e0e6833709d30cec1e4831c87ef07c40d542a1898e131428982a107ee13a229ac30105e10cee0d6847b04ba0cea297c1bf0a5e14ce0c6817e8a5f0cb423882e505ea115a296c32d05d20b941c682f508a5129e26684a68a530d6c562831a8a4f0df40564523845a060a1a4c34905d1148604c80528a3f072428c451d843a12ca28dc331084d14660cb8174852b0a541e845158b0205d2288c4cd036616c4263450f850e079a1fbc3f70c7d142627b848508e911b60e6833708f5114e26684a308da114a282c31b05ea0cb41724503806204bc090450186b60bca27ec12f01ad057e1e4833a82a3057c0a84149807e0522063c517018d13ee3d5867687f300fc1fc42038a32080a269c51709a504a60b0812889d3144c28444d58a2e135204ec1650139138e28a84fa890f146424344dd8b4e166a26cc5a70acd135e2ce85468987167429e44bd8bb6151225dc5db0a7510f631a843c816f18f405b44b78c061862258c61f0bf9127630f8542892b18bc2fb444f8c5e14e2226c62d0c2d112631685f48883185424a443d8c26125221bc5f10891094e2cc8252816f155c05b409f82ca027a104c41504110f1628f83c4844705b4111442f84aa2c5a057c16d015d02b60b680ac827b05a409e413b82d204ea09cc169027104fe0b4813e82bb059c0ae415982ce0562213c46506390f9e28c8a9e81fb05ac07e43d18a3a14121dbc51f09b1056e0b3815a8767146c28743938a3a140a1b6c51d0a010d36020832a867713dc27942b18562109c2f185a4859f0f2427a42cd8392066a0c2c18502e90b2611f899a8587167c15842bb83260622140c46108c6116c52f424f86620b62126c6050c7a163a122c2ef046f16dc2b6419b869a05d20a5c5e9089105261958119012903e6294831f07920e2c1d58aae81df2d3417840c995860c7a050c62d0295016e5a782ee80af2d3416c402b85f60b5a011c5db0a99007e17d85b515760b5a00dc3ad05e5006600c802b05860aec13580f900de10f4217885501de0ebc00d82d500ad006e15d82c9048a147c21e842f046e0ebc0a4871d09761c7a00cc01901f2008c28f843d085e0b3416482bb034609140cd824d003e006c1fc8003046e0ebc00b8149093a016c25d80c910cd016e36080730cb5006e0cd824d003e0b3400c82c90342068c15d824501f2008c28f851d059e10f421782c3000608dc1d7801b002e0e2c0508327076e06ec0ed817b0b1a12bc068805b10a9028621b842f15e60fa202dc51f093a052416182cf086e04f405084bb00b61a7a126c0f900de0b3c21782bb02b9007e16680190592068c15d82450046148428f82cf087a10bc0018237075e006c00f87310e5e1afc341872d0e42038422587f4833703e40378023088210f421782c305760d9424083d1037a0ecc13640a185860b3c21b813d0a3e066c24e84cd09760284408833b0f71066e25e84c30da601cc334401980322122015c51d0a360b0c15d84f109de0f94134401990aa006407c806f087a10bc07783d100560ecc02b402b803203e403780ef072600ac15d82c9048a147c21e842f046e0ebc38f84bb049d006600c885481930d6c4384019909203e403782bb07ce0b241228af30902008c28f851d059e0b0c0648019049a0a0425e8859107e0d6c421832707f209b459181bb03361bac226844f06da1bb2064c0f900de0aec1f382c9048a1204011851f059e10f42178003075e08dc0ae80c9049e052425d8731093b1b0c039865c89371334263444d8d9601cc331424d8a42093424d8451089a1d3a24dc5210a3e1db42278750891306540c443f987c60caa1f3c023088203e4037842f0a42146c2418365037a10f41d783b687a3147428d83e109dd0ede16182bb07160b541f0826c87670ebc16a43a78c06) (ReplayFast.packedGroup 6 0xcc418e83c909ea13cc28384f708ea0e2c1c483ab071a131422582d683db0eac0e5c38d0709070e1f2838a8147028c06380a50bda06cc2c285cb09622a8c0d581af0386072c12e8a690662153c18e83c909e613dc23a8367031608f411d88451611028e06380a5146e0cc42f685850b9612c40d7831d0a2609741e480a3034311fc27a40c7818e06840f885ed0b9610dc2b8821903d908be0df853283db02942f685cb0b0a12c428981ed0ace2acc48241a18bda172c25881b30b6210dc2b881eb014a010c0d08a250662153c18e835307920b3c283838b07120eac1c684c505ae133417d8a3a83db2c9c59488d8834317b42e585850962144c0f581a703422894198854f063a0d4c1e4833b059e06fc2868183045e0a2c5938b2911a506860d0854f06b6289a0d0c4370b7a068451a40c783da031a167c4830a1213ba145c269094a0e220f6c0a503e217b42c285cb0962144c21b857103da086619884e883db24545598958818f07ac05280c6814710dc2b88a37147223d42a7835b06a6028c4a040c7946e28e42a7835b0bda10dc1a989410b0a172c25885710a2623d4051c0a3062a22b2052c0c7014a0dc402140c7814a010c51585ed036611542c285cb092a11fc0d581af0a5e154a052c1eb0086006416981a70bda10dc0d985850b9612c42de84950b62144c145845503e207b416781bf039605fc0c182190906141c28683c508de14bc18d84270792103c1c583ab098a132428b84d1099e133405282f106aa0c04063847507de15543c987d701461eda167c1eb08aa07c402185ed0b96161414584b10a2600640d381ad04ba0b3c286840708de14b427583c512a62acc48744eb8306084c27581e709fe243a275c1830426078455987c909d6254a052c53904aa0f1448c895d01462b4405281a28a73060c109853903ce246427fc4ff0b1514e60c1821303c22acc4ae87cd09d70e84168825b096511be4a78ab31215101e28380430bda16140f885cb0962144c0d985b103020f14237852d121e13ac2038ab3125d13ae559895c88df14e4203846f11c5101e1d6840688df2acc4a74455808617b42e58585051612c4289814b089a06cc24a84370b7a13ac0df817f0306063410c821d09060f142cf8545099a0dfc237845489d7010c2f685cb0b0a0a2c2588513086e16f40d6825d059e167c296854507420f1425a84eb0711151651d88f705c22acc4a1452d829611340d984950bda12c42c2852d0a8a2b621e2c3a104560b9c1c483c509d612b22cfca3911ea0b84559894088a713d4278840108a512ae2668458894b12ac279437f899a12921b8c3710b3d08661bf821905ca16861bd8b208b3f05fc0df8aa88b3b10e4221816902da0d2c033459b866e0cc448245998bda10dc2e585bd05c115de1d385768b2f252417e888e88fb0d6c18d4407847e1322145c35308fa0c6c18f832d07920ba427a84ef04ba0a2c20381ad07a206fc2558182849f0c14127437f86fe086410b817e8b2708ac0c0422386fa088a2c8c38f1561163e0df817e8b1b0734029455f8abe173a2c0c23f031515a64e380b51339159e499855d816a24aa282c4f509de0a2c1e8445385220f421f3c31f07920e221acc39d07110c5617e824e85c30d6c28282ee808717b42e5804306620c741e484370ae20d62021c043140a0c540218453036616c424a8aa3086e16f42f685cb0aba0684170823f124a00144cf88950602065417884bf08b10b862de81890ace0014170819507ce2252170c5bd133e0eb405882f112e60bd41d182e08acf24e449283e7875a0f9c178455d942e157411f899c8abb06240c5819503e2228c002893688a7052c22681b3092a10dc2de85ed0962172c2c280430a26157457981a108a6159c47442e187120b841e4832d084d159e55982e505ce1f1449c8347080a0e341ca83a1088a0bac49d850b099a13bc27b84a288a70bd42b382f115660eac49c838707160e341d083c91276114c213456785ea0bc41d5838707160e341d083c911de109c22988ea8abb010c503455b866214ee2f684370b9615c4274c31d07d70f241ac43e788a2131a1acc389066b0e3416e41518822054218ac04313f10a861f2838884fb0e7c1c4404389b6072402183310bda10dc0a585cb096215c456e831d08f611e416c82dd02f205d41f5827d09420f9a021c04303920a842f681b3029616145518add035607c418a8335000a156c4ac43358392093429d88c8862b07242f68585035607c40d98aa30962172c19a80050ab60d6418a832d09d1156e0e481ab03e215ec15d4359925a02c448f43358bda172c0e4858502962b74258824d03662a8c21b85bd066a14ec274832d06b114ee0e4824d057608fc44c4359913a0eb429d82f0866b0724126889b0b022332150c437029616f456e82a1146e28d428f81a11152001449f42a18bda16140a58add036616c425885cb086e13a42de832d0542001418a832f0342249c058891a865f26940588976862b0e8c1c382e30712104c18583ae85430cbc19a832d0b7a136c2ae82a105ff147c51542a1915a1e1c44b83ad00360bc41ac82f505fe0b8c15083a1099a22ba0d0c35b15de0bcc0c2c3ab0acd010e02181c90bda16140d581f1035a09740a58add036616c425885cb09d2144c196818503410b3e2c684f0834317b42e584b10b0a)) (q (ReplayFast.packedGroup 6 0x72412644d989b2175a363c2b703c91a8e0c986a28d8b0ce409386b705b91b0e27b82dc8d83117c5244159854e0562064c35b01921402215c42b02b91afe0e686ac8d6f158402a4165832605922b9c1930ae611fa35ac1cf16491aa6354814a827304e414482930375053e0a78344829319540fd836302911ace10b8b208d630ce405546af961e0bba356c45f03591aa655d80aa88cf0e3c110846688e70e3c110849108e50c5617e83148ab30cb42ac82ee8d4b0bbc2af80aa8d4705d42aa847e8d430724592419f833e08a40be4315862a17a234fc2fd05dd15f618281970af91a6e18582e28d330bf42ea467995da11d2076c0ed0cf211d227bc4f70b5903b6180819701d91a3604e84568a4f04bc069406b80ca149c035468b851a0792343c257077e2c42341c16902da019233fc3b9075119e625d856e89cf0df41a5434589f2139a0fbc1f705a10cfe19f83448c970bf4178413d851204f22a6c45d05fa15322e0c3cf15ad10ee195864b0b8110d621a843b075111ce22d84728cef0aac0ae466d82d605a4068466b880a0ffc1c246658cca254a334c929016a24c2333c42d07d11996110891c8cc70bf416d4577832615da32fc465063d15de11f81890aee112a235c46b0651197617d82f08c2f00d41ae833f064d16be17e8b508aab06fc30b44a987c216a4235c565065511a62b885cd0433117410c446788e6119c16e85b30b5e2bb425b846902f1119e23584670aa911ce15181b5061a12dc57684a908e605e22adc45d0ab5196e491845b12410d161a284448cb312c42d6462f83ae07dc0dc462d88ca08f2051c45d0145153e22e854e803300c400c44eb808213aa1e0c3c1064d0dfe247837e894f123c253404388ba010a236c45d08d90276106809c8b870fec316459f806a170a29cc1cd0b3d0ece232831a855f0abc1d94381855e18ba10dc3810435105e01e8538878f0aa420b4025878e009231dc2fb097f12fc22c448780820ca204ec373013a032c243420f875a0bc20fec20f03f911360a5844d0951137626e863a8cab00e432a463586c60caa243c20d090d047e1d083888203059c0b4811f020220022d3c45b0c6904062d381130201169e080816702d2169c08486928b4f043c080c101020e059c0b4810d0d3104060b386c702d2040435145518806169a0b2c1c702e9058617d8550809f05840b2804e815f0854057465583f606f2234c4690951192e1948375065518fe0e683370c65108e1c680d68767108c1d945c386860c922b2c3750aca0e2c2e18388862f0b6418b82ee8c7b073c0ba463982da05a403345738ae605d231bc2fd032215f231ac4f909220a2e145847a8c67109c2328ac68c5b0a0c27140df82ce05ac35b80df0cf1002e0b6816b0dbe19fc005865881270c1426682db0c5a1162048c0910002024a318c20d06e60812317c42302b9077e0ef81e105a118b62b885f88c570ccc47c462986c60c9a313c5370021056e157842302b5184e20083928acf076c0dc81bb0ace184a312c1db06a1105e20b84ed0765188615682a909d1187e020860b030605fc0dd828509d5187602083c10bdd0eee209844507760ee417343fd834a106c17383b908890f06174832905ca0f0420a83fd06ee11122f0c4130bc1186619982d88c27076c26285f70c26060a30bc1eb0371185600081bb037205fc0c1860b050a1852309c2850c25150e199854305b913ae27581b90c2b0a94309c21105a1102e20581408c1b10240a0460b830609540bf4603833e06022fec30505b117de0ed84c504aa060a2fac38b07120ee41d745f3813200422f8c405088917be02083268bd7130c2d945e985fa0b62076c0ed002517162e284588bcb0f841c545e3837a0a1c0dc45e18776081a2ecc1bd0bb206e22efc41f02b9176e153815c8bb3084c14382d08bab0e3c16d45d384d6046a2e8c2fb08ae0bbc2e2c5bd0bf1170e1dc85c1883611122a0c0530022113c2a045a987c20ca208cc2a7083204640ac44bf954616dc17884bf0311169e149813c8b4b0ef41db459f88be06aa10dc21b015d162e1f083888acf00cc0dc82a5037515961ff84050711158e2198137073e035c06982571621006600c856485d7006417542078032081a0d2c0190349123600c848c888b006422242d180320b42139c25f12cd09c613882b304e5157e196855986a60c9a2aac4a90fb2186a2a9c35305dd15161f2811c8a73099c0dd45318a62158a299c195030d06be12f81ae82570eb411f812a8a5b124c21b4517839a115228ac1c9066215f2289c03300d1142619985a289ff00c4097806a89ef12c423c4083807e020a275c041037513a602081bc89a300d41a18326899f0d44194437186b60dc2264c3a3070d13160ed817e894b0014593449b889a052a23fc193030d11d6110817688df071c592445588ca157c18d444b891e126a207c5150359101e59b82da87df2b342c343c5807a099c0de43c38366125422c437195f20c6a1b3c30f05c9066e0e3819a867715640c3405785f6015a18acb4d05dd015e02b82ee827704ec09f828f01a90b5e1e183bf070d0b3e2048289027d03f614981e6804b009412c80fc851712c42f6423d83e20dc2085c31d02160152063c3ab014b0e341c340a3818e010c05185ed0b0a06bc1b8825d0bda172c25881b30b6210dc2b880a5144a) (q (ReplayFast.packedGroup 6 0x13600082d0809700ec31a404980c202ba013c4470a8500060628001004e1f72014c45b086d006624883448003000406f826e8003174441d8049003200a40004049803200041f08486800305b40b4870b0092012c3ce806d01c20002025c049003205b40b4804b000201b43d2404b82ce05a402540498032059c0b4804904de012e01e854480931fb4000804900960364026404b86662102024c04b009101360b4816b0cde05b40b5867b008e190a016c42f0059012e0b6816702d2012c34a80470ca1012e0b6816702d20134025864681c300cc0704101807618a2024c16d02ce05a435c868f0092193206dc333084d031605887ec803309bc00c80df1081006600c826f007a03140b6816900ce1e92062c83b06660b1c15c82430fda059c0b580c50d7a036434040c58fda059c0b580e501b619d200cc2c1057209ac41d8857105a118c062826f02020f240b4816b01be006442087a501a60ccc1c68abe818b20ec081884f058210fc1638439046a0ea43ee838f018a09bc06f801910820ccc3d241038fda05a40b580b10fba0e9406940e181c218e206fc16702d2037a062c16902d61c5c35580c50d110386190868281bf0f8c01f811c811b15bc126408b95ba11d2039c19102ed01c62dd83a708950066018816d02d21a0c00c806680530b0415c83e1020209a42b982c1057200fc0208268804f05a40b583a301a5003e19b81f10a2d003619b81cd0b4d002e23281aa8003208400781bf0862110c15c80010fe61fac3f8846500e207f41b287bf03e20d6c0064001858e0ae4121849f001e0004163816d059605ac0058181031a068c01482f5107a04ac429400b801600040b6816b02f6009c21f8443061e05ac41e878b108e1f74180819505bd002e000843f02da110c0b5866d02f6009c187883d0f16211c180819501be002a038c00f05820b2c01781e6801b00040b6816702d606ac33e86570d76160c2db82ef05e60bd400680e100521e12007c821107a01cc0388005087e10c4163844305960ae40d1830f076e091c1d788530fda05ac1d6823f0d0a1b843918737001e11443c6407380e205b40b3808b09020232038c07100e6202405a87f280e701c43e78189104e07c40df816702d201cc2a381a880e701c43e78189104e07c443082b903fa160c2db8aa30aae061c0c6807301c7001c001407382da059c0b5802d05ea0bc43f980e301d219ca038c2b903fa10c4221836503121f240df816d02ce05ac038835b104a07c4039864f0c8203643f8407388ca0fdc2c385cd03e20d6c0b3816900e61a44081831d065a012431c87ac82070f240b38169021204744024071837e059c0b4810300e213ec082845504ba07c4083831a89f70b0416584fa80e3059c0b4869d00e21a5a081c1bf02da059c0b482c10596195c329864903e2040c27dc32d0c72079a081c16702d2041412e81030637046c3ff41898862110c1b282b903fa0b1c16082cb106e207441987c7031220cc1ad816d02d619140b3865301b21faa0c4c16705820b2c0b584fb03ce0d6c0b6816902d6019c41c832d08ba0dc4294831b05ea00342e48789154600b40c687eb01c606222b9c16702d20b0415c85450ba50fbe1f781aa89bb07c42b943218b2a1c1c02082d3088610e431281bf065a059c0b48321023a13742ce87090ff516760b4816b0e1d0c8638381bf065a05a40b583210e1a1674387c66d01a608741c688168e1b0b4c22184390b2a189438383210fce0fe405a87fa8e1702d43f64709816a1f9a383c2d30ba3110c21c834a8b3b0fe426e459580320b0416581e684df1fb405a880080bb07c40c3401980ba059c0b482c1057200642ca810104de1514134426f820210fc21881670582110c15c826e8b2b0b4c2ce83e309bb1f74059880080330cb40df805d093e0b4c2ce866d003208c41f0884f1096169c42b449f85820b2c0f24019887e10c40b382c108860ae4080801904d109be00c826e8813096c10981a283ff00140ff413d881204f2238c2fb16a10dae1998abe812b00ec04a427982f612d2130c4dd04c1092e1d58384836f00cc0ed81b6833b07540ce817e81fb084c07e4225851e0502105c19305f6015c2e8847105de016c1b585b50b7e2b742248af702ee11640c4818704f2092c24f80c3044a1654101c20b040511c602b84710ba11c160ca830102551c0e25d857100260b6c075838d01a907e606880d5081204fa0fbc1f903ed1c065908482881b103409f46fb870e1bec17346ff86660c7237ec26b054e047237dc2e90bc20e222f8c2e705ca0ee42f846f986860b922aac191049a15540c346f78462060200ec46300391bae22f86ea835f118c0d7462f806618ba37ac12f02351bce12b82328de3117c51e45678066159a352c2fb0d4616f42b886a4868b116c1a246a38ade15e435146ef95ee1a8a376c6eb0502298a375c46308ca2a72319c333038e18ca374c1bf03d615ca28ec25f0b1111de2fd84768997132c28e452383b2148a19dc23115fe06040df818d06751b9e0ed81828dcb0f3c18e46e389262a3a36fca510926294a36ec9570922254a36bc6d71375159e2b381db0d051b6e4c6849313151b66508849314251b5e24989bc8dab255424989568da728cc2498a308da3278c24989e48d9f117456046cd850a08d2365c23f13151b260e481aa8baf) (ReplayFast.packedGroup 6 0xb0a384c30107851c1e198847c8e070e3c18646fb843a1c0a31dc49513ba27640c9863a89c30cc40e4836f05161384555453b866614ea37cc931113e2adc47246f5891e2782377c19104a1171615e8b1489971714265867a8933126422c46038452180a1b8c2fb06e10c2618583088ddb117c29e44b98b7e2bdc2da8449032a122425c8458877b104c1de46eb816226e2374c88511960ccc46746cb8d962582370c9d30d9b02d44d546c993c602d44dd42d183920b4235ec9db0d7702d44d9422184be09cc11089e08d37274c059897a8cdb2794328c0b31319103e4f280b51379042e19b81cd08ba05d42b7840f097a1734085460b949a2a5412f89de881b117c3364297852e1032034c03500d10c8e19182e386ba1942062c4c90746031417144ad87a615d2057c5ef015e121a202c3950d350ca6193832906ba19321dbc405076d0a462598291095913a612e84e90d2109c6138811906990ae652389d904be29f2148c2910725079e15c828d03cd143e0c1860b0d990a261a1803f05020a22109c2130a1d1ae606286f886930e6c1a4461f83921492184c30900d90cfe2a8839b0c3e0cfc17245518682154226cc4d90251088e2e782228d6f00fc10346ab816a270227bc33909ee0b62188c3110bf91a7627c83b28c9b0f64326469194e2291412f89d68d1f02d44f346898d6e0b62343ca45129207c45124685832a115a341c9a30d0302d44e5447b866211ea2a0c0990a8101c611f83ad00e2197233ec19303e22b9a33dc1770cf308dc29a45c5832e0c042e2853481bb0374009467591c202d447246738922118c0a5424584160912337c03f03f915ae2b5811f0c530eac1e480c8877f15bc2bc8554844716cc10c41dd877e18a20ddc1dd006606ea030c06104450126020804b02020d8c32a81fb023206e402480908cdb2ba42ab465780621bd22f9c3050be504560488159022a019a329c343020119461b0806c8c9f0f2402543bb95da1bba136c26d0375035e1dd80d68c9b0f4c03645c18922157a25fc301032a125425f402b85f600ac06382f082ef065c0bb43c1856e0f02288c48f0a2102161f2808486431174565421183b2084218dc31b06410206141808087ff117c36443b388be1702156c3ff0559061e0f8835b030e2c341d943bd877a01b2324c1cf0499191e00282088c8b02d44db4643816a268a320c0b512510dde1dc837687df11941f7417394f205cc503426984d22582175c90f05d623a231cc23702e902062e183fb010118d606f838a812b001404a462987fe104c03646258166265a0b5c3dd00d9059e081833d068205ac0b3834c87770eec1c3461f87c20c8a228c2fb08a1187605989928c3708c406b452583e214941fb4615825e179a2d4c0b311c90aae46d80b111c1048e2d483e1065a0cac1a98056810b00f413383c50006048c04282aa88472b6c55d805505ba049421145df8392002a155c2ab0bbd17c64da80b513b909a611089b8834b0694209834704d117565628318894f088425381930cf2186a2a8c33d00d9126e17d85d4864b00fc1ec842d08520d44192440984622bfc37b84090965034609780d0862f00ec0fe42db891e126c253406980ce154403441cb85fa0c5c176831f07560f240e582da840f0f8c10345db883e176a2b0c56105b9178622e80c881c300d40704029892200a22ecc3cf06dd105620983e887830f04155811a86e311741b842ad882a0dd4036421183aa013415482ad037905ee10882c5056e05ea2e9c03503f9010e24780428ba3123c21b45c18672073423d45bb86b60bba0a7c45b0922053a2cec3e306860cf41a0803f07460e5403682890b2b107c16a428982460474144840a8ae70ce42f443c3891e13341e14565838e002a2afc4610b81156630580010371091618082450a31105e20b86e90789151e29285888a87074c17745178c962d342f444fb86720c32275c04103f912a61f08b06893f0e2c1c383c9071a1b3a246c11d0bb60482240c481086d03e61ad80f8890316f42b882bf85e20eac05282da84670afc162823286e30cc41b8446b8b7a15c4177855f05b111460d986a90b6e1562222c0a700cd110e1eb827c887f0e8c15040ef85f603bc055443b874a0a8209dc13b01a510e621b83010b7a0bc2218c2fb01de1ac21bbc3bf01a50d9620a820905c60ddc1b2838707a60312160c3370b4d09b61368271054a06e2065c63101960b02217c4470a51109e143804d04ca079a1fec3a5070d01261be804885830dcc16043c1850a0a9402643bb8d0e034a1dbc39500d90ea60e6846d09c206b2070c34301c10d161d08242867f0ddc036432191720bec45d431b86020c14532430f832622fa04ec1f101390206040812885d7088446d42df930a088454542d1838e2432165ca6b06662a02163c91304be2392160c20d013d0ae615f82c504690a061d1824284df071c0bc42559186088444941f9857a09540fc41f78dd60a04376845d14c1024e0ca8092800300040fb4269800217c2123c0010875090e00086fa840f000423541fd800212a20efc001067d06a600081de834b00042f04189800215920bdc0010bb105b600084ea82d700041dd4169800218520b3c00107f90416000861e8207000430e40e180020f0206fc00105d503660008206818b00040d240af80021232036c0010889))))) (q (q (q (ReplayFast.packedGroup 6 0x2c44c540f3937a02c44c640ed88ca138206ec9a3016225d2052c031085204cc1eb848c80230654182824f0a66004434240338786029418b84db025605440b2819300660c043828a6f01da0a7c06e856f0af217e40bb851f057611fc22c8457087a110411c86230406109426a40ed868a2a0c07684a7130500ce09580f3014a00cc18b8237094e091455b80b111250916441815b0a2108de4828ab71171059609583d082af02c44c2415182560f0c052831702ae064c0a88269148a0d1452780ed094e25ea0a8c15701e60294019826902a104ae07983c3014a00cc18b84db099205940c982fb025608dc55b83ff048a105c28a829f06aa03740bb85790bf2110423f820308ad105e0958a8487ff0bec0c988bd0a2a230211bc2fb0326127c4844165863229fc0c882fd0a2a2a22079c3c3014a00cc18b80f3046e0ffc0b2856f016a02c406e8537094a22e421f889287ff03cc1e8c0a5062e29a405884a7130908de1e180a502ae0ffc20b88b101ba15bc3248a4c81e70f0c26481c707a2059411b80f287a313240e383c3014a00cc18b8a7f066618dc1e888be8a23129429b44c9878602940ab819307fe0bec0958a5082af029418b81571495127e28a890c882f00cc052831707a3129408543c387a20f0c53a80a500660c5c53983c5082e127c53284a7887e042a24fc193060a145453b4417816226021e8c3c3062e0f4453943ff862e055a1e1c0a5062e055c5234269862e105c0854157810a042e05a8536814b26c40198317136a029429b83e503860a841d5838d0216129421f88990b5e26ba085c471135e129408f889904d219ea052c9b5062e26cc4d88033014a26ac232810b11c22adc44c868d02ae26bc1d18387136e0eac0e4867882af0c040c9815713720f0c4dd410b9366064c08589b6814b26d44d880330072127c4708ab7113202941df89af0b7a0ffc346449f806600e44da8317136626c41dd868d0b7e16cc55a802b113226bc1ffc4c90a69056e05988da81e7064c17d815b01e50f462328a7503260c5c0b2819b15da29ec2478a7907a2299408f83e514ee042c29b43d1844629da1e2c907156e22ea1d0c0b313090c664858ab7117d0b3e0c9819a84cf02c444c423b816226ba10fc981041702c44d840e581ca26ca0f9c65700fe18520f7c1bf0c2903265518add0aa902961df80c90ae202920d0c90908de2a0a0bac5bd0ae20294325415191f22adc45840c98aba192a05bc19304a1010e097803107ca070c2a285db0a0500ce18b80330a6e02dc4a78043082e2512021c317016e25344a8894f032600cc29b81c902ea15bc2b885cd12aa010c4a982a104320e844a440b7862e00cc29b8151082e068405b8713019229da05bc417149a070c15083ab04ce293c528838d08ba20ac417820b03e607bc28882db094e15dc11d821f016d099e20b843b044f25ec05889aa841711740c9847f15ce2bdc2478223149e0e8452241a195021c4c5244151862e00cc29b8a7f07ca0a840a88a4b04ce06841e24151871a2a240f883ff041615c45588a6907420e8c16f40e58162260a042c085038503261ad84db149a070c0f88465075614040648529044e16e41f6854b00f603940a8420b95d6177a052c3ab014a198a0c4c3ad0aed056e063865c806700cc320415782c626dc1e48320821f117424f4109891e29b2019c5830c760f443468109006602d44da820b0d4626bc2de871482130d6c05a8109135e0e8c5838387079217244db4109816a03fc470833306320f24087810902b60e240ab82cf0d2e062434a43198666175418c83358756171c1c38abb06690f4631d83d10b0517261d585e08417064c1ad82fb041618e42dd43d186b60f422c1c3170d75127e19885290756127a278c48f14f11006059898087a30434366411389e210041e8410d83e2044c578807b021a043c57d411388ca160c2e481130b1117ae22e870689e718f4019890887ff07c42bc858707fd044e089865e852f17ac2fe415b81fe0f24089810f021213d4279815b052e1a4a18bc72303fa00fc18b89c48e470c5c38fc0b5133512a60028048862f0c5c2e9866f09521c7c49888e50e4313744ee471f895213ac4e9462788be06d22dac6270b6917ce0ca85f28e370bf423544a98ba612a22aec5bd077d0ffe23f83ff1511027655a88be8023027400844a9862e13ac38d871f0aba02cc254891c8e3f1c6c38f87210e4602cc25488da8e47137405984a913091c8605984a912f51c7e522890509ba29a238ec09906020042282c0b31239107620e85048ddb0724376471b8c7602d42f2858b07560e3423889b48e27064c30fc45f0c3d0b3622f82cc8d1b02cc05a89608c7702d44d844dd838e1372242c03903f606e2161c1eb090a0b0a29bc9cb0a6e1c4c4eb453793b627144ee89e313b218ec17d85ab05b20cc44ef429f88ca10dc2de814b08922b7429b81970602147c008819b0b761a32015c3330055054614f81508e330bf41774717875a1442389c2810e25037625d85bd0602065c06e85348e2b132428046798cf2146224cc6f513c50f9e0c2865e87ab14ac1114177832e15bc2fc849902ed09f61ea827c85df0bbc02d85b9071a172c1f344c987561322389c70f12cd1c461a382e48e1f02c44ca470d93c21c2e24889e485870d4c283848281d703ac09d40b7816e) (ReplayFast.packedGroup 6 0x148c09f80eb0502299c482802b14d2252403888b9063606542da40eb874a186a038c523009a09942868112805709f404285670a4604fc01c848b000615d40b4817b03aa068c0c04011850212cc0158a7514ca29cc23281b3086e1b942278aa3092a15c42e6809300220f12015c0fb089601c4259844b08ca18b40d98437083616dc2b885cd0056024c06d82fb0d52083c19889b681b70c644a7409386660fac06d402b951a2554462802b0bc101c653f8a83150a01c44d94013812606541c680eb0025112e25980fb050229bc5348a6d14ce11940d985b10d0a13d422544b3948e03ec38f8a4f1496294403889aa81f70e941fe82310966102407d85a48e3f0a045224715928a17ac52644f5847e26ba0fcc281148a08f44a441a383f2068a026c523033a180c0264113822613d2229c317006628220afc1b50a561afc12e85ed09620cdc56b815f08d90d1e01783470889109e3778a48845f2bdc295822f00b908460038b5282f708a4108817f02f6068a108c1d50422109c229424f849e173453b802914f1134605a89c2818b12b41a180c509a11c4e53e849114f11c3e540845b150d1c1e1d7866a8de7001c0f140f584c6034407a804c8b6b02642da85ba8b3316644a246ef847a2532372c23d12951b6611e89288d9b08f44a842138306060407e821302411b2619b855e8d83122c02446bb94f22a2c54b84bf118506f6000803d0ab206f40ea826300991ab60df8558845f08bc1fb4555830606040df818d0a490506162814088f7116c23d44a38aaa2a1215fc2bf12690dfe266837f0186128a2a4c5490cbd1a8e22d84fa8d3f11944ff456b86b62b3a15fc2bf140d14761b0834c84970c4c12542bf84961a7c15f856b0d450afe15f8a0685931a7c50442bf859227fc15f851c82770e6409d451d8a3a1ab235ccaf705111ab612586d901f1103623080f88593281c16489f9062e103450446a381f214462888a10881b2814505837114190b2636c89f914222834164840c8833123c07c4359883211841ac441991a2118c45a415d88320572177c2fb05dd1a7e22e8a0c8683106c45042bf810a177a144c5b30b7e0afa0a0c03f07c60a041fc808306c20a241a0848d02ba0acc0a0469781da2542282c50512611a56230840e8d272634231897a87430e844ee463b8672169a2bcc57912a911fe487849112251076386863b08fd09a61348456856b0e6c1f085e5083a0ad2346ca8308c22a621e0c68d08ba0f02346c6c11501199633281788d1702c44944685875a26ba33dca8309222a1a31ec63d14a6116c526467981e6198e24884248cb3099c4494649838e2422314c3fd0c52058a322c5730cb20eca31fc463083518f6231845f1529065e18081968c771244207430786b60c1a2e2c12f07c6048408e82a70bf9167e35b86388b2b149c37984fc8aeb0e9406b42d5823a165424642c587c60b542ba86b90b3d07960f2868b0b8908ce1628233162918e631d89d8880310044ec463786660cc447645db8076176a31ac3330845107e1c5841f07111896488848f121d188e2a68a4c8abb29f42498a7a83870bf40e1841f054112ae2ae8a84832f065c255461d8b0a1ab22fec26b050a17122f0cab712210afe17d82be80d301a424341cb8b7e173c2d981ca88370bf424043b986661aa2192c3e307120e2c1dc83af08360c9220fc3ab071a2d420e9c1d30d3d0e0e1c183af083e047223bc67309f211da08fc3e3023d092e1258a088ad30e5431a424b93f2092c18b851d9426116c506424b8496285435b8568849728244fc824b14160c5c36c8437140a0bec28e85fd1269147650583170db205841d582d5138a17b42c28a130a3a17844ff424b862e1b6421b85ed0b0a092c49a83658096040432983e307a60f6419e8551138a0edc059897105ae04ea125c06f0b7a0c5c509824b138a14744ff80b312e20e8c58384ad06ca0f6426885ef02760b5c2a84405880a0ca2125c3e307f2020c1a9859d04960bca2fec03b08d517860208450880f0bec20381608a870c042a1412d86a604b22efc71f1389101e0638406828712fc0d94077828601da2a4c54900f106b60e381ac835f07c40d745db8072292228ac515016202d44b445d5879e097c31f431186221222187c2510dde0c3a237ca2f11e225d423789f88b9302c44bf45c78a56002a2dcc3330abd16be2478a4e8b0702cc4914579891e254a2bbc0b313b515762498a868aab123c541454b816626420d0c1a1130514d605a89d28a3f0e9420445158c4a258a07ec18101fa060a288c48f141d138654784911515136e527849114a5135650784911425132622e8461152911ee27c847a894f1b24247849f893211fe05a89b888b325c4058899a88af1a344b34441935e02d44eb443f816a279221ec64513bd10964dc80b1131108ee11d897e882f261c1ffc0b1136d0f46537849314e10f0e19988f08213042453743c188ca29321d4c53b11ad0d6623288b6867f0cfc248848f15350cfe54b849315310c1654a849115210aee15d861d12bd0aee05880b512c90ad61ca833e822b00bc08a40af815e0b9214fc2b5078107e612c81f885130f8c144426981661c3a127c4610dc900ce0b78032848b11841d44239933202c44b74203839e0b020bbc0b51341059605a89a682a30f5c1ac4133925202c448e412b9376)) (q (ReplayFast.packedGroup 6 0x148c13e800a81fb004434a86bc809b004400586030026122c29181bd000210dc2e6804d1226235c484830711c9013621b8571087a1ac42f840018016180c0098523037a04ec0ce8001009902262dc8a728027004c07e8011083a004c07e80890022002c55a816d03fe07dc03780090bda06dc2588279081e1a7421e42799226243448485d90df106de54c8a83121e16e44f0416d94a623e44e985b90bb5022600980fd0022107400980890dc208f4334401381fa06dc00584a502da004404c84db08fe1b740f88013060906de008816d03ee002c25281b70463252c11e8a46836f002c252816d01fa026400881f7086e15c42e681b7128a024c46b41b7886e1734316862b08f9067e1a98137003706cc2db801b14a208f44aa416d85020c9209bc6d91355033e0ed819f01e2013429184c50dce05b400b81b71602144c09b80cf0696199c1c440018c420104000827906520d8438382e2827703dc09d401f8a46007a09dc4330275051e0ea801f82c6184c1d282310969002e00f80110016051c0248262828f002c044c0110c79002e00f80110502002c28f814714da00e453880030a4602245338567049f29ac48286ad058102265358a6d14e205a40df85a7065a17bc243808301120f24274814e828f007c005851f0072000c008814714f229f40e9ca7702d2159c0df863b120d051e0058523003e147c01c8011067e000c21b85ed0ae212c40a385670ab20c0c0df81d31186231c23d88c0828f1c6c0b485671186231c46081bf0c76220a005c2810a3e093c536801114e212445228a6b0ce617b427c85fb16060c8c533846d120a075400589d70d220f3c00c400b892217b458184370b9a06d429584f903c2051c1e481bf0cbe139400582c308ed0c8e140824f003e0144220424f8a3e00441278a7914fa26c45238673092210dc2fd80b50b9a276453b8a4714fa13e41d9890703aa078419183c90a3629ca127c51f0022093c19d867b04fe0c140c2c3310bd216ac2d685b70b96192c0c2831c86770cec0ea824f0a3e00442f684b10836230c46388c1117a11ec19881bf0abe051c44f433b8022093c0da84370bda14ac2b884b106060cec0e988c71182220c1228ae083a70bf40e9433b8c4622c2127c51f003e004412781d50646107401d84370bda1c6c58188b11186231c460889f04be193c00c432387c60782127c51f00220cfc008851f003e00ec21b85ed09621c6c45888c3118e230434e888283a7153430c890c81c70fe40418353065a0c52028c3e30095007e008801f01c6098a00fc01101d6007c1408051111e25244a586dd086e159c2b888d70ae62542028c01101d60a04071805114ca22e45388a6d14ce29a41ad84910a850146008805101d6074c38684e1060a19ec1b88331049e29f20e9c2810022014400f856703a629cc4ec8a7d0bb229da0e9c4370ae2074c1ad8303917a2a042b9890883a70c0c2d181d30a9e1ba2181ca6714e6074c45e429788061052149c9e908b6279a13cc5ef0e0205161bd848281c71bcc00f405181c6007e00f80110502291453889490d0e118c19d830314d9007e0288011028a007c15c88bb14fa252c53a819508c6072a00fc1450a3e004400f888f12ae1b7431f401f8a3e00440f8801f0c7a08f200fc4e1003e09fa108c4630479051600888b10c7a00440a280eb874a2bfc37b816301d609e41498612828b291c00884db0835015e00881e107920dbc23286cc80a30d5c28f80ff002202e410881f701320144191851f0022015c36e894f0772235a02bc51f00220d6c11e805708fd014626d8051052e05121abc00716510c8e53c8a7d0633252c181c491047909fe4618491118d026600881f70cf6109a028c82b09b6251c47e883514b622cc199809915ae168c0da843707960f341ab84d70ae21484028861904fe0c0c094414589b622340a28880852f0bf438c843706b615c430c88d481fb08c407e80ea829f29c4535814f14d909f630181bc84c7132438741b784c600f4097829f036d038e01e80e284cb2a644a981af13c1096e12d84ae841f1194199853f0dfd051e0f084ff0792051a0f0c12f00621bf428141d5845a07840c141cb83e2151a0a2c35b0a11007e35c853280230044140801f028a19bc31c85e50756162c1c6810908e205ea0a2c145010a004400f84a6828b004400f8145034713c453d41458022007c08984470502128c084817b027e18940a2848f0056230c55b8043093d00ae17d802b097213043254145888e0a04084817b027e189417d81a3156e010c4aa849906b607c435781451375068e1408109118a070c253417b951a123c545413f86660bec07781851591044e2d78a5080e315c42e6809280b30e3415089d2803f09f41d2843b15fe1bdc11880eb08120354149813f00b22cb2008c0110cde18e400883e10bca0eac2c58399071a19bc13e807106460cb42f8801f0cb901c6008866f05021102015c6b90911004e1ea8538802309f41408011010a159c291813f01d6004c5328a73120e0ccc0158a75129601c445d82970be5004e13e8011010a159c291813f01d6044c0bd802b03460d6c4a7895300e20bec14489550026223a0d1c56704fa0214291813f01d601c402b890f1222220c48582fd0396004e261801280af0ccc02b8315117d05ee04286bc822709f400880850ace) (ReplayFast.packedGroup 6 0x3206fcb29002e179a06dc0db08ca000406f862d02962aec55b8949123a254c2c8895081bf068c06d8ab703ee04240bd83710af1036e0e5846505460e9c31681c30012011455b824301b607bc1ca80df12aa0e2c26683ab0af6131a0e5c1a3038607dc2328ab704860e5406f838b075615e40bd8501085e16f42c385f90a5e0fda0e1c465067e0a8c25b862d001201140008ab701b607bc48e895112ae13e41bf8954836f0f2420f4143836e119400081430386261c4c08893030a25fa0e1c0010396087c23282250212070c105c0b30931072e23288c1118622e42c885710ba223120a1c143000226044498961130a1c144c541438002099c0e58143043d06de0db800104162612112c4370ae202c44d7854d0d322a420f3c8c1118e230c0f388b8841706dc05889b4836f082c00084651302224c4c481b71315079e19881e68417119410582b5067e0a8c0d984b7097e1aec4608225118d0ad6000812a84fb12440794279800203920afc00113161b2c38b8960826f00040588269094a04da006c00d01470004113400d800203940518001001a0f040f18279086e15c42e6815f12fe08644c3415f886e15c40af8a6b05962a84548427980ae078c00082791302261c007891d094a09a213cc0570782028c0f183ff000202cc10f800f04f21bd4252857884f3278c53784a5027e253a0f1c0010555028e1e08057001a000407280010146078c13c815f130d09e60f180b302be1b3425289de83c7078c0fb80b304860e3413c8555001e087453d8a7905b629d213cc579094a12620fbca91091e2a4a0f1c0011312123c4c540a3921a1894488823d0146001446b400d80ae00340fb8001046207e40f184db12f6293c529813b949a04ec522423192122a1c4c1867b14ce2a0c09d8a8083c700040fc8231131a29f454c8a95001e02cc4ab84a503c508c600081f904f20ccc3318231061a2a441c7898684f3007c132c23114d507e646d8913121e2434482859b03cd0036006805709b607dc5248a4711f2294c52685990d9212944e9400d80ae07dc0068a7303f229e2006c00104f206d40d9852b092a003425280e5084a09940f180b3131a1b244c3400d847a235c37781ef0d9a00344ab4279800211fc33d8305001e1b74252870d0baa1942007c35b001d0996489890b121e242448688e50b8214bc00e425f92da116c4b5424f839a15cc32285ad09be1872122c60d08160ba20e8c42d03a20d9a118c337029617b456b85fb0b0a0912112c4f906fd084e24884f908b611320f3c38f09220c320e9c46304be124455541479206124448040df86920f6c06f83090e21018e17482e70616154202bc05700c5047e08f821280af000402b81470476072e1a2800102f604ac2478a790e0a26e20b6c34503a5051e0b681cb028e074c000822702da038c0a1c00101ca11940958143131206dc4c241438162050c4da41d3856a162a0e5c16d00ae00040e9823b039625ec109804c839718f40008211042614142aa81e702fe063429281cb0c1607341634211807608441344213807e084625683e30426079c112850f0241074e00081d3044d07e653b8907001a29f20e9c16d03a507be541862d12a5074e000842503a603920f1c8e513be00344f241d381e60aac0068416836f0654384419d816627820b6c345028f015c000823a82770e3c35140fd816619bc4ec405780ae038e000821e80af018c02b800101c603f42238909030a243207ec2fd11b602242d440eb800209a2071c2fd00ae111c00080e3083e0f2456480e481c70bf4000841f07c609a2044c3e3083d015e071888301c6015c00080eb011222f423283330d5222fa044c66f0112224a075c8b101c7015c07183c10835038e000866f04d10266337804c80af000402b809911060d644588893117a0ccc07188c0814319cc1c780a081c713ec31381cd0182033e26b80548133015c0fb841a80af015c03140898166227a031c0010cb1015e02b800100c6038c231869301662792031c05700c60004008803b047a1412031c03f0021015e458800101c61a6a026c0b313a5004638d843680172cdc2b94001802203ac14080010016007e538849114d9002e000800b00220a04538801f156e033c522846303f1007e0088281000229c4482804d14ce015c291801f14da093c01e89d7079e2b84535405785020004522828100020134533801114e21184005823d12921294220404d850200040058603009a148c0de8440809b0a04000800b03fe25240088a710422291200dc91311ae06bc4724001801600441408001156e051c06781d50036013436e867b0e26136c0f8835b00ae0434386405783c20f242a483ef012e07ba026c0110502002c00080cf003607dc55b823100220a040058001019e006c0fb84370b9a01340a38ab701321c5411e893112ae17644a8404d80220a040058001019e006c0fb84370b9a07540a38ab70132015c38a401b850200440058001019e051c55b863d003629f4523831914f1006e0008011028e0cfc008828100160004067863d006a2adc09b81b515ee006c1a9861706560c9c326832d073203dc069806302fe063455c86a91519004e1328a4e8003002c30180110026148c00f800114fa241c53c8491037a276404481d303c500060098011003e04ec20e813b000203f4026413b8026))) (q (q (ReplayFast.packedGroup 6 0x12941d585171141025e000851080ef04bc2f68585086e008c0f8853d0b1206fc12e80650cae025c03b40998a9627ba044c07f014e05ac08e407383220bf437d807280a7052c56e85ed0b0a10dc2e684bd038e066c284833300a6015437f81ad049a05e40c78355013e041c1f8827b0a6204a202dc1c70666015405f81788053000401482bf00b62524535861f032629a202dc00100520afc044805b0dda0a0420b408980b600a400082bf068a00cc182861f0326138202dc029050204ca025c343006a1012014c029068a012c0008a0500660f440158a69059e2412025c001140a00cc1e88a6700022814025823703220b34535404b80022814019826514e100ae02581010c2e0f641e981df072e0e1c1de8290805300040148a6f021228140da8aed15ee14ac015823703222ae44d7402b8002281401981a7038e06b41268691094a22e2014c02903fe016c329828100020c5c015405b80020d9202bc1b515da015c0e3824d04aa05e202bc00111060bac0394029805200cc19f82810002015c2528ab70a6e056c16783a080af00a4019833f036a2bb40d98281061e1aec36580b1009b11d40c989b480570cfc32c819103360aaa014c281004b1164000c0010d6e03aa006c6e31519000613c800d0002261c0128029000200344c0897f066226141b8891d156e224c365831080530004006802512fe260400088db130e00040148984801b09e4071800d0ace000401280b10056089c55b8465009900ae2b38001044e02c4232802b135d0136494822f001d00ae44c89b5083600ac4dd400f86b616fc2e783e70a0100360718279016226dc012800f03c61174058800d000226bc026813f0741013601e808502a2000c0b481d9037a0e4c115825b0b25003e012805703c602cc0078a4d0596277c252895106b6061c0f8818d0b1e1152007c00104d200942cd81e300ae0f04252868b001e0d6c2948a450a9e031c0134025868a0036006802500022602006c00d004a00044c4400d804a00044c3804d00b600940068001008225fc04484eb13190226248845b08a2261202dc0250002016c4c44063867a0edc031405b804a00044c3800d020604140df832d004a00042d3816d13190136000804d004a2622026c025000226040128001130600940008987004a00044c2845d004a057a014c45d027d00960068567005200940068041009a29e45488a8b02462a6422d845101660282026c025001a29b40b3810301320672023c4a9029100a60148025001a011c275838f12162a2427086a3151d011e006802514d22a24081810502da0cb40df85a7151d00a6044802500520e3c4838a7706720b7407e804c80530e3c006802500820004091849b05f615c402d835307f217bc1a6813907a60cb41c782d306a210d41bc837d0d4e19840148127008e27942d389de80532434014891281470f6428e4089801a00940448a65020604140b6832d037e29f42d38a7681330f8c2ce8384811300340128001016202cc044823b03fe05044ca4089809213ac000808901321adc28a40998206041419681bf0132028c46085a7118d028e0ca83010a8102664ab85a712a10226482890d020604140b6832d037e169c489404d94fa15c40144025801a00940ed80010306143c2fb81bb046900960068001004a01340ce80850d1a2a645418a6d14f22a44331854f08360d6c0f384a512a501360268025001a000411880850aed01360758001001a0214131802503f2013413e84370ae2164411d404d84c60b2c53583050e0500963758025001a02140008401001a009404280010112082c0264089822211742bb404d810a06cc21b85b70b9a15dc17080850a0a122c1218395073602140e8806d0a0a021432a81fb06be05642fa8091078e086c2414025801a0cfc0128a73120e29f453b8ae105820f3c0df89d902d22caa012c263067e10dc2de8025071a0b9c17482f506f20bc41a783ab0cd500961ff800d000202c44de8213043a060c0df81d9048a0db410984f90b4e087405e80bf065a0604338802505c90036044800d000225ea006c089148e0034044804d006a038452285d309b618f42288a4a809b02240068099011223e4527800d09b6294c09d8001023e0132050c6b70e1902260448001130e028c4c08001001a028406d85d31319036e000898908be1244000823d123a00d44bf801103fe224a050c00d014200043378456814700340b680890002261c06d80a18002117c4c4898d092208f448e85ed0b0a015c46d84a504e61afa044c00d01d2174c051800d0c7a022453c8a7d01421244196823d0202252a044c63d001a03a40518089047a02cc21b800d006a0b4c38d845108d602944ee83f9094a067a052c89f00a2165a044c2d3000202cc38683e301120e2c1c482fd0cfe09fc25280a481d3028c00680e9120e29dc53c81cd06720e3c36280a113b219bc53e40e981460034074863d08be19bc088c0b313bd03a600680e9026e015a074c33f02f60f8417d841e8147003405180db14d6117c074823d1292012c1e483e307c21a440a740e98ba6007a06dc0e10019028e000823b001a000408f819d001a05b431e8001023e028c059870a814708f41088504801b028c006827880f311942f685cb03662bc42b5814d06b611f403c807b065a025c08880e9163e2652006c14301b6) (ReplayFast.packedGroup 6 0x81c149408d800200a418b8023003a0024140808d04be01240a0408d8052024c1a2806f08b601e400e819100020c5c35b89f513ee025c4f7406f803a008c014804100f20efc049871b0322000418b808d00de0a4c1a2809513e627b44f88097897e15b423a406f8052008c00e804100f20efc049871b00de02cc04ac281011a024c011801d0052010403c83bf09760644000831700120124034865b131e1c7446e409394ee0004014831708b6023426889ea811b00a40118041040d01a602486170c5e0d0c056806880f300040148023003a002402482be805300a4131800100660b2201ac3bb0511007601a801d04c501de4d4845b134d01ce4e8845b139901be35b868f137d0076039807708b600744db80b1130e01ec037407380ee116c039841680ef01dc35b8035087d01de01a89bc80e7007401a80730502008c02080a3008e103a039c45b136e116c00e802300820a04051804700df02d44ef404787f20f8c041835d091a04c41a8401d806a098c011803500de011c32a81fb06c609c400e406f8092008a01ac03500bb13ac011405780020c5a01ac035000200a60148a28806b008c01a8033114200cc24582be806b008c04286430a6d00a622e8a2c8047008c000863d00661a7c011800108a618f2011c023005200d2029c569070d00d623286f08053008c22f84630052290c33789cc8053008c22f81648047008c0bb86b71391008e50e845d144100761b18094803702cc4e7400f801e007401a80290036014c02b8a750cfa008c4a54053801e00744838035003606d42958aed00a600cc0d3805d129601ec15c858880bb0f142eb8a7680af29e40198a7d130211cc53b401d806a006c0da852b00a6003c0198a7d038e14f400e89d900a2252a029c00f00a629ca011c00f0045014e007801b006629f4014803501da29da01ac00f003600cc2ae4023920e26c410f80b5014e276200dc00f00270004503400f8052025c0078013006a006c01180a504d1008e21b85bd07c60e241c5838d07560c3401182f2803717b42c2803309020bec35b801b038e14f44a740358052004c007803b0022120417d803b0139004e0148097001e00cc009803500a607244a880f9150e01dc0724053886e17342b8853d129a08644a84035806a14f407c8648806b0ea44a640138052025c00784370b9a15c420d8013156e22f410c88c0802701bc00080130a6e02cc16885ed0b0a00cc555801d058e014c5434013894a106c0378659110622f405c8052801f003c04b8013006a00cc36880b50dad00d601a820680470cb409640138046004c00080570a6e02d402e86410c5226ca02ec0b30a0a027c4c14057801e004c04b805707fa058c097841306ee0eba02bc03301e6124c0954023801e004c0148097004600cc01540238066008c1fe8163014e104c55b856307d1008e011807900e5008e55b8658801f00a404b8013001e015c0b183e3004619d40b183e300ba02d432084dd136901763908930804700cc01d8ab50cea071c0118073118d008e01d8ab50046093c21e405784d2025c01480130d6e003a011c899016a227a007c4970066008c05c81630792015c007805d0955015e0118163079202e424b8057038e01744d980b513b6129445e807382ea023202ec1c71592083c319836b05f20fd413a810700b713641c840578066244c2498910801f242446b81f1001e0b442e34023804600cc36d40238556008c2b785710b9a02c404989b28047071c019817909560ccc02d80c30ac1004e01480970066008c05e843702962b74009805700e60174052c07b0cd21bb421e407b806a04bc1f182d480bb00d40d381ff113202d42e2889e80af025c01480bd0046015c02e80798392105a02bc013006600d455b8011118e230c44984731181004e02b807900f617b42c28033034e004c00d81c70a7a255c0e9893080f7052c56e807b038e05e410e8083065a108a03dc8d705a214f203cc03b00de10dc01982d3156a004446388c31106071c0e980a508d5015e02b82d100bb052c56e853d0cc9015e02b8009006601bc028814b15ba17b42c2805d038e06b40bc82210cd9017646d80b30df1008e0148097006602f421b814b15ba01740118079150e01dc4a6802f156a01cc45e40778bda16140d789db006201da03cc029012e02f4019800100f614dc04f807880f700a404b805d017a008c019803100ee01e603c869712ad01e6014809700ba02f40a58add086e008c0398033156e231c07688c08047052c56e85ed0b0a00cc0118a871212071c29e824d003a253445e84a513b5008e05c80330046014c48980ed121901760148097017a01744c18a8308ce2a0202ec029017a025c02e81b3154617b42c2807b026607c429e85890aae06fc03c407b80522adc20d8029012e00cc16981e7112501760a58add0342031c011c1b3154617b42c284370b9a008c2de81f10a7a0d6c2b585bb08fa16242ab805d0aca07140e0807b07da104417c82f7053209243d387a30561031e0a58add086e12f4063805b00a5031e01982d303f102f604b8033067d027e1ad810c812f025c00080290bbe0afc2528340812f00042ef8029012e027c0128001057e029e09784a50ae9027e00082bf09aa0c5c5048ab71142061450640978002092c014800111d2025c5048333004a177c00082bf07fa)) (q (ReplayFast.packedGroup 6 0x8e0038001057e00e455a80230026003445088e905fa021a011c0070002000c2ef400d800e0004014806b0052003402f834500ae001c1408041017a0eec4c28a8b0046242a02bc281058a015a02fc00d0052010400380bd00be0eec534405f80520034020800700be01fc35285f080af012c034400d80520104003805700be021401a800c810b00a40038057010a007c1408678810b00a4003805701070d141e8407f80f216dc1fc808307c60d4c19682f303da036a014c007005200cc2558029150202f4576800714fe064c27983ba805300a400340778006042a02fc59f14e5012602480068027004c0034053800614da01ac035000d005e00b8b24809302bc0648078808f124403b4023800e015c05980a1015e2b7435a8416803302bc56e81cf0672041c0bc84a101c10056478800312e90026453857d1455001e513804700fe00240038a2900c2006400a8389073612141a280230a1617d2011c29509dd005604281fb090a19541e484ed07b601241d5802306a6025400a81a500be0452011c02305e500560fd84850caa00e42418095042e0052024c4ed070e014c1d1813d068e0d7c04a4019800e28a403f80610caa002400c83a3160e035c1c38117052d00661a28a2f1466124405e8aed011a16f40568b03000e28a403f8061090a06fc32a825d03f6002404583010a32048c1d5838b0792006407580490a0e154c04ac4830436024608c8090811706fc0038a2912f22c944fd81db11ea0b0451f407f800e28a403f8061008f011c512408981160b6203fc039156a229a023ca2b008e24f424281bf000e28a417d80890512107c57683c90a3201fc055808b8b5a172c04e4089800e28a4023893d05f6021c0448ab7114d0226245887e810f06dc084407f800e28a419883c30093076c4fe4047800e28a40878a2c801703fc19a842e800f026402081fd1466001c1408047144e002c51783fd075628944788a2d086228aa005c491144a23c45168a270016229a023c0070d06010455a828100fe011a003c087008207f43698567000e2ad415f800300920e6406980d5051e09b410e81bf0149021e00380f70093010405181df0651001e024800701e101fe214842d07be133a03dc001145101b60368a1a80ef022c05740739346003c4d5406d868a28ba035c6c1057d019e17f88a680cb000400789fe80c30d14517893d022228c2021c28101b900c60078a48805b02c44d240239586026a00ec00f144d005e57680bc802b1acc2d08444800704bc0188b29000619bc1f1807b0a06047425282a70bfa021c1a64003802a00740aa85f5025e2ca4001839f0732005400b801d02a6179c25283a502321954097802d035208a401180d0805b08cc0f2401d806204bc5948003073e0e6400a801700ce179c25286570a8a0474156809103620a942fe40178062022200ac00307320e7c594812f0062010c1ab801d002e019c053801501520344036828d07ba140c08e81e1055e10840d88700802f000c1ab839f0746007400b804300c200b41a5838100d60dd40a2402d874a0e6409780310cae047414383dd01b201940eb80f5019a00b2035c06b0cae0a1c15281b104d501ae33b842d06950076018800307320e7c097801d00da0f741c1838a802f0d5c097801701be05fa00bc03106ae005c021800307320e7c594812f03b601dc03583dd00da02a4033864706f601cc32b8677025901ce15482a50905019614386c704d5007630a837d09fd000e0018065003a149c1fe816305ae104c1d74003800613f409781db16022bfc11684ff00e6110c273400389fa149c12b8b29025e00c403f861509fe000c1be811d03ba0e1a03fc07f025e035a03fc2a109fa0a340f083d707ba149c594812f00622adc00a80f700ce01b4104837b00d60a7c09686570552120a035c26b0129000e09780310c2a000c03f806b16220adc215412d8702120a053c12f0062019c10a84fe80cb13f429382571652029c2ca881f050a07ca001c0310c2a00540014017826a0af415981a9045a05f40328017000500760188595025e13f415982850129003e00e800e824f00742b54123803a10e2005c01d0015004600e8010823f0074314411b803a0bba088c01d0831043600e814c81f3007407c40b7803a02da084c01d1591041e00e84fa820b007429d4103803a13da07fc01d08f903f600e852c81e700742e840ed803a2aaa075c01d053903a600e86c281cb007435440e3803a0582070c01d0515036e00e830c818f007456b40c3803a168a05ec01d036902be00e814a815b00742f640a5803a0da204fc01d08f1027600e831c8137007418f40998d6e0aea031c063003a125c24781b515da2864140846e80c7028c3608063015d025e00e81cd0d860b742d6849d0b0a163429081ab0d7e026c318829b03e90256090815d0235024e00e8250811b007421b4079803a06ca03bc1d503c101ce2fb86e7050208d2037c01d080d01760008033057d00a60008a088047095c12c8180803b00a402e801d0052008c35b80728047007405a8076803b0254140808d00de116c049801d00f20644011802900820efc000831701fe12ec004804900d2160c05980990e3a237a04ac08d00de116c00e80230052010403c83bf01261c6c00083170d55023600e80230052010403c83bf01261c6c0008317011a) (q (ReplayFast.packedGroup 6 0x44000802b001200144738a030016280414082388033009c00c8029000a274c00f80b3050225ea013c02f002200cc0028035094a009a01ac051005e0044019802900560024002803511f6295c52c820314a900d60178011003200ac01980290012001400588ff028e156a017c019068a007e0148009003d00660148018805700a40028a4c8053003c008c043145a002451288f10016004a004c005156e0044004800100f601cc0218a2d00520cc4512400980222adc0228005005628a450c8a2d13f207240048a25068a28bc00e8017002900260028a19145a072419880088057004455b802b092e00bc00280310026003c52688b102261534522402f956e00140328033004d00ae0088005000e003c5274011805e07f40158101065a194c55b8005067e01cc0098029001e291400888b08053004c51888a7144a0eb428b4023801e008c51689750d4228ba010c00511f2002c526401f800a2934522801f11f100660028a46801b0014036400b803e073419c800d0b4e002c0078a3300420f9400f800d0016003c010801d0031008600789ca8033073419c85a70c4e03b4083801909ae09741c68055054204945198121000200dc15f401f801a125c005801f0792008419c8005018e1b3c02c84da8043007c0058034803f0e240068339071a0b742b880f3000a2942006c021001a0014527400d801a0e741cb80210016001401c82fb13aa007c0148a5d071600fc1234039803e0084005841f006b001401a83e3149100d600289d2801b008419c800b001a0e241c383c9075604240778028801b00840028a4f05f6002c0028389001a2752014c00514ba0f8c4ea40218672073401080290d12015417b82fb093a12f42c385ff0a721afc1d9809f04ee0fcc10082050c0e2cf427184df015900a60108339001600a41d985ff0c0215c429582d90d7e0be413a8034805300a4060808080530a0c0e68339007616340148039020500ee1418339093a16b401d402985060ce4014803b85b200e617c803581820fd402d402985060fd419c85ad0b0a1afc26f80e50c62183c03e80c1025100860e6833900160b7407485ab0b5a16cc2b885b7093a16142588aed0b1a013c02a85390d7e0ecc106837305060fec14d80350052137c00780e50c62025c58486050c1e184430480cb004201f42bf85dd00ea04a405880bf01760904137819904a6134c1d883b505d900a61418028806b0a0c07e802984c2170a012c0051355004601d8010802b001400a8024804f0a040078a5312f622c45278191008d00963408072803f0c4c003401d891e28c2006c3e3000f003400e801f000d008e00789f8803f007c00780dc803f0d140078a25001e10ec05c8015146601c407e8a30800f00740068345000a089c21d8003000e001447c86df020900760028a49001e28a2006c00d01f6000415d4013800a0074523400d8a6e002e00280b500e5001e5228005804a00141a28026800b008c00f8005001a0d6c009811b13690016002802912a100160038001001a0c4c00f80290016190429b803d004a254c1a28005129200d44a7400b803e003407c800b000e0014019833f000e001401980828017007c0068331001500a601c8025003e004c00289b9068a26bc01a89b4804f004c4dc4025800e00040068313004a14dc002801f002600cc4de8491079e049c494803900922ad444c4025804e000c00280250026001c019800d137a23842488104804f00940028013004e258423389b6804f001400980070066009a012c0050026001c0198025004f12444de4025804a00140098007015e2b740268960804b0a04011c013135d007e4d88013800e004c00f8005001a0c4c00080b50a6e00f40528079037e2a8c24281b903d6062c2c080e714f604344aa401f8026001c002800d0626000405a80b10a6e00f405e801f0776261200fc007000a00040068313016a14dc01e8013003e008c05e83bb0092000c012823f01ce29ec462810d094a2552012c21d000e024c0b880af0c6a242a011c00700260014537823f016e29a200fc007000a0d1414080b1000205cc095898903120b7a009c0250046004c00f821f000a00e401a401f82ae004e012801f004600e40068313000e00040b18ab50792004c53a88bf05fa042405a80531215004e00f81630792008c01c8ab5004a004c006831b02120c840068313000e000403b890c804b004c532801f004600e40028a69004a0ff41d28ab50756132c45c40258026172200fc007000a00cc1828013003e008c01c800d08d20efc55a827e8047004c00380050066003401184970922007c36e8a7d021e2a52011c023004a001c00280330da900960038005006615740068013023e08ec058810f130d008e0098007000a00cc006801f0dba29e40878304802702c40038281000a00cc00984911319004e1408345131100160028007000228141408025000d00160038001057e001455b88a1001a001c000801306622832009c01305fa107c1e4808900190016003800100260afc01c81fb0bc6121432a800d03d218dc10a800500520bf418a841f06a60242002c00700020afc242803903f6178c0f48215001a18dc002808f06a6030c0038001057e008c0068637007212140fd85e303d20854002808f06a606fc4748971141a009c06080cf044500a600380011141) (ReplayFast.packedGroup 4 0x1a0024005805d000a1b7c001800d002600040028007004229141a28281149e005c4bd4007801600040018013017a2bb41268005001a22c4003804b148a009403f8534800f0044006800b0026002402e8005000e294c2068030800f0034004800b00ba001426d83450022004c0078031021e2912001c00d004a0014001800d0a69000e0078001039e0044006800b0026002402e80050d6e001c00184db01f1000e35b800d000a26b405888ff000625f2008c005001200344a2400f800a2934006c00f001728b4513800b000205bc00480050022287c5118a1b001a123c0578449032e22940308a290096018a008c009127a002c000816f002202f45768a251462019c1a28a2f004603e451480c500c5004600e8a2f068a2892005c009127a004400a801900160bec20f8a2d021e28a41f183e11466124c00d400b80320054004893d147e002c08788f51452174c51984931481006600a806f145500560168011944e28b400580148003007c00482bf0002289400482bf000200a40038a2f1452009c00c893d12ea004451640298d6e002415f800100320aea013c01900120afc000832e803f002415f80010085006600482bf0002010c00080fb145e001400e8073144a289c51883ad01c628aa008c5eb157a1642004c0190052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20258 : (runProg 6 (evenMask 217) (s20258,get4 s20258 0) p20258).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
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
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [15] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 57] [15] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  intro h9 h25 h50 h66 h75 h89 h105 h115 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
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
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u51 := (R u115 Z2575 115)
  have u116 := (R u119 (R u115 (R u113 Z2602 113) 115) 119)
  have u123 := (R u119 (R u115 (R u113 Z2612 113) 115) 119)
  have u99 := (R u119 (R u115 (R u113 Z2613 113) 115) 119)
  have u83 := (R u119 (R u115 (R u113 Z2614 113) 115) 119)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s20258 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z6306 u25 25) u89 89),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u32 Z1210 32),Z7502,(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u112 Z2377 112),Z3817⟩,⟨⟨Z332,Z6719,Z332,Z332⟩,⟨(R u32 Z1534 32),(R (R (R Z7707 u25 25) u89 89) u118 118),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u119 (R u115 Z2832 115) 119),Z4993⟩,⟨⟨(R u9 Z619 9),Z6979,(R u9 Z619 9),(R u9 Z619 9)⟩,Z1828,(R Z3206 u118 118),Z5416⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z7239 u25 25) u89 89) u99 99),(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,(R u112 Z2076 112),Z3517,Z5956⟩⟩,⟨⟨⟨Z184,(R (R (R Z6406 u25 25) u83 83) u89 89),Z184,Z184⟩,⟨Z1327,(R (R Z7573 u83 83) u118 118),Z1327,Z1327⟩,(R u112 Z2436 112),Z3855⟩,⟨⟨Z379,(R (R Z6795 u25 25) u89 89),Z379,Z379⟩,(R u32 Z1579 32),Z2965,Z5137⟩,⟨⟨(R Z669 u73 73),(R Z7048 u118 118),(R Z669 u73 73),(R Z669 u73 73)⟩,Z1899,(R u112 (R u96 Z3310 96) 112),Z5664⟩,⟨⟨(R (R Z1037 u83 83) u116 116),(R (R Z7320 u75 75) u83 83),(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,(R u105 Z2170 105),Z3615,(R Z6052 u83 83)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z6502 u25 25) u89 89),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1386 u25 25),(R (R (R Z7621 u83 83) u116 116) u123 123),(R Z1386 u25 25),(R Z1386 u25 25)⟩,(R u112 Z2484 112),Z4737⟩,⟨⟨(R u9 Z466 9),(R (R (R Z6834 u25 25) u89 89) u118 118),(R u9 Z466 9),(R u9 Z466 9)⟩,(R u96 Z1650 96),Z3015,Z5252⟩,⟨⟨Z723,(R (R Z7101 u83 83) u116 116),Z723,Z723⟩,Z1955,Z3373,Z5713⟩,⟨⟨Z1096,(R Z7361 u75 75),Z1096,Z1096⟩,(R u112 Z2279 112),Z3654,(R Z6108 u75 75)⟩⟩,⟨⟨⟨Z289,(R Z6570 u99 99),Z289,Z289⟩,⟨(R Z1489 u25 25),Z7666,(R Z1489 u25 25),(R Z1489 u25 25)⟩,(R u49 Z2698 49),Z4861⟩,⟨⟨Z519,(R (R (R Z6921 u25 25) u75 75) u89 89),Z519,Z519⟩,(R (R Z1759 u97 97) u114 114),Z3115,Z5357⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R (R Z7177 u25 25) u75 75) u89 89),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u119 Z2017 119),Z3454,Z5809⟩,⟨⟨Z1138,(R (R Z7441 u25 25) u89 89),Z1138,Z1138⟩,(R u105 Z2338 105),Z3761,(R Z6216 u118 118)⟩⟩⟩,⟨⟨⟨⟨Z141,Z6318,Z141,Z141⟩,⟨(R u32 Z1218 32),(R (R Z7514 u25 25) u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2387 112),Z3828⟩,⟨⟨Z345,Z6731,Z345,Z345⟩,⟨(R u96 Z1548 96),(R (R (R (R Z7718 u25 25) u89 89) u116 116) u118 118),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R Z2865 u55 55),Z5022⟩,⟨⟨(R u9 Z625 9),(R (R Z6984 u25 25) u89 89),(R u9 Z625 9),(R u9 Z625 9)⟩,Z1857,(R Z3235 u55 55),Z5476⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z7245 u25 25) u89 89),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),Z3525,Z5982⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z6420 u83 83),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1347,(R (R (R Z7580 u25 25) u83 83) u89 89),Z1347,Z1347⟩,(R u112 Z2472 112),Z3862⟩,⟨⟨Z392,(R Z6808 u83 83),Z392,Z392⟩,(R u96 Z1602 96),(R Z2971 u50 50),Z5157⟩,⟨⟨Z694,(R (R (R Z7057 u25 25) u75 75) u89 89),Z694,Z694⟩,(R (R Z1922 u97 97) u117 117),Z3326,Z5671⟩,⟨⟨(R (R Z1063 u5 5) u17 17),(R (R Z7331 u75 75) u83 83),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,Z2188,Z3632,Z6062⟩⟩,⟨⟨⟨Z262,(R (R (R Z6512 u25 25) u89 89) u116 116),Z262,Z262⟩,⟨(R u32 Z1418 32),(R (R Z7635 u25 25) u89 89),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z4760⟩,⟨⟨Z497,(R Z6842 u116 116),Z497,Z497⟩,(R u96 Z1654 96),(R Z3025 u51 51),Z5267⟩,⟨⟨Z739,(R (R Z7118 u25 25) u89 89),Z739,Z739⟩,Z1968,Z3384,Z5749⟩,⟨⟨Z1102,(R Z7411 u83 83),Z1102,Z1102⟩,Z2295,Z3663,(R (R Z6126 u25 25) u89 89)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z6600 u99 99),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R Z1513 u89 89),(R (R (R Z7691 u25 25) u89 89) u116 116),(R Z1513 u89 89),(R Z1513 u89 89)⟩,Z2743,Z4891⟩,⟨⟨Z531,(R (R Z6948 u25 25) u89 89),Z531,Z531⟩,(R (R (R Z1763 u66 66) u97 97) u114 114),Z3131,Z5363⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z7192,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u48 Z2039 48),Z3467,Z5828⟩,⟨⟨(R Z1147 u118 118),Z7452,(R Z1147 u118 118),(R Z1147 u118 118)⟩,Z2345,Z3765,(R Z6240 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z6340,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1232 96),(R (R (R Z7520 u25 25) u89 89) u123 123),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u48 Z2405 48),Z3832⟩,⟨⟨Z350,Z6745,Z350,Z350⟩,⟨(R u96 Z1558 96),(R (R (R Z7724 u25 25) u89 89) u118 118),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u49 Z2898 49),Z5059⟩,⟨⟨Z634,(R (R (R Z6990 u25 25) u89 89) u123 123),Z634,Z634⟩,(R Z1870 u116 116),Z3264,Z5508⟩,⟨⟨Z992,(R Z7282 u116 116),Z992,Z992⟩,(R Z2159 u41 41),Z3564,(R Z6012 u118 118)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z6452 u25 25) u89 89),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1353,(R (R (R (R Z7586 u25 25) u83 83) u89 89) u123 123),Z1353,Z1353⟩,(R u112 Z2476 112),Z3869⟩,⟨⟨(R u9 (R u1 Z408 1) 9),(R (R Z6818 u25 25) u89 89),(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,(R u32 Z1642 32),(R Z2995 u121 121),Z5186⟩,⟨⟨Z704,(R (R Z7071 u25 25) u89 89),Z704,Z704⟩,Z1930,Z3335,Z5684⟩,⟨⟨Z1070,(R (R (R (R Z7344 u25 25) u75 75) u89 89) u99 99),Z1070,Z1070⟩,(R u48 Z2248 48),Z3639,Z6072⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),(R (R Z6524 u25 25) u89 89),(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1432 32),(R (R (R Z7641 u25 25) u89 89) u123 123),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2648,Z4775⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z6862,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,(R u96 Z1658 96),Z3061,Z5284⟩,⟨⟨Z747,(R (R (R Z7123 u25 25) u89 89) u118 118),Z747,Z747⟩,(R Z1976 u118 118),Z3394,Z5765⟩,⟨⟨Z1116,(R Z7422 u83 83),Z1116,Z1116⟩,(R Z2318 u41 41),Z3677,Z6140⟩⟩,⟨⟨⟨Z308,(R Z6624 u123 123),Z308,Z308⟩,⟨(R Z1517 u89 89),(R (R Z7696 u25 25) u89 89),(R Z1517 u89 89),(R Z1517 u89 89)⟩,Z2750,Z4919⟩,⟨⟨Z590,(R (R (R Z6960 u25 25) u83 83) u89 89),Z590,Z590⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z3153 u117 117) u121 121),Z5374⟩,⟨⟨Z894,(R (R Z7204 u25 25) u89 89),Z894,Z894⟩,(R u48 Z2048 48),Z3496,Z5849⟩,⟨⟨Z1160,(R Z7480 u118 118),Z1160,Z1160⟩,(R u48 Z2352 48),Z3773,(R (R Z6258 u75 75) u99 99)⟩⟩⟩,⟨⟨⟨⟨Z174,Z6398,Z174,Z174⟩,⟨(R u96 Z1245 96),(R (R (R Z7567 u25 25) u83 83) u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 Z2431 112),Z3847⟩,⟨⟨Z354,(R (R (R Z6768 u25 25) u75 75) u89 89),Z354,Z354⟩,⟨(R u32 Z1573 32),(R (R Z7731 u25 25) u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2950,Z5068⟩,⟨⟨Z660,(R Z7006 u99 99),Z660,Z660⟩,(R (R Z1893 u5 5) u33 33),(R u48 (R u32 Z3284 32) 48),Z5624⟩,⟨⟨Z1012,(R Z7308 u75 75),Z1012,Z1012⟩,(R u105 Z2166 105),Z3586,Z6036⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6474 u118 118),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1368,(R (R (R Z7599 u83 83) u99 99) u116 116),Z1368,Z1368⟩,(R u112 Z2480 112),Z3878⟩,⟨⟨Z459,(R (R Z6829 u25 25) u89 89),Z459,Z459⟩,(R u96 Z1646 96),Z3003,Z5213⟩,⟨⟨Z718,(R Z7089 u116 116),Z718,Z718⟩,Z1943,Z3352,Z5702⟩,⟨⟨(R (R Z1091 u81 81) u117 117),(R (R (R Z7350 u25 25) u75 75) u89 89),(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,(R u112 Z2269 112),Z3645,Z6092⟩⟩,⟨⟨⟨Z281,(R (R Z6532 u25 25) u89 89),Z281,Z281⟩,⟨(R u96 Z1456 96),Z7651,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R (R Z2652 u50 50) u51 51),Z4839⟩,⟨⟨(R u9 Z513 9),Z6891,(R u9 Z513 9),(R u9 Z513 9)⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z3103 u116 116) u123 123),Z5312⟩,⟨⟨(R Z773 u75 75),(R Z7131 u116 116),(R Z773 u75 75),(R Z773 u75 75)⟩,Z1988,Z3433,Z5788⟩,⟨⟨Z1126,(R (R (R Z7435 u25 25) u89 89) u99 99),Z1126,Z1126⟩,(R u105 Z2332 105),Z3741,Z6160⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R Z6680 u118 118),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1530 32),(R (R (R Z7702 u25 25) u89 89) u99 99),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R Z2757 u50 50),Z4942⟩,⟨⟨(R Z614 u75 75),(R (R Z6971 u25 25) u89 89),(R Z614 u75 75),(R Z614 u75 75)⟩,Z1820,Z3163,Z5394⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z7221 u83 83) u116 116),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,(R u112 Z2067 112),Z3505,Z5870⟩,⟨⟨(R u119 Z1189 119),(R (R (R Z7490 u25 25) u83 83) u89 89),(R u119 Z1189 119),(R u119 Z1189 119)⟩,(R u48 Z2363 48),Z3799,(R Z6284 u75 75)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R (R Z6308 u25 25) u89 89),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,⟨(R u32 Z1212 32),(R Z7503 u99 99),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u112 Z2378 112),Z3823⟩,⟨⟨Z333,(R (R Z6720 u25 25) u89 89),Z333,Z333⟩,⟨(R u32 Z1535 32),(R (R Z7709 u25 25) u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u119 (R Z2837 u117 117) 119),Z4994⟩,⟨⟨Z621,Z6981,Z621,Z621⟩,Z1833,(R Z3208 u118 118),Z5417⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R Z7240 u25 25) u89 89),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,(R u105 Z2110 105),Z3519,Z5964⟩⟩,⟨⟨⟨Z186,(R (R (R Z6408 u25 25) u83 83) u89 89),Z186,Z186⟩,⟨(R Z1329 u25 25),(R (R Z7576 u83 83) u123 123),(R Z1329 u25 25),(R Z1329 u25 25)⟩,(R u112 Z2437 112),Z3859⟩,⟨⟨Z380,(R Z6797 u99 99),Z380,Z380⟩,(R u96 Z1599 96),(R Z2967 u50 50),Z5143⟩,⟨⟨(R Z670 u73 73),Z7052,(R Z670 u73 73),(R Z670 u73 73)⟩,(R (R Z1918 u97 97) u117 117),Z3318,Z5666⟩,⟨⟨(R (R Z1040 u83 83) u116 116),(R (R (R (R Z7321 u25 25) u75 75) u83 83) u89 89),(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,(R u105 Z2171 105),Z3617,(R (R Z6057 u25 25) u89 89)⟩⟩,⟨⟨⟨Z244,(R (R Z6504 u25 25) u89 89),Z244,Z244⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R Z7626 u83 83) u118 118),(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,(R u112 Z2485 112),Z4742⟩,⟨⟨(R u9 Z469 9),(R (R Z6836 u25 25) u89 89),(R u9 Z469 9),(R u9 Z469 9)⟩,(R u96 Z1651 96),Z3018,Z5255⟩,⟨⟨Z724,(R Z7104 u83 83),Z724,Z724⟩,Z1957,Z3375,Z5717⟩,⟨⟨Z1099,(R (R Z7369 u75 75) u99 99),Z1099,Z1099⟩,(R u112 Z2281 112),Z3656,Z6112⟩⟩,⟨⟨⟨Z293,(R (R Z6580 u99 99) u116 116),Z293,Z293⟩,⟨Z1506,(R Z7681 u118 118),Z1506,Z1506⟩,(R u49 Z2699 49),Z4865⟩,⟨⟨Z522,(R (R Z6926 u75 75) u116 116),Z522,Z522⟩,(R (R Z1760 u66 66) u97 97),Z3121,Z5359⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7178 u75 75),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u119 Z2019 119),Z3455,Z5813⟩,⟨⟨Z1142,(R (R (R Z7442 u25 25) u89 89) u123 123),Z1142,Z1142⟩,(R u105 Z2339 105),Z3762,Z6224⟩⟩⟩,⟨⟨⟨⟨Z158,Z6320,Z158,Z158⟩,⟨(R u32 Z1219 32),(R (R (R Z7516 u25 25) u89 89) u116 116),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2389 112),Z3829⟩,⟨⟨Z347,(R Z6735 u83 83),Z347,Z347⟩,⟨(R u96 Z1549 96),(R (R (R Z7720 u25 25) u89 89) u116 116),(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2866,Z5028⟩,⟨⟨Z628,(R (R (R Z6986 u25 25) u89 89) u116 116),Z628,Z628⟩,Z1859,(R u119 Z3251 119),Z5480⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z7246 u25 25) u89 89) u123 123),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),Z3528,(R (R Z5986 u25 25) u89 89)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z6449 u25 25) u89 89),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1348,(R (R (R (R Z7582 u25 25) u83 83) u89 89) u116 116),Z1348,Z1348⟩,(R u112 Z2473 112),Z3863⟩,⟨⟨Z403,(R (R Z6809 u83 83) u99 99),Z403,Z403⟩,(R u96 Z1606 96),Z2991,Z5158⟩,⟨⟨Z695,(R Z7058 u75 75),Z695,Z695⟩,(R (R Z1923 u97 97) u117 117),Z3328,Z5679⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R (R (R Z7332 u25 25) u75 75) u89 89),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,Z2189,Z3633,Z6064⟩⟩,⟨⟨⟨Z263,(R (R (R Z6514 u25 25) u89 89) u118 118),Z263,Z263⟩,⟨(R u32 Z1420 32),(R (R (R Z7637 u25 25) u89 89) u116 116),(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2645,Z4763⟩,⟨⟨Z498,(R Z6843 u118 118),Z498,Z498⟩,(R u96 Z1655 96),Z3052,Z5274⟩,⟨⟨Z741,(R (R (R Z7119 u25 25) u89 89) u99 99),Z741,Z741⟩,(R Z1971 u118 118),Z3385,Z5751⟩,⟨⟨Z1104,(R (R (R Z7412 u25 25) u83 83) u89 89),Z1104,Z1104⟩,Z2303,Z3665,(R (R Z6128 u25 25) u89 89)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z6608 u116 116),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R Z1514 u89 89),(R (R (R Z7692 u25 25) u89 89) u118 118),(R Z1514 u89 89),(R Z1514 u89 89)⟩,Z2744,Z4900⟩,⟨⟨Z565,(R Z6953 u116 116),Z565,Z565⟩,(R (R Z1786 u33 33) u51 51),Z3134,Z5369⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7197 u118 118),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u48 Z2044 48),Z3488,Z5830⟩,⟨⟨Z1148,(R Z7460 u99 99),Z1148,Z1148⟩,(R u48 Z2349 48),Z3767,(R Z6246 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z6348,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1238 96),(R (R Z7521 u25 25) u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 Z2428 112),Z3835⟩,⟨⟨Z351,(R (R Z6753 u25 25) u89 89),Z351,Z351⟩,⟨(R u96 Z1559 96),(R (R (R (R Z7725 u25 25) u89 89) u118 118) u123 123),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u49 Z2904 49),Z5062⟩,⟨⟨(R u9 Z637 9),(R (R Z6991 u25 25) u89 89),(R u9 Z637 9),(R u9 Z637 9)⟩,Z1871,(R u48 (R u32 Z3274 32) 48),Z5583⟩,⟨⟨Z993,(R (R Z7294 u75 75) u83 83),Z993,Z993⟩,Z2162,Z3566,Z6017⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z6458 u99 99),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1355 u89 89),(R (R (R Z7587 u25 25) u83 83) u89 89),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u112 Z2477 112),Z3874⟩,⟨⟨(R u9 (R u1 Z411 1) 9),(R Z6820 u99 99),(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,(R u96 Z1643 96),(R (R Z2996 u114 114) u121 121),Z5189⟩,⟨⟨Z706,Z7072,Z706,Z706⟩,Z1931,Z3337,Z5692⟩,⟨⟨Z1071,(R (R (R Z7345 u25 25) u75 75) u89 89),Z1071,Z1071⟩,(R u48 Z2254 48),Z3641,(R Z6080 u116 116)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R (R (R Z6526 u25 25) u89 89) u123 123),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1437,(R (R Z7642 u25 25) u89 89),Z1437,Z1437⟩,(R (R Z2649 u50 50) u51 51),Z4776⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R Z6888 u83 83),(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,Z1712,Z3073,Z5300⟩,⟨⟨Z764,(R (R Z7125 u25 25) u89 89),Z764,Z764⟩,Z1977,Z3395,Z5784⟩,⟨⟨Z1121,(R (R Z7423 u25 25) u89 89),Z1121,Z1121⟩,(R u105 Z2326 105),Z3708,(R Z6148 u116 116)⟩⟩,⟨⟨⟨Z309,Z6628,Z309,Z309⟩,⟨(R Z1518 u89 89),(R (R (R Z7697 u25 25) u89 89) u99 99),(R Z1518 u89 89),(R Z1518 u89 89)⟩,Z2754,Z4923⟩,⟨⟨Z591,(R Z6961 u83 83),Z591,Z591⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z3156 u117 117) u121 121),Z5381⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z7209 u116 116),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,(R u48 Z2050 48),Z3498,Z5859⟩,⟨⟨Z1165,(R (R Z7481 u118 118) u123 123),Z1165,Z1165⟩,(R u48 Z2360 48),Z3774,(R Z6262 u75 75)⟩⟩⟩,⟨⟨⟨⟨Z175,Z6400,Z175,Z175⟩,⟨(R u96 Z1247 96),(R Z7568 u83 83),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u112 Z2432 112),Z3849⟩,⟨⟨Z365,(R (R Z6770 u75 75) u99 99),Z365,Z365⟩,⟨(R u32 Z1574 32),(R (R (R Z7732 u25 25) u89 89) u123 123),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2958,Z5072⟩,⟨⟨(R Z665 u73 73),(R Z7040 u83 83),(R Z665 u73 73),(R Z665 u73 73)⟩,(R (R Z1894 u5 5) u33 33),(R u112 (R u96 Z3300 96) 112),Z5649⟩,⟨⟨Z1015,(R (R (R Z7309 u25 25) u75 75) u89 89),Z1015,Z1015⟩,(R u105 Z2167 105),Z3596,(R Z6040 u75 75)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z6494 u25 25) u89 89),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1369,(R (R Z7602 u83 83) u99 99),Z1369,Z1369⟩,(R u112 Z2481 112),Z3879⟩,⟨⟨(R u9 Z460 9),(R (R (R Z6830 u25 25) u89 89) u99 99),(R u9 Z460 9),(R u9 Z460 9)⟩,(R u96 Z1647 96),Z3005,Z5227⟩,⟨⟨Z719,Z7092,Z719,Z719⟩,Z1950,Z3357,Z5704⟩,⟨⟨(R (R Z1093 u81 81) u117 117),(R (R (R (R Z7351 u25 25) u75 75) u89 89) u123 123),(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,(R u112 Z2273 112),Z3647,(R Z6096 u123 123)⟩⟩,⟨⟨⟨Z282,(R Z6548 u116 116),Z282,Z282⟩,⟨(R u96 Z1457 96),(R Z7659 u99 99),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u49 Z2686 49),Z4843⟩,⟨⟨(R u9 Z515 9),(R (R Z6906 u25 25) u89 89),(R u9 Z515 9),(R u9 Z515 9)⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),Z3105,Z5316⟩,⟨⟨Z774,(R (R Z7139 u99 99) u116 116),Z774,Z774⟩,Z1990,Z3434,Z5791⟩,⟨⟨Z1127,(R (R Z7436 u25 25) u89 89),Z1127,Z1127⟩,(R u105 Z2333 105),Z3756,Z6168⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R Z6688 u118 118),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1531 32),(R (R (R (R Z7703 u25 25) u89 89) u99 99) u123 123),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R Z2759 u50 50),Z4957⟩,⟨⟨(R Z616 u75 75),Z6972,(R Z616 u75 75),(R Z616 u75 75)⟩,Z1821,Z3181,Z5413⟩,⟨⟨Z920,(R (R Z7227 u25 25) u89 89),Z920,Z920⟩,(R u112 Z2070 112),Z3506,Z5871⟩,⟨⟨(R u119 Z1190 119),(R (R Z7495 u83 83) u116 116),(R u119 Z1190 119),(R u119 Z1190 119)⟩,(R u48 Z2364 48),Z3810,Z6294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z115 65),(R Z6314 u99 99),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u32 Z1215 32),(R (R Z7512 u25 25) u89 89),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 Z2385 112),Z3826⟩,⟨⟨Z343,(R Z6726 u118 118),Z343,Z343⟩,⟨(R u96 Z1546 96),(R (R (R Z7710 u25 25) u89 89) u123 123),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2840,Z4996⟩,⟨⟨Z622,(R (R Z6982 u25 25) u89 89),Z622,Z622⟩,Z1834,(R Z3210 u118 118),Z5453⟩,⟨⟨Z941,(R (R (R Z7242 u25 25) u89 89) u116 116),Z941,Z941⟩,(R (R u105 (R Z2130 u97 97) 105) u121 121),Z3521,(R Z5966 u75 75)⟩⟩,⟨⟨⟨Z187,(R (R Z6414 u83 83) u99 99),Z187,Z187⟩,⟨(R Z1330 u25 25),(R (R (R Z7578 u25 25) u83 83) u89 89),(R Z1330 u25 25),(R Z1330 u25 25)⟩,(R u48 Z2465 48),Z3860⟩,⟨⟨Z382,(R Z6806 u83 83),Z382,Z382⟩,(R u96 Z1600 96),(R Z2968 u50 50),Z5147⟩,⟨⟨Z671,(R Z7054 u75 75),Z671,Z671⟩,(R Z1919 u97 97),Z3320,Z5668⟩,⟨⟨(R Z1041 u116 116),(R (R (R Z7323 u75 75) u83 83) u99 99),(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R u105 Z2172 105),Z3619,(R (R Z6058 u25 25) u89 89)⟩⟩,⟨⟨⟨Z247,(R (R (R Z6509 u25 25) u89 89) u116 116),Z247,Z247⟩,⟨(R (R (R Z1408 u83 83) u89 89) u123 123),(R (R Z7633 u25 25) u89 89),(R (R (R Z1408 u83 83) u89 89) u123 123),(R (R (R Z1408 u83 83) u89 89) u123 123)⟩,(R u112 Z2487 112),Z4743⟩,⟨⟨Z471,(R (R (R Z6837 u25 25) u89 89) u123 123),Z471,Z471⟩,(R u96 Z1652 96),(R Z3020 u51 51),Z5257⟩,⟨⟨Z735,(R (R Z7107 u25 25) u89 89),Z735,Z735⟩,Z1959,Z3378,Z5746⟩,⟨⟨Z1100,(R (R Z7400 u25 25) u89 89),Z1100,Z1100⟩,(R u112 Z2285 112),Z3660,Z6114⟩⟩,⟨⟨⟨(R Z294 u66 66),(R (R Z6584 u99 99) u118 118),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1507,(R (R (R Z7688 u25 25) u89 89) u99 99),Z1507,Z1507⟩,(R u49 Z2700 49),Z4871⟩,⟨⟨(R u9 Z524 9),(R (R Z6935 u25 25) u89 89),(R u9 Z524 9),(R u9 Z524 9)⟩,(R (R (R Z1761 u66 66) u97 97) u114 114),Z3126,Z5360⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7189 u83 83),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R Z2025 u99 99),Z3456,Z5815⟩,⟨⟨(R Z1143 u118 118),(R (R Z7443 u25 25) u89 89),(R Z1143 u118 118),(R Z1143 u118 118)⟩,(R u105 Z2340 105),Z3763,(R Z6228 u123 123)⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z6328 u116 116),Z159,Z159⟩,⟨(R u32 Z1221 32),(R (R (R Z7517 u25 25) u89 89) u118 118),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2390 112),Z3830⟩,⟨⟨Z348,Z6736,Z348,Z348⟩,⟨(R u96 Z1556 96),(R (R (R (R Z7721 u25 25) u89 89) u116 116) u123 123),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R (R Z2892 u116 116) u118 118),Z5053⟩,⟨⟨(R u9 Z630 9),(R (R (R Z6987 u25 25) u89 89) u118 118),(R u9 Z630 9),(R u9 Z630 9)⟩,(R (R Z1865 u99 99) u116 116),(R u119 Z3252 119),Z5483⟩,⟨⟨Z989,(R (R Z7247 u25 25) u89 89),Z989,Z989⟩,Z2136,Z3533,(R Z6006 u116 116)⟩⟩,⟨⟨⟨(R Z193 u66 66),(R (R Z6450 u25 25) u89 89),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1350,(R (R (R (R Z7583 u25 25) u83 83) u89 89) u118 118),Z1350,Z1350⟩,(R u112 Z2474 112),Z3866⟩,⟨⟨Z404,(R (R Z6812 u83 83) u116 116),Z404,Z404⟩,(R u96 Z1607 96),(R (R Z2993 u114 114) u121 121),Z5164⟩,⟨⟨Z697,(R (R Z7062 u75 75) u116 116),Z697,Z697⟩,Z1924,Z3331,Z5681⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R Z7335 u75 75),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,Z2209,Z3635,(R Z6066 u99 99)⟩⟩,⟨⟨⟨Z267,(R (R (R Z6516 u25 25) u89 89) u118 118),Z267,Z267⟩,⟨(R u32 Z1426 32),(R (R (R Z7638 u25 25) u89 89) u118 118),(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2646,Z4769⟩,⟨⟨Z501,(R (R Z6850 u99 99) u116 116),Z501,Z501⟩,(R u96 Z1656 96),Z3054,Z5277⟩,⟨⟨Z742,(R (R Z7120 u25 25) u89 89),Z742,Z742⟩,Z1972,Z3388,Z5760⟩,⟨⟨Z1105,(R (R Z7418 u83 83) u118 118),Z1105,Z1105⟩,Z2309,Z3668,(R Z6134 u99 99)⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z6612 u118 118),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R Z1515 u89 89),(R (R Z7694 u25 25) u89 89),(R Z1515 u89 89),(R Z1515 u89 89)⟩,Z2748,Z4903⟩,⟨⟨Z567,(R Z6954 u118 118),Z567,Z567⟩,(R (R Z1787 u3 3) u33 33),Z3147,Z5370⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z7201,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R u48 Z2045 48),Z3489,Z5832⟩,⟨⟨Z1149,(R (R Z7474 u116 116) u118 118),Z1149,Z1149⟩,(R u48 Z2350 48),Z3769,(R (R (R Z6250 u25 25) u75 75) u89 89)⟩⟩⟩,⟨⟨⟨⟨Z172,Z6372,Z172,Z172⟩,⟨(R u96 Z1241 96),(R Z7531 u99 99),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 Z2429 112),Z3839⟩,⟨⟨Z352,(R Z6765 u75 75),Z352,Z352⟩,⟨(R u96 Z1560 96),(R (R (R Z7726 u25 25) u89 89) u118 118),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R (R Z2916 u25 25) u41 41),Z5064⟩,⟨⟨Z647,(R Z6995 u116 116),Z647,Z647⟩,Z1873,(R u48 (R u32 Z3280 32) 48),Z5597⟩,⟨⟨Z999,(R (R (R Z7296 u25 25) u75 75) u89 89),Z999,Z999⟩,(R u105 Z2164 105),Z3568,Z6020⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z6459 u99 99),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1356 u89 89),(R (R Z7588 u83 83) u99 99),(R Z1356 u89 89),(R Z1356 u89 89)⟩,(R u112 Z2478 112),Z3875⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z6821,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,(R u96 Z1644 96),(R (R Z2997 u114 114) u121 121),Z5192⟩,⟨⟨Z714,(R (R Z7084 u25 25) u89 89),Z714,Z714⟩,Z1932,Z3339,Z5694⟩,⟨⟨Z1082,(R (R (R (R Z7347 u25 25) u75 75) u89 89) u116 116),Z1082,Z1082⟩,(R u48 Z2259 48),Z3642,(R Z6084 u118 118)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R (R (R Z6528 u25 25) u89 89) u123 123),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1450 96),Z7644,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R (R Z2650 u50 50) u51 51),Z4808⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z6889,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,Z1723,Z3075,Z5306⟩,⟨⟨Z765,(R (R (R Z7126 u25 25) u89 89) u123 123),Z765,Z765⟩,Z1978,Z3397,Z5785⟩,⟨⟨Z1122,(R Z7428 u116 116),Z1122,Z1122⟩,(R u105 Z2327 105),Z3710,(R Z6152 u118 118)⟩⟩,⟨⟨⟨Z310,(R (R Z6656 u116 116) u118 118),Z310,Z310⟩,⟨(R u32 Z1522 32),(R (R (R (R Z7699 u25 25) u89 89) u99 99) u116 116),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R Z2755 u50 50),Z4928⟩,⟨⟨Z605,(R (R Z6965 u83 83) u116 116),Z605,Z605⟩,Z1818,(R (R Z3157 u117 117) u121 121),Z5389⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z7216 u25 25) u83 83) u89 89),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,(R u112 Z2058 112),Z3500,Z5865⟩,⟨⟨(R Z1173 u55 55),Z7487,(R Z1173 u55 55),(R Z1173 u55 55)⟩,(R u48 Z2361 48),Z3793,(R (R Z6272 u75 75) u116 116)⟩⟩⟩,⟨⟨⟨⟨Z176,(R Z6402 u83 83),Z176,Z176⟩,⟨Z1307,(R Z7570 u83 83),Z1307,Z1307⟩,(R u112 Z2433 112),Z3852⟩,⟨⟨Z377,(R (R Z6773 u75 75) u116 116),Z377,Z377⟩,⟨(R u32 Z1575 32),(R Z7811 u118 118),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2959,Z5107⟩,⟨⟨(R Z666 u73 73),(R (R Z7042 u25 25) u89 89),(R Z666 u73 73),(R Z666 u73 73)⟩,(R (R Z1896 u5 5) u33 33),(R u112 (R u96 Z3306 96) 112),Z5657⟩,⟨⟨Z1027,(R (R Z7311 u75 75) u99 99),Z1027,Z1027⟩,(R u105 Z2168 105),Z3613,Z6042⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R (R Z6498 u25 25) u89 89) u99 99),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1378,(R (R Z7607 u83 83) u118 118),Z1378,Z1378⟩,(R u112 Z2482 112),Z3881⟩,⟨⟨(R u9 Z462 9),(R (R Z6831 u25 25) u89 89),(R u9 Z462 9),(R u9 Z462 9)⟩,(R u96 Z1648 96),Z3006,Z5249⟩,⟨⟨Z720,(R (R (R Z7096 u25 25) u83 83) u89 89),Z720,Z720⟩,Z1951,Z3359,Z5706⟩,⟨⟨(R (R Z1094 u81 81) u117 117),(R (R (R Z7352 u25 25) u75 75) u89 89),(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,(R u112 Z2274 112),Z3649,Z6100⟩⟩,⟨⟨⟨Z283,(R Z6552 u118 118),Z283,Z283⟩,⟨Z1466,(R Z7661 u116 116),Z1466,Z1466⟩,(R u49 Z2687 49),Z4846⟩,⟨⟨(R u9 Z516 9),(R Z6912 u118 118),(R u9 Z516 9),(R u9 Z516 9)⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),Z3109,Z5325⟩,⟨⟨(R Z775 u75 75),(R Z7142 u99 99),(R Z775 u75 75),(R Z775 u75 75)⟩,(R u119 Z2006 119),Z3437,Z5801⟩,⟨⟨Z1129,(R (R (R Z7438 u25 25) u89 89) u116 116),Z1129,Z1129⟩,(R u105 Z2334 105),Z3759,(R (R Z6190 u25 25) u89 89)⟩⟩,⟨⟨⟨Z328,Z6714,Z328,Z328⟩,⟨(R u32 Z1532 32),(R (R (R Z7704 u25 25) u89 89) u99 99),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u119 (R u115 Z2830 115) 119),Z4971⟩,⟨⟨Z617,(R Z6973 u99 99),Z617,Z617⟩,Z1822,Z3184,Z5414⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z7230,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,(R u112 Z2071 112),Z3512,Z5872⟩,⟨⟨(R Z1195 u83 83),(R (R Z7496 u83 83) u118 118),(R Z1195 u83 83),(R Z1195 u83 83)⟩,(R u112 Z2375 112),Z3813,Z6296⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R Z139 u75 75) u83 83) u99 99),(R Z6316 u99 99),(R (R (R Z139 u75 75) u83 83) u99 99),(R (R (R Z139 u75 75) u83 83) u99 99)⟩,⟨(R u32 Z1216 32),(R (R (R Z7513 u25 25) u89 89) u99 99),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u112 Z2386 112),Z3827⟩,⟨⟨Z344,Z6728,Z344,Z344⟩,⟨(R u96 Z1547 96),(R (R Z7711 u25 25) u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R Z2864 u55 55),Z5001⟩,⟨⟨(R u9 Z624 9),(R (R (R Z6983 u25 25) u89 89) u99 99),(R u9 Z624 9),(R u9 Z624 9)⟩,Z1844,Z3211,Z5473⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z7243 u25 25) u89 89) u118 118),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),Z3524,(R Z5977 u83 83)⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z6418 u83 83),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1333,(R (R (R (R Z7579 u25 25) u83 83) u89 89) u99 99),Z1333,Z1333⟩,(R u48 Z2471 48),Z3861⟩,⟨⟨Z383,(R (R (R Z6807 u25 25) u83 83) u89 89),Z383,Z383⟩,(R u96 Z1601 96),(R Z2970 u50 50),Z5150⟩,⟨⟨Z676,(R (R Z7055 u75 75) u83 83),Z676,Z676⟩,(R (R Z1920 u97 97) u117 117),Z3322,Z5669⟩,⟨⟨Z1042,(R (R (R Z7327 u75 75) u83 83) u118 118),Z1042,Z1042⟩,Z2182,Z3620,(R (R Z6059 u25 25) u89 89)⟩⟩,⟨⟨⟨Z261,(R (R (R Z6510 u25 25) u89 89) u116 116),Z261,Z261⟩,⟨(R (R (R Z1411 u75 75) u83 83) u123 123),(R (R (R Z7634 u25 25) u89 89) u99 99),(R (R (R Z1411 u75 75) u83 83) u123 123),(R (R (R Z1411 u75 75) u83 83) u123 123)⟩,(R u49 Z2499 49),Z4751⟩,⟨⟨Z472,(R (R Z6838 u25 25) u89 89),Z472,Z472⟩,(R u96 Z1653 96),(R Z3023 u51 51),Z5263⟩,⟨⟨Z738,(R Z7109 u99 99),Z738,Z738⟩,Z1963,Z3380,Z5747⟩,⟨⟨Z1101,(R Z7402 u99 99),Z1101,Z1101⟩,(R u112 Z2286 112),Z3661,Z6122⟩⟩,⟨⟨⟨(R Z295 u66 66),(R (R Z6596 u99 99) u123 123),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1512,(R (R Z7689 u25 25) u89 89),Z1512,Z1512⟩,Z2742,Z4875⟩,⟨⟨(R u9 Z528 9),Z6947,(R u9 Z528 9),(R u9 Z528 9)⟩,(R (R (R Z1762 u66 66) u97 97) u114 114),Z3130,Z5362⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z7191 u25 25) u89 89),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u48 Z2038 48),Z3458,Z5816⟩,⟨⟨(R Z1145 u118 118),(R Z7448 u118 118),(R Z1145 u118 118),(R Z1145 u118 118)⟩,Z2341,Z3764,(R Z6238 u75 75)⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z6332 u118 118),Z161,Z161⟩,⟨(R u96 Z1229 96),(R (R Z7519 u25 25) u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2403 48),Z3831⟩,⟨⟨Z349,(R (R Z6737 u25 25) u89 89),Z349,Z349⟩,⟨(R u96 Z1557 96),(R (R (R Z7722 u25 25) u89 89) u116 116),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u49 Z2895 49),Z5058⟩,⟨⟨(R u9 Z631 9),(R (R Z6989 u25 25) u89 89),(R u9 Z631 9),(R u9 Z631 9)⟩,(R (R Z1869 u99 99) u116 116),(R Z3260 u123 123),Z5505⟩,⟨⟨Z990,(R (R Z7278 u116 116) u118 118),Z990,Z990⟩,Z2156,Z3536,(R Z6008 u116 116)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z6451 u25 25) u89 89),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1351,(R (R (R Z7585 u25 25) u83 83) u89 89),Z1351,Z1351⟩,(R u112 Z2475 112),Z3868⟩,⟨⟨Z405,(R Z6815 u83 83),Z405,Z405⟩,(R u96 Z1608 96),(R (R Z2994 u114 114) u121 121),Z5167⟩,⟨⟨Z702,(R Z7065 u75 75),Z702,Z702⟩,Z1927,Z3333,Z5683⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R (R (R Z7343 u25 25) u75 75) u89 89),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,(R (R (R Z2240 u75 75) u99 99) u123 123),Z3637,(R Z6068 u99 99)⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),(R (R Z6522 u25 25) u89 89),(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1431 32),(R (R Z7640 u25 25) u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2647,Z4770⟩,⟨⟨Z504,(R Z6858 u118 118),Z504,Z504⟩,(R u96 Z1657 96),Z3060,Z5280⟩,⟨⟨Z743,(R (R (R Z7122 u25 25) u89 89) u116 116),Z743,Z743⟩,(R Z1974 u118 118),Z3393,Z5764⟩,⟨⟨Z1114,(R (R Z7421 u83 83) u123 123),Z1114,Z1114⟩,Z2315,Z3670,Z6138⟩⟩,⟨⟨⟨Z300,Z6620,Z300,Z300⟩,⟨Z1516,(R (R (R Z7695 u25 25) u89 89) u123 123),Z1516,Z1516⟩,Z2749,Z4912⟩,⟨⟨Z588,Z6956,Z588,Z588⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z3152 u117 117) u121 121),Z5372⟩,⟨⟨Z883,Z7203,Z883,Z883⟩,(R u48 Z2047 48),Z3495,Z5834⟩,⟨⟨Z1154,(R Z7478 u116 116),Z1154,Z1154⟩,(R u48 Z2351 48),Z3771,(R (R (R Z6252 u25 25) u75 75) u89 89)⟩⟩⟩,⟨⟨⟨⟨Z173,(R Z6380 u116 116),Z173,Z173⟩,⟨(R u96 Z1242 96),(R (R Z7533 u99 99) u116 116),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 Z2430 112),Z3842⟩,⟨⟨Z353,(R (R Z6766 u75 75) u83 83),Z353,Z353⟩,⟨(R u96 Z1561 96),(R (R (R Z7730 u25 25) u89 89) u123 123),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2946,Z5065⟩,⟨⟨Z654,(R (R Z7003 u99 99) u116 116),Z654,Z654⟩,Z1874,(R u48 (R u32 Z3283 32) 48),Z5618⟩,⟨⟨Z1005,(R Z7297 u75 75),Z1005,Z1005⟩,(R u105 Z2165 105),Z3572,Z6032⟩⟩,⟨⟨⟨(R u65 Z231 65),Z6462,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1359,(R (R Z7591 u83 83) u116 116),Z1359,Z1359⟩,(R u112 Z2479 112),Z3876⟩,⟨⟨(R (R (R u9 Z429 9) u25 25) u41 41),Z6828,(R (R (R u9 Z429 9) u25 25) u41 41),(R (R (R u9 Z429 9) u25 25) u41 41)⟩,(R u96 Z1645 96),(R Z2998 u114 114),Z5198⟩,⟨⟨Z715,(R Z7086 u99 99),Z715,Z715⟩,Z1934,Z3351,Z5695⟩,⟨⟨(R Z1089 u81 81),(R (R (R (R Z7348 u25 25) u75 75) u89 89) u118 118),(R Z1089 u81 81),(R Z1089 u81 81)⟩,(R u48 Z2261 48),Z3644,Z6089⟩⟩,⟨⟨⟨Z276,(R (R Z6530 u25 25) u89 89),Z276,Z276⟩,⟨(R u96 Z1451 96),Z7649,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R (R Z2651 u50 50) u51 51),Z4818⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R (R Z6890 u25 25) u89 89),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R (R Z1733 u33 33) u50 50),Z3078,Z5309⟩,⟨⟨(R Z771 u75 75),(R (R Z7127 u25 25) u89 89),(R Z771 u75 75),(R Z771 u75 75)⟩,Z1981,Z3401,Z5787⟩,⟨⟨Z1124,(R (R Z7434 u25 25) u89 89),Z1124,Z1124⟩,(R u105 Z2328 105),Z3715,Z6157⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),(R Z6664 u116 116),(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1523 32),(R (R (R (R Z7700 u25 25) u89 89) u99 99) u118 118),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R Z2756 u50 50),Z4929⟩,⟨⟨Z606,(R Z6968 u83 83),Z606,Z606⟩,Z1819,Z3158,Z5393⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z7218 u83 83) u99 99),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,(R u112 Z2061 112),Z3503,Z5869⟩,⟨⟨(R u119 Z1178 119),(R Z7488 u123 123),(R u119 Z1178 119),(R u119 Z1178 119)⟩,(R u48 Z2362 48),Z3794,(R (R Z6276 u75 75) u118 118)⟩⟩⟩,⟨⟨⟨⟨Z177,(R Z6404 u83 83),Z177,Z177⟩,⟨Z1325,(R (R Z7572 u83 83) u116 116),Z1325,Z1325⟩,(R u112 Z2434 112),Z3854⟩,⟨⟨Z378,(R (R Z6782 u25 25) u89 89),Z378,Z378⟩,(R u32 Z1578 32),Z2962,Z5132⟩,⟨⟨(R Z667 u73 73),(R Z7047 u116 116),(R Z667 u73 73),(R Z667 u73 73)⟩,(R (R Z1897 u5 5) u33 33),(R u112 (R u96 Z3309 96) 112),Z5660⟩,⟨⟨Z1029,(R (R Z7314 u75 75) u116 116),Z1029,Z1029⟩,(R u105 Z2169 105),Z3614,Z6044⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R (R Z6500 u25 25) u89 89) u99 99),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1380,(R (R (R Z7618 u83 83) u116 116) u118 118),Z1380,Z1380⟩,(R u112 Z2483 112),Z3885⟩,⟨⟨(R u9 Z465 9),(R (R (R Z6833 u25 25) u89 89) u116 116),(R u9 Z465 9),(R u9 Z465 9)⟩,(R u96 Z1649 96),Z3009,Z5250⟩,⟨⟨Z721,(R Z7097 u83 83),Z721,Z721⟩,Z1954,Z3372,Z5707⟩,⟨⟨Z1095,(R (R Z7357 u75 75) u118 118),Z1095,Z1095⟩,(R u112 Z2275 112),Z3651,(R Z6106 u75 75)⟩⟩,⟨⟨⟨Z287,Z6560,Z287,Z287⟩,⟨Z1486,(R Z7662 u118 118),Z1486,Z1486⟩,(R u49 Z2688 49),Z4848⟩,⟨⟨Z518,Z6916,Z518,Z518⟩,Z1749,Z3112,Z5353⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7175 u75 75) u83 83),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u119 Z2013 119),Z3452,Z5807⟩,⟨⟨Z1133,(R (R (R Z7439 u25 25) u89 89) u118 118),Z1133,Z1133⟩,Z2336,Z3760,(R Z6212 u116 116)⟩⟩,⟨⟨⟨Z331,(R Z6718 u83 83),Z331,Z331⟩,⟨(R u32 Z1533 32),(R (R (R Z7706 u25 25) u89 89) u116 116),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u119 (R u115 Z2831 115) 119),Z4992⟩,⟨⟨Z618,Z6974,Z618,Z618⟩,Z1826,Z3191,Z5415⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R (R Z7238 u25 25) u89 89),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,(R u112 Z2073 112),Z3515,(R Z5930 u116 116)⟩,⟨⟨(R u32 Z1209 32),(R (R Z7501 u25 25) u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u112 Z2376 112),Z3816,(R Z6298 u83 83)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20258 ok20258)
