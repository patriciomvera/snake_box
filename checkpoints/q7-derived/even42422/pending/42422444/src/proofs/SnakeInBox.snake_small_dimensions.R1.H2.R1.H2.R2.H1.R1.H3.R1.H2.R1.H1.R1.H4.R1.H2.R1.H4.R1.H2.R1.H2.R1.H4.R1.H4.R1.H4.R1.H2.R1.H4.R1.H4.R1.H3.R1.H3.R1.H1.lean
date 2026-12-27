import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1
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
private def s34600 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293511) (lf 57349) (lf 57349)) (node (lf 11342766217) (lf 5829873772398985314328) (lf 11342766217) (lf 11342766217)) (node (lf 1053962173398212746) (lf 90170759004196) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 136355549855944) (lf 7748524301755060109326) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 42334217707533) (lf 3375485) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174686381) (lf 9298140883638609985564) (lf 16174686381) (lf 16174686381)) (node (lf 16174948559) (lf 7453115184498247565320) (lf 16174948559) (lf 16174948559)) (node (lf 8389566517) (lf 8781596019677272358938) (lf 8389566517) (lf 8389566517))) (node (node (lf 5570256915) (lf 837761900606865448) (lf 5570256915) (lf 5570256915)) (node (lf 67623924949019) (lf 9372080992216517935150) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901705) (lf 7748524298456525225992) (lf 8120901705) (lf 8120901705)) (node (lf 14020102025499227422780) (lf 1098969576328544294) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 14832345243) (lf 1144026466477916236) (lf 14832345243) (lf 14832345243)) (node (lf 1564849) (lf 1157515273314795528) (lf 1564849) (lf 1564849)) (node (lf 6376087583) (lf 1071933684510507020) (lf 6376087583) (lf 6376087583)) (node (lf 3522833) (lf 130850071887922) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4764852231) (lf 3293523) (lf 4764852231) (lf 4764852231)) (node (lf 24741897609229) (lf 7379409281792660979736) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679501) (lf 111055640805409) (lf 1679501) (lf 1679501)) (node (lf 138554573144268) (lf 9076897040647423164430) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 918828891648401546) (lf 756694357259911184) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11363716799950966136882) (lf 7822257243650597011486) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 119861130461395) (lf 9076437670186895654920) (lf 119861130461395) (lf 119861130461395)) (node (lf 69827109511255) (lf 9002758795676143108132) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14362591384) (lf 1080958479508570156) (lf 14362591384) (lf 14362591384)) (node (lf 8389107765) (lf 9372026953419035902006) (lf 8389107765) (lf 8389107765)) (node (lf 67626206978123) (lf 6124958620587021942796) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153061708850118878) (lf 9003083055948826001446) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 12819095695) (lf 1080983768276009050) (lf 12819095695) (lf 12819095695)) (node (lf 1671368) (lf 1098966829160628236) (lf 1671368) (lf 1671368)) (node (lf 17114587295) (lf 1071933685316304908) (lf 17114587295) (lf 17114587295)) (node (lf 3440927) (lf 9076897071433748742214) (lf 3440927) (lf 3440927)))) (node (node (node (lf 79791760605869320014209028) (lf 3490145) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 61026049777679) (lf 6198817663272125448220) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405666967751) (lf 141300800766002) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507191861423) (lf 7453232287984164061210) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 113810124972175) (lf 810737553325326360) (lf 113810124972175) (lf 113810124972175)) (node (lf 16577388711) (lf 9372080983420424912926) (lf 16577388711) (lf 16577388711)) (node (lf 1777877) (lf 7305649318299359805448) (lf 1777877) (lf 1777877)) (node (lf 140204310192311) (lf 90168141168676) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 32437673631771) (lf 900818892459933748) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341807) (lf 9372026955618059157562) (lf 4228341807) (lf 4228341807)) (node (lf 122610245001371) (lf 9076491715581447454732) (lf 122610245001371) (lf 122610245001371)) (node (lf 3219847) (lf 1107994367903711274) (lf 3219847) (lf 3219847))) (node (node (lf 1351717) (lf 5829873768000938803216) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 141296774627342) (lf 1646665) (lf 1646665)) (node (lf 1810641) (lf 7305649321597894688782) (lf 1810641) (lf 1810641)) (node (lf 3260715) (lf 9076897078030818508882) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2885804043) (lf 3252619) (lf 2885804043) (lf 2885804043)) (node (lf 3288719405) (lf 8855220867485170778140) (lf 3288719405) (lf 3288719405)) (node (lf 8781650092566125297806) (lf 1157560357721391178) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1974511) (lf 945840589646479386) (lf 1974511) (lf 1974511))) (node (node (lf 44531361898505) (lf 1116982328255512604) (lf 44531361898505) (lf 44531361898505)) (node (lf 16711622839) (lf 9372062976718496792620) (lf 16711622839) (lf 16711622839)) (node (lf 14967038163) (lf 74770146476040) (lf 14967038163) (lf 14967038163)) (node (lf 16712114393) (lf 9076870031144286797860) (lf 16712114393) (lf 16712114393))) (node (node (lf 837756402579759242) (lf 900822190994817082) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12819226783) (lf 9372081009808703979598) (lf 12819226783) (lf 12819226783)) (node (lf 6241755165) (lf 7748380185467472363532) (lf 6241755165) (lf 6241755165)) (node (lf 3211529) (lf 135248118464554) (lf 3211529) (lf 3211529))) (node (node (lf 1324087979945549830) (lf 6862999522521609830416) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 14027399305) (lf 1157555956453589018) (lf 14027399305) (lf 14027399305)) (node (lf 958501) (lf 78068681359374) (lf 958501) (lf 958501)) (lf 3408183)))) (node (node (node (node (lf 155655) (lf 3244363) (lf 155655) (lf 155655)) (node (lf 12416524453) (lf 7379400274593406222360) (lf 12416524453) (lf 12416524453)) (node (lf 12249052440094493458444) (lf 141298384584742) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 136355549610152) (lf 891790799732785166) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 81000834017446539126980612) (lf 3473789) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8855234388183685070992) (lf 9372080982320913285148) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027432081) (lf 9076428662987640897544) (lf 14027432081) (lf 14027432081)) (node (lf 139104664576213) (lf 9003083049351756234778) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14295670937) (lf 963862690173468712) (lf 14295670937) (lf 14295670937)) (node (lf 12752224443) (lf 9371864822732938641460) (lf 12752224443) (lf 12752224443)) (node (lf 14564384969) (lf 8781559980984648679432) (lf 14564384969) (lf 14564384969)) (node (lf 2089087) (lf 7748524314949199642662) (lf 2089087) (lf 2089087))) (node (node (lf 8117414157133615939724) (lf 1117005968225271886) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1548465) (lf 1157536164036034568) (lf 1548465) (lf 1548465)) (node (lf 8523604047) (lf 7453376395475658784780) (lf 8523604047) (lf 8523604047)) (node (lf 3473689) (lf 7748542346939895201862) (lf 3473689) (lf 3473689)))) (node (node (node (lf 22541129293829) (lf 3473749) (lf 22541129293829) (lf 22541129293829)) (node (lf 11879686309) (lf 8855148807692109463576) (lf 11879686309) (lf 11879686309)) (node (lf 44535523139599) (lf 130849266024481) (lf 44535523139599) (lf 44535523139599)) (node (lf 138554572898476) (lf 738675004102967322) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 25840603766799) (lf 837759150552727568) (lf 25840603766799) (lf 25840603766799)) (node (lf 16443220149) (lf 9297996769550045495326) (lf 16443220149) (lf 16443220149)) (node (lf 1744981) (lf 693629112224530440) (lf 1744981) (lf 1744981)) (node (lf 1684415537923154006) (lf 891802890870800420) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1253401) (lf 837765199141748782) (lf 1253401) (lf 1253401)) (node (lf 12685107381) (lf 8043699252721969889338) (lf 12685107381) (lf 12685107381)) (node (lf 67626341195859) (lf 7453124193896525578252) (lf 67626341195859) (lf 67626341195859)) (node (lf 9445881518900173848766) (lf 1098969576731738150) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 8191210140627843104910) (lf 1117024659922944112) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 47834058006599) (lf 725164211931660302) (lf 47834058006599) (lf 47834058006599)) (node (lf 778273) (lf 693632410759413774) (lf 778273) (lf 778273)) (node (lf 3309861) (lf 9002956974950468698186) (lf 3309861) (lf 3309861)))) (node (node (node (lf 110512261243017) (lf 3244399) (lf 110512261243017) (lf 110512261243017)) (node (lf 131403519221927) (lf 7526983236581629083676) (lf 131403519221927) (lf 131403519221927)) (node (lf 131405532717255) (lf 10805526578) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203773255855) (lf 9076545766473557393434) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 113811198697611) (lf 918823944382414872) (lf 113811198697611) (lf 113811198697611)) (node (lf 3825655849) (lf 9372026945722454507560) (lf 3825655849) (lf 3825655849)) (node (lf 16443482325) (lf 9002749773083725561864) (lf 16443482325) (lf 16443482325)) (node (lf 9150697582724241866934) (lf 9002902910864219226148) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85231410240267290920763402) (lf 981883685752750132) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4228309023) (lf 9372026963314640552008) (lf 4228309023) (lf 4228309023)) (node (lf 999920078253801626) (lf 738667308058443788) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3285391) (lf 1098989367538040874) (lf 3285391) (lf 3285391))) (node (node (lf 3557138469) (lf 8043483056850111528976) (lf 3557138469) (lf 3557138469)) (node (lf 14564270279) (lf 84665214181402) (lf 14564270279) (lf 14564270279)) (node (lf 2105561) (lf 9002749776382260445198) (lf 2105561) (lf 2105561)) (node (lf 3457325) (lf 1099009159150338158) (lf 3457325) (lf 3457325)))) (node (node (node (lf 5033517067) (lf 3375481) (lf 5033517067) (lf 5033517067)) (node (lf 3288703017) (lf 9371765730346996776988) (lf 3288703017) (lf 3288703017)) (node (lf 5436465229) (lf 1157555960211685458) (lf 5436465229) (lf 5436465229)) (node (lf 1974481) (lf 84670583029786) (lf 1974481) (lf 1974481))) (node (node (lf 82209907429036952849055752) (lf 810737553727979550) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416524441) (lf 8043618181331607306286) (lf 12416524441) (lf 12416524441)) (node (lf 14967038151) (lf 1071931485487185928) (lf 14967038151) (lf 14967038151)) (node (lf 69827377979483) (lf 91262820892710) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 981886983952621706) (lf 963872585778118714) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 516153) (lf 9372026971011221946454) (lf 516153) (lf 516153)) (node (lf 16980353243) (lf 747674512145039372) (lf 16980353243) (lf 16980353243)) (node (lf 3178765) (lf 1098987168514752562) (lf 3178765) (lf 3178765))) (node (node (lf 1035923583082487970) (lf 7822257235954015617040) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 1486237360290627659) (lf 88521021800474) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1892519) (lf 1071934784022069262) (lf 1892519) (lf 1892519)) (lf 3350935)))) (node (node (node (node (lf 1327242) (lf 3391821) (lf 1327242) (lf 1327242)) (node (lf 32438747504683) (lf 8043483061248158040088) (lf 32438747504683) (lf 32438747504683)) (node (lf 14832738507) (lf 1157555957258895398) (lf 14832738507) (lf 14832738507)) (node (lf 16175161549) (lf 909805198242299918) (lf 16175161549) (lf 16175161549))) (node (node (lf 112709673787531) (lf 3408255) (lf 112709673787531) (lf 112709673787531)) (node (lf 1378131176279400466) (lf 6862972508620426952734) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 8855378520966094717072) (lf 6124958618387998687240) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 136905641074869) (lf 1098962979661971482) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14228553880) (lf 1134999476013858856) (lf 14228553880) (lf 14228553880)) (node (lf 12752216218) (lf 9372080995515052818484) (lf 12752216218) (lf 12752216218)) (node (lf 16711885013) (lf 9002956938666584981512) (lf 16711885013) (lf 16711885013)) (node (lf 115457138711704186634747966) (lf 7748542329347709157414) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 86441664369572614550798350) (lf 1117009266760155220) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1515681) (lf 88519813840904) (lf 1515681) (lf 1515681)) (node (lf 14967070927) (lf 7748542315054057996300) (lf 14967070927) (lf 14967070927)) (node (lf 3293467) (lf 909835984567877702) (lf 3293467) (lf 3293467)))) (node (node (node (lf 40133852274697) (lf 3473751) (lf 40133852274697) (lf 40133852274697)) (node (lf 846773498580074636) (lf 6862972505321892069400) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 52232104534031) (lf 141303619682346) (lf 52232104534031) (lf 52232104534031)) (node (lf 62129856700463) (lf 7748371185964799000602) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 81604190059559036492267526) (lf 981874338628845584) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 31339772796967) (lf 9371873817837565493278) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564368595) (lf 7748326140072920563720) (lf 14564368595) (lf 14564368595)) (node (lf 136905775538391) (lf 1098968476816850980) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10330573028833030774792) (lf 963865988708352046) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12685058221) (lf 9298086856935755857978) (lf 12685058221) (lf 12685058221)) (node (lf 67626072694811) (lf 6051225687487578062860) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056889) (lf 130849266090026) (lf 1056889) (lf 1056889))) (node (node (lf 270361) (lf 1144052854756982908) (lf 270361) (lf 270361)) (node (lf 1468220762355195910) (lf 78068144414734) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 663585) (lf 7748326143371455447054) (lf 663585) (lf 663585)) (node (lf 3260711) (lf 9076870052035007725642) (lf 3260711) (lf 3260711)))) (node (node (node (lf 109962438312073) (lf 3375473) (lf 109962438312073) (lf 109962438312073)) (node (lf 131404458745999) (lf 9297870667660967264284) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405532717199) (lf 1157555959406379078) (lf 131405532717199) (lf 131405532717199)) (node (lf 9372026984762365821102) (lf 909811792090578970) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 927837190414786698) (lf 981874339165716504) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 3825639449) (lf 9371729710346070769708) (lf 3825639449) (lf 3825639449)) (node (lf 65426781003847) (lf 747672308289945608) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872528070710259515448) (lf 8781559996377811468324) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 87421711769739) (lf 1144013272338382900) (lf 87421711769739) (lf 87421711769739)) (node (lf 8523341855) (lf 9371927886321861476428) (lf 8523341855) (lf 8523341855)) (node (lf 6241869909) (lf 8781388846397831544844) (lf 6241869909) (lf 6241869909)) (node (lf 3350935) (lf 1098993765584617514) (lf 3350935) (lf 3350935))) (node (node (lf 99517413531813) (lf 7822131135164449013776) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912455614601) (lf 141297579343898) (lf 114912455614601) (lf 114912455614601)) (node (lf 9445732885817342951584) (lf 747675606824828942) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3522863))) (node (node (node (lf 10403045515) (lf 3473785) (lf 10403045515) (lf 10403045515)) (node (lf 7583703081) (lf 9150422815860589019164) (lf 7583703081) (lf 7583703081)) (node (lf 5436448841) (lf 141303217078382) (lf 5436448841) (lf 5436448841)) (node (lf 16577880275) (lf 9002902905366661087258) (lf 16577880275) (lf 16577880275))) (node (node (lf 97316510998665) (lf 918823944785068062) (lf 97316510998665) (lf 97316510998665)) (node (lf 33539064487979) (lf 9371783754641110941742) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777753) (lf 891787497708077064) (lf 1777753) (lf 1777753)) (node (lf 1702429936701104218) (lf 1071947978161602598) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 51131384569883) (lf 1135009371618508858) (lf 51131384569883) (lf 51131384569883)) (node (lf 499745) (lf 9372063002007264231514) (lf 499745) (lf 499745)) (node (lf 14832803997) (lf 945832893065019404) (lf 14832803997) (lf 14832803997)) (node (lf 3211535) (lf 1071967769371164722) (lf 3211535) (lf 3211535))) (node (node (lf 22542605918217) (lf 9371783738148436525072) (lf 22542605918217) (lf 22542605918217)) (node (lf 1486237360290619402) (lf 141298250367012) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16577781959) (lf 891790796242960398) (lf 16577781959) (lf 16577781959)) (lf 3473729)))) (node (node (node (node (lf 1006706695) (lf 3457359) (lf 1006706695) (lf 1006706695)) (node (lf 1342104577746755594) (lf 6346391613663047041048) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 13758980237) (lf 17247387690) (lf 13758980237) (lf 13758980237)) (node (lf 16980517069) (lf 945833995261329422) (lf 16980517069) (lf 16980517069))) (node (node (lf 112710479126669) (lf 3539327) (lf 112710479126669) (lf 112710479126669)) (node (lf 31339638579237) (lf 7600869293167915466782) (lf 31339638579237) (lf 31339638579237)) (node (lf 1522263958689046546) (lf 7453124191697502322696) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 1117027414004367540) (lf 7305658340891777351716) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 14429708441) (lf 837764099630121004) (lf 14429708441) (lf 14429708441)) (node (lf 4094124061) (lf 9371846809433940754486) (lf 4094124061) (lf 4094124061)) (node (lf 16711884953) (lf 1071931486293049352) (lf 16711884953) (lf 16711884953)) (node (lf 140204310388959) (lf 8781596026274342125606) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14966579355) (lf 1080981569252753494) (lf 14966579355) (lf 14966579355)) (node (lf 2105505) (lf 891789700690919436) (lf 2105505) (lf 2105505)) (node (lf 17114587351) (lf 909804098730672140) (lf 17114587351) (lf 17114587351)) (node (lf 3473693) (lf 945864781586907206) (lf 3473693) (lf 3473693)))) (node (node (node (lf 79791760533807327459983364) (lf 3375457) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 34637770743847) (lf 9371783742546483036184) (lf 34637770743847) (lf 34637770743847)) (node (lf 100949364644900102929432590) (lf 10805526570) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1648386740299874350) (lf 738675009471676442) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 87420906365067) (lf 734173610880778264) (lf 87420906365067) (lf 87420906365067)) (node (lf 12416639143) (lf 9298140884738121613342) (lf 12416639143) (lf 12416639143)) (node (lf 16443416787) (lf 693629117593239560) (lf 16443416787) (lf 16443416787)) (node (lf 136905775308983) (lf 909817289648783396) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14563877001) (lf 1135002774548742190) (lf 14563877001) (lf 14563877001)) (node (lf 16980091053) (lf 9150566947541339553850) (lf 16980091053) (lf 16980091053)) (node (lf 121510733439179) (lf 7305604284502109274124) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105593) (lf 909835981346619434) (lf 2105593) (lf 2105593))) (node (node (lf 1319065) (lf 6420151563962208682000) (lf 1319065) (lf 1319065)) (node (lf 117661570236615) (lf 1157536164438687758) (lf 117661570236615) (lf 117661570236615)) (node (lf 1827025) (lf 693632416128122894) (lf 1827025) (lf 1827025)) (node (lf 3457321) (lf 1107996567195795530) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1812045835) (lf 3482023) (lf 1812045835) (lf 1812045835)) (node (lf 1071961176731410574) (lf 6862963500321660567580) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131406606491791) (lf 1071967769371164705) (lf 131406606491791) (lf 131406606491791)) (node (lf 1657395039200723024) (lf 1107970178647670810) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 9346855575561) (lf 734173611149213724) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639513) (lf 8855364991469339918380) (lf 8120639513) (lf 8120639513)) (node (lf 14564384967) (lf 8781397851398063046664) (lf 14564384967) (lf 14564384967)) (node (lf 16712130805) (lf 8781596025174830497828) (lf 16712130805) (lf 16712130805))) (node (node (lf 120407060603019) (lf 963870386754863158) (lf 120407060603019) (lf 120407060603019)) (node (lf 17114325179) (lf 9298140911126400680014) (lf 17114325179) (lf 17114325179)) (node (lf 6241820749) (lf 747674506776330252) (lf 6241820749) (lf 6241820749)) (node (lf 3514795) (lf 1108016358136594474) (lf 3514795) (lf 3514795))) (node (node (lf 98967590576290) (lf 6862963493724590800912) (lf 98967590576290) (lf 98967590576290)) (node (lf 14027399305) (lf 1157536165243994138) (lf 14027399305) (lf 14027399305)) (node (lf 1990891) (lf 8781397854696597929998) (lf 1990891) (lf 1990891)) (lf 3309875))) (node (node (node (lf 1155085) (lf 3244411) (lf 1155085) (lf 1155085)) (node (lf 11879702673) (lf 9371864809538799108124) (lf 11879702673) (lf 11879702673)) (node (lf 5436416017) (lf 5682227753418909384712) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867093) (lf 8781559990880253329434) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7674638256168252850316) (lf 1116982328389730334) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638576050203) (lf 9371873826633658515502) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973401625) (lf 1098953083654127624) (lf 5973401625) (lf 5973401625)) (node (lf 68727732084797) (lf 891803990382493734) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 85837127663781805736280076) (lf 1135017068199903304) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 401441) (lf 9372081032898448162936) (lf 401441) (lf 401441)) (node (lf 1826911) (lf 76974001569804) (lf 1826911) (lf 1826911)) (node (lf 3375377) (lf 1071972167417741362) (lf 3375377) (lf 3375377))) (node (node (lf 92919941079177) (lf 9371873810140984098832) (lf 92919941079177) (lf 92919941079177)) (node (lf 1053962173398221003) (lf 909817295487451172) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16712081609) (lf 1098956382189010958) (lf 16712081609) (lf 16712081609)) (lf 3162439))))) (node (node (node (node (node (lf 90117) (lf 3342663) (lf 90117) (lf 90117)) (node (lf 97318121808009) (lf 6346382606463792283672) (lf 97318121808009) (lf 97318121808009)) (node (lf 1679437) (lf 141298251022372) (lf 1679437) (lf 1679437)) (node (lf 136355549855912) (lf 8781541969884674048014) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 42334217805837) (lf 3391869) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879653521) (lf 9371927859933582409756) (lf 11879653521) (lf 11879653521)) (node (lf 14027448465) (lf 7748263089678137262088) (lf 14027448465) (lf 14027448465)) (node (lf 68727329169461) (lf 9002956948562189631514) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5570453523) (lf 900812295390167080) (lf 5570453523) (lf 5570453523)) (node (lf 67623924883483) (lf 9371765743541136310324) (lf 67623924883483) (lf 67623924883483)) (node (lf 5973286937) (lf 9002902895471056437256) (lf 5973286937) (lf 5973286937)) (node (lf 14020102025498824769596) (lf 1107976775717503014) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 103914386186381) (lf 963883580894396494) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564833) (lf 1157516372826439688) (lf 1564833) (lf 1564833)) (node (lf 6376054863) (lf 1098955282677383180) (lf 6376054863) (lf 6376054863)) (node (lf 3375385) (lf 1108019656671526962) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4765048839) (lf 3342675) (lf 4765048839) (lf 4765048839)) (node (lf 11068316686594672508940) (lf 7526983234382605828120) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14832738445) (lf 111061479538730) (lf 14832738445) (lf 14832738445)) (node (lf 138554573144236) (lf 1098956382592204814) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 918828892453707914) (lf 783715955024183312) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11363716799950966136868) (lf 8043618172535514284062) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 133055269994707) (lf 639585922064695304) (lf 133055269994707) (lf 133055269994707)) (node (lf 69827109511223) (lf 9076545771971115532324) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 117659959279768) (lf 1144008874291871788) (lf 117659959279768) (lf 117659959279768)) (node (lf 4094009373) (lf 9372062982216054931510) (lf 4094009373) (lf 4094009373)) (node (lf 51133398212635) (lf 639588115719241740) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153061708850118846) (lf 9076870032243798425638) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 14966579343) (lf 1117012565295038554) (lf 14966579343) (lf 14966579343)) (node (lf 1736904) (lf 1157559254048997388) (lf 1736904) (lf 1736904)) (node (lf 9371950412022486253726) (lf 1098955283080577036) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3473695) (lf 1098987168917782598) (lf 3473695) (lf 3473695)))) (node (node (node (lf 92919001391241) (lf 3514795) (lf 92919001391241) (lf 92919001391241)) (node (lf 91277957943850287122169870) (lf 6346391615862070296604) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858267791) (lf 141303216980018) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203773485231) (lf 7748380193164053757978) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 113811198713999) (lf 819744752580083736) (lf 113811198713999) (lf 113811198713999)) (node (lf 1107989974287311014) (lf 9371765736944066543656) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16443449557) (lf 7453223270889304653832) (lf 16443449557) (lf 16443449557)) (node (lf 9372063017957968363734) (lf 7453376408669798318116) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 50029859676187) (lf 927840490224205876) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341791) (lf 9298276008120105762874) (lf 4228341791) (lf 4228341791)) (node (lf 999920078253867210) (lf 693631316616495116) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227907) (lf 108859839004714) (lf 3227907) (lf 3227907))) (node (node (lf 29140078370853) (lf 6862891436130552741904) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166964745) (lf 738675003700289562) (lf 48933166964745) (lf 48933166964745)) (node (lf 2105565) (lf 7453223274187839537166) (lf 2105565) (lf 2105565)) (node (lf 3309867) (lf 1098993765987549266) (lf 3309867) (lf 3309867)))) (node (node (node (lf 5033287691) (lf 3277175) (lf 5033287691) (lf 5033287691)) (node (lf 3288719401) (lf 9371729701549977747484) (lf 3288719401) (lf 3288719401)) (node (lf 8781650092566125265038) (lf 111058862293025) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175194289) (lf 1071941381091901466) (lf 16175194289) (lf 16175194289))) (node (node (lf 82209907356971112272592904) (lf 1134996726765027356) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12416622761) (lf 9372080991117006307372) (lf 12416622761) (lf 12416622761)) (node (lf 135804116164807) (lf 891787497708011528) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712114361) (lf 1071946879455838244) (lf 16712114361) (lf 16712114361))) (node (node (lf 981871590655615114) (lf 918836589504331834) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 17114325167) (lf 9372026969911710318676) (lf 17114325167) (lf 17114325167)) (node (lf 8389369885) (lf 8781397853597086302220) (lf 8389369885) (lf 8389369885)) (node (lf 3227913) (lf 909835981346619442) (lf 3227913) (lf 3227913))) (node (node (lf 1324087980348203014) (lf 9371765723749927010320) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 14564270217) (lf 1098966830100152346) (lf 14564270217) (lf 14564270217)) (node (lf 1958119) (lf 891790796242894862) (lf 1958119) (lf 1958119)) (lf 3424567)))) (node (node (node (node (lf 155659) (lf 3260747) (lf 155659) (lf 155659)) (node (lf 11342749833) (lf 7526974227183351070744) (lf 11342749833) (lf 11342749833)) (node (lf 1495245659191222284) (lf 1157533967026012198) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 1958123) (lf 7748542316153569624078) (lf 1958123) (lf 1958123))) (node (node (lf 81000834017453136398098436) (lf 3506557) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 32439284441139) (lf 8043537107742221467678) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948553) (lf 630578722809937928) (lf 16174948553) (lf 16174948553)) (node (lf 139104664576181) (lf 9076870025646728658970) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14295670941) (lf 981877088682983464) (lf 14295670941) (lf 14295670941)) (node (lf 104466222637210) (lf 9371873829932193398836) (lf 104466222637210) (lf 104466222637210)) (node (lf 16711885015) (lf 9002920909869565952008) (lf 16711885015) (lf 16711885015)) (node (lf 69827243729007) (lf 8781541983078813581350) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1302559) (lf 1135020366734786638) (lf 1302559) (lf 1302559)) (node (lf 1548449) (lf 1071945231127920648) (lf 1548449) (lf 1548449)) (node (lf 6375989279) (lf 7748524300655548481548) (lf 6375989279) (lf 6375989279)) (node (lf 3490073) (lf 8781560015069509140550) (lf 3490073) (lf 3490073)))) (node (node (node (lf 40133315338245) (lf 3359063) (lf 40133315338245) (lf 40133315338245)) (node (lf 103915460010125) (lf 9150296712871999160344) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232104534087) (lf 141303216980010) (lf 52232104534087) (lf 52232104534087)) (node (lf 1957999) (lf 738675004639838234) (lf 1957999) (lf 1957999))) (node (node (lf 43432789811215) (lf 900809545336029200) (lf 43432789811215) (lf 43432789811215)) (node (lf 16443154597) (lf 9371783745845017919518) (lf 16443154597) (lf 16443154597)) (node (lf 1531274456747122770) (lf 693629112761401352) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 1684415537923153974) (lf 909817289648717860) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1261056276323049480) (lf 900815593925050414) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 12685107373) (lf 9298077849736501100602) (lf 12685107373) (lf 12685107373)) (node (lf 67626341195803) (lf 8781289767206029213708) (lf 67626341195803) (lf 67626341195803)) (node (lf 2105473) (lf 108856349179946) (lf 2105473) (lf 2105473))) (node (node (lf 1318945) (lf 1144046257687216240) (lf 1318945) (lf 1318945)) (node (lf 47834057990151) (lf 693632416597884942) (lf 47834057990151) (lf 47834057990151)) (node (lf 761889) (lf 693632411296284686) (lf 761889) (lf 761889)) (node (lf 3162407) (lf 9076743951245441122378) (lf 3162407) (lf 3162407)))) (node (node (node (lf 92369178460297) (lf 3285391) (lf 92369178460297) (lf 92369178460297)) (node (lf 131403519221903) (lf 8043492070646436053020) (lf 131403519221903) (lf 131403519221903)) (node (lf 113813078204559) (lf 17247977522) (lf 113813078204559) (lf 113813078204559)) (node (lf 9372026984762366017742) (lf 747682208726433818) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 113811198828687) (lf 927831143637172248) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825655833) (lf 9372080988917983051816) (lf 3825655833) (lf 3825655833)) (node (lf 2007253) (lf 9076536749378697986056) (lf 2007253) (lf 2007253)) (node (lf 9372063017957162926262) (lf 9076689887159191650340) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 85232590831888008332066826) (lf 1080962877555081268) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8523341879) (lf 9372081006510169096264) (lf 8523341879) (lf 8523341879)) (node (lf 990912328639266970) (lf 7305649320498383061004) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293443) (lf 1107996566926999594) (lf 3293443) (lf 3293443))) (node (node (lf 3020201989) (lf 6346391609265000529936) (lf 3020201989) (lf 3020201989)) (node (lf 1646791) (lf 88521021145114) (lf 1646791) (lf 1646791)) (node (lf 1777825) (lf 9076536752677232869390) (lf 1777825) (lf 1777825)) (node (lf 3359023) (lf 1108016358405095534) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9597722763) (lf 3408249) (lf 9597722763) (lf 9597722763)) (node (lf 3288702993) (lf 7527109337371195686940) (lf 3288702993) (lf 3288702993)) (node (lf 5436465225) (lf 115459526443090) (lf 5436465225) (lf 5436465225)) (node (lf 16174948529) (lf 7453376403172240179226) (lf 16174948529) (lf 16174948529))) (node (node (lf 79724190736521) (lf 819744752982736926) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622825) (lf 8855274920576303972398) (lf 16711622825) (lf 16711622825)) (node (lf 16577716439) (lf 1098953083654062088) (lf 16577716439) (lf 16577716439)) (node (lf 69827377979451) (lf 891803990382428198) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1286173) (lf 981886984287633466) (lf 1286173) (lf 1286173)) (node (lf 516145) (lf 9372062999808240975958) (lf 516145) (lf 516145)) (node (lf 14832853149) (lf 76969169731596) (lf 14832853149) (lf 14832853149)) (node (lf 3244301) (lf 1107994367903711282) (lf 3244301) (lf 3244301))) (node (node (lf 1035927981128999074) (lf 8043618164838932889616) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 12175256455500821782538) (lf 84671053381658) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16577847527) (lf 1098956382188945422) (lf 16577847527) (lf 16577847527)) (lf 3375425)))) (node (node (node (node (lf 872488965) (lf 3457357) (lf 872488965) (lf 872488965)) (node (lf 32438747488267) (lf 9297861658262689251352) (lf 32438747488267) (lf 32438747488267)) (node (lf 1679563) (lf 1157559255793827878) (lf 1679563) (lf 1679563)) (node (lf 16175161517) (lf 8781596013080202592270) (lf 16175161517) (lf 16175161517))) (node (node (lf 95118293049483) (lf 3441023) (lf 95118293049483) (lf 95118293049483)) (node (lf 1378133375302656018) (lf 7600842271570151194654) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 1728595) (lf 639585916695986184) (lf 1728595) (lf 1728595)) (node (lf 139104664330421) (lf 1107970178916728858) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14228553884) (lf 1144006675268616232) (lf 14228553884) (lf 14228553884)) (node (lf 1548349) (lf 8043618185729653817398) (lf 1548349) (lf 1548349)) (node (lf 14564368537) (lf 945830696726446088) (lf 14564368537) (lf 14564368537)) (node (lf 115457138711704186634616894) (lf 8781559997477323096102) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10551960982613844549646) (lf 1135023665269669972) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 2105529) (lf 725164211797442572) (lf 2105529) (lf 2105529)) (node (lf 17114587355) (lf 8781559983183671934988) (lf 17114587355) (lf 17114587355)) (node (lf 3375389) (lf 8781596043866528170054) (lf 3375389) (lf 3375389)))) (node (node (node (lf 40134926016521) (lf 3539287) (lf 40134926016521) (lf 40134926016521)) (node (lf 1433647) (lf 9371765728147973521432) (lf 1433647) (lf 1433647)) (node (lf 61028197556239) (lf 135247849406497) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826438094895) (lf 8781388854094412939290) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 81605370651179753903570950) (lf 1116982327450206224) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 34638307680295) (lf 8043744273325080887326) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564368595) (lf 8781343808202534502408) (lf 14564368595) (lf 14564368595)) (node (lf 140204444672231) (lf 1107975676205809700) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1253513) (lf 981880387217866798) (lf 1253513) (lf 1253513)) (node (lf 12685058205) (lf 9371873833230728282170) (lf 12685058205) (lf 12685058205)) (node (lf 67626072629275) (lf 6125012663782550487052) (lf 67626072629275) (lf 67626072629275)) (node (lf 1056881) (lf 134148203626538) (lf 1056881) (lf 1056881))) (node (node (lf 270353) (lf 5756068777307456864272) (lf 270353) (lf 270353)) (node (lf 1468220762757849094) (lf 141296773971982) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 106390194915959185433296928) (lf 8781343811501069385742) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3309863) (lf 1071967770176766026) (lf 3309863) (lf 3309863)))) (node (node (node (lf 900812294652559497) (lf 3408241) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 855780697969049742) (lf 9371657643955939688476) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 131406606491847) (lf 1157559257941311558) (lf 131406606491847) (lf 131406606491847)) (node (lf 9372026984762097385646) (lf 945840589646413850) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 927837191354318991) (lf 1080953530968047640) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8120639541) (lf 9371765739143089799212) (lf 8120639541) (lf 8120639541)) (node (lf 12618104422856315822162) (lf 7305658325498614562824) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 113643749955258445950812216) (lf 9002920925262728740900) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 102815008792731) (lf 837769597188259894) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325111) (lf 9372026965513663807564) (lf 12819325111) (lf 12819325111)) (node (lf 6241869901) (lf 9002749775282748817420) (lf 6241869901) (lf 6241869901)) (node (lf 3416479) (lf 1108000964973576234) (lf 3416479) (lf 3416479))) (node (node (lf 810742502202319010) (lf 7895918111459421437968) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 14564270279) (lf 891801247240732698) (lf 14564270279) (lf 14564270279)) (node (lf 1925351) (lf 7305658328797149446158) (lf 1925351) (lf 1925351)) (lf 3195187))) (node (node (node (lf 13624270987) (lf 3506553) (lf 13624270987) (lf 13624270987)) (node (lf 7583703057) (lf 9297996768450533867548) (lf 7583703057) (lf 7583703057)) (node (lf 7583965261) (lf 134151224115316) (lf 7583965261) (lf 7583965261)) (node (lf 135256306770130) (lf 9076689881661633511450) (lf 135256306770130) (lf 135256306770130))) (node (node (lf 114908697043081) (lf 927831144039825438) (lf 114908697043081) (lf 114908697043081)) (node (lf 67624059232299) (lf 9371864819434403758126) (lf 67624059232299) (lf 67624059232299)) (node (lf 5973401685) (lf 909801896485994504) (lf 5973401685) (lf 5973401685)) (node (lf 1702428837122097210) (lf 1098969576328478758) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 10478020867438799962124) (lf 1144016570873266234) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 466993) (lf 9372081016405773746266) (lf 466993) (lf 466993)) (node (lf 16980353229) (lf 1071933684510441484) (lf 16980353229) (lf 16980353229)) (node (lf 3244303) (lf 1098989367538040882) (lf 3244303) (lf 3244303))) (node (node (lf 89462576903014139050622984) (lf 8043681215233716191248) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 120410416455883) (lf 90163309215777) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577781927) (lf 909805195020877838) (lf 16577781927) (lf 16577781927)) (lf 3506497)))) (node (node (node (node (lf 2617319431) (lf 3195219) (lf 2617319431) (lf 2617319431)) (node (lf 1342104577880973322) (lf 6420178589958019465240) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 1712333) (lf 108856349114401) (lf 1712333) (lf 1712333)) (node (lf 16980517037) (lf 9003083042754686468110) (lf 16980517037) (lf 16980517037))) (node (node (lf 112711552868493) (lf 734170311808974864) (lf 112711552868493) (lf 112711552868493)) (node (lf 33538661834789) (lf 8043591150937750011934) (lf 33538661834789) (lf 33538661834789)) (node (lf 1522266157712302098) (lf 7748272096877392019464) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 1135041812513849524) (lf 7453232293481722200100) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 14429905049) (lf 927836092177694764) (lf 14429905049) (lf 14429905049)) (node (lf 8389107771) (lf 9371864823832450269238) (lf 8389107771) (lf 8389107771)) (node (lf 1794139) (lf 1098953084057321480) (lf 1794139) (lf 1794139)) (node (lf 140204310388927) (lf 9002956955159259398182) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 105014032031887) (lf 1117010366271782998) (lf 105014032031887) (lf 105014032031887)) (node (lf 9445588753034933305504) (lf 1157533965281181708) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967038111) (lf 8781596011980690964492) (lf 14967038111) (lf 14967038111)) (node (lf 3490077) (lf 9003083073541012045894) (lf 3490077) (lf 3490077)))) (node (node (node (lf 79791760605864921497911300) (lf 3408225) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 25841409253391) (lf 9372026936926361485336) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858300615) (lf 8658042922) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203907735787) (lf 747682203357724698) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 96216999387275) (lf 756694357796782104) (lf 96216999387275) (lf 96216999387275)) (node (lf 16577405111) (lf 9371927861033094037534) (lf 16577405111) (lf 16577405111)) (node (lf 1745107) (lf 6125057697579801018376) (lf 1745107) (lf 1745107)) (node (lf 140204310421719) (lf 945846087204618276) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14564139161) (lf 1144009973803499566) (lf 14564139161) (lf 14564139161)) (node (lf 16980091037) (lf 9298140900131284402234) (lf 16980091037) (lf 16980091037)) (node (lf 121510733373595) (lf 7453178237092054122508) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105585) (lf 945864778902454314) (lf 2105585) (lf 2105585))) (node (node (lf 1319057) (lf 6862873421732043227152) (lf 1319057) (lf 1319057)) (node (lf 126457663258823) (lf 1157555955648282638) (lf 126457663258823) (lf 126457663258823)) (node (lf 2105567) (lf 6125057700878335901710) (lf 2105567) (lf 2105567)) (node (lf 3522857) (lf 9003083080138081812562) (lf 3522857) (lf 3522857)))) (node (node (node (lf 2885787659) (lf 3506545) (lf 2885787659) (lf 2885787659)) (node (lf 8781505959783715618958) (lf 8043555121041219354652) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781650092566125297862) (lf 1157555959674814538) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1657395039200722992) (lf 84670582964250) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 26939175854093) (lf 837759151358033948) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416639157) (lf 9371873825534146887724) (lf 12416639157) (lf 12416639157)) (node (lf 16577667287) (lf 9002758780282980319240) (lf 16577667287) (lf 16577667287)) (node (lf 136905775554777) (lf 9002956954059747770404) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 102815008776331) (lf 981884785264377910) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819292335) (lf 9371927887421373104206) (lf 12819292335) (lf 12819292335)) (node (lf 8389369941) (lf 747674507313201164) (lf 8389369941) (lf 8389369941)) (node (lf 3547567) (lf 130850071887914) (lf 3547567) (lf 3547567))) (node (node (lf 1368103) (lf 7600842263873569800208) (lf 1368103) (lf 1368103)) (node (lf 1777865) (lf 945844442769276954) (lf 1777865) (lf 1777865)) (node (lf 1925283) (lf 9002758783581515202574) (lf 1925283) (lf 1925283)) (lf 3326259))) (node (node (node (lf 24740152582149) (lf 3277179) (lf 24740152582149) (lf 24740152582149)) (node (lf 16174686383) (lf 8043735265026314502172) (lf 16174686383) (lf 16174686383)) (node (lf 7583965201) (lf 630578717441228808) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867061) (lf 9002920919765170602010) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7674638256168252850312) (lf 783718705078321192) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 67624193450027) (lf 8855419035764380090414) (lf 67624193450027) (lf 67624193450027)) (node (lf 5973385289) (lf 1107960283043086344) (lf 5973385289) (lf 5973385289)) (node (lf 14020102025499227619420) (lf 909818389160411174) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10478164998020239958028) (lf 1144024267454660680) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 96718788214909369626001440) (lf 88521021857818) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087639) (lf 891789696731332620) (lf 6376087639) (lf 6376087639)) (node (lf 3440913) (lf 1098993765584617522) (lf 3440913) (lf 3440913))) (node (node (lf 11342766245) (lf 9372026932528314974224) (lf 11342766245) (lf 11342766245)) (node (lf 981897982156300426) (lf 1157536165915082788) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16712081577) (lf 1107963581577969678) (lf 16712081577) (lf 16712081577)) (lf 3211591))))) (node (node (node (node (node (lf 155653) (lf 3457353) (lf 155653) (lf 155653)) (node (lf 11879653541) (lf 6420169582758764707864) (lf 11879653541) (lf 11879653541)) (node (lf 1495245659191222346) (lf 91262283989025) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 131956832010408) (lf 9002902898769591320590) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 80999653353768227677749252) (lf 3416479) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16174686377) (lf 9372026939125384740892) (lf 16174686377) (lf 16174686377)) (node (lf 14027432137) (lf 8781280757807751200776) (lf 14027432137) (lf 14027432137)) (node (lf 7852433461) (lf 9076743924857162055706) (lf 7852433461) (lf 7852433461))) (node (node (lf 12147990681) (lf 918826693899681832) (lf 12147990681) (lf 12147990681)) (node (lf 94905178124558541550665754) (lf 8043618184630142189620) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901657) (lf 891787501197901832) (lf 8120901657) (lf 8120901657)) (node (lf 16980549821) (lf 91267652796454) (lf 16980549821) (lf 16980549821))) (node (node (lf 12684861581) (lf 981897979403911246) (lf 12684861581) (lf 12684861581)) (node (lf 2105535) (lf 74769609531400) (lf 2105535) (lf 2105535)) (node (lf 8523604055) (lf 1107962482066341900) (lf 8523604055) (lf 8523604055)) (node (lf 3408153) (lf 134148606820402) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1122313) (lf 3391829) (lf 1122313) (lf 1122313)) (node (lf 11068316686594672459788) (lf 7600770210677578252312) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1695823) (lf 141300800765994) (lf 1695823) (lf 1695823)) (node (lf 131957100478636) (lf 1107963581846962190) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 918828892453732493) (lf 810737552788455440) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416622757) (lf 8855274911780210950174) (lf 12416622757) (lf 12416622757)) (node (lf 133055538430163) (lf 6051225685288554807304) (lf 133055538430163) (lf 133055538430163)) (node (lf 66528440148023) (lf 747687706284572708) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14362787992) (lf 810743601377476654) (lf 14362787992) (lf 14362787992)) (node (lf 8389107757) (lf 9372080996614564446262) (lf 8389107757) (lf 8389107757)) (node (lf 67626206978075) (lf 639588116256112652) (lf 67626206978075) (lf 67626206978075)) (node (lf 1153061708849987774) (lf 1071947978967466022) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 14966841503) (lf 1135026963804553306) (lf 14966841503) (lf 14966841503)) (node (lf 1736908) (lf 88520082276364) (lf 1736908) (lf 1736908)) (node (lf 778329) (lf 6051225688587089690638) (lf 778329) (lf 778329)) (node (lf 3490079) (lf 1107994368172539974) (lf 3490079) (lf 3490079)))) (node (node (node (lf 110511187435657) (lf 3539297) (lf 110511187435657) (lf 110511187435657)) (node (lf 91277957943850287122137102) (lf 6641539521041959993372) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405666967695) (lf 134151224066098) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203773452463) (lf 8781397861293667696666) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 96217938911371) (lf 837759151089598488) (lf 96217938911371) (lf 96217938911371)) (node (lf 1515577) (lf 8043618178033072422952) (lf 1515577) (lf 1515577)) (node (lf 16443482325) (lf 7748371176069194350600) (lf 16443482325) (lf 16443482325)) (node (lf 9372063017957968363702) (lf 7748524313849688014884) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 50031738724379) (lf 954862087988478004) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341883) (lf 9372062984415078187066) (lf 8523341883) (lf 8523341883)) (node (lf 8191345281055680184474) (lf 6125057699778824273932) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3252619) (lf 945866977925742634) (lf 3252619) (lf 3252619))) (node (node (lf 3020234789) (lf 7379400270195359711248) (lf 3020234789) (lf 3020234789)) (node (lf 1477229061658452038) (lf 738678859909857306) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 1810593) (lf 7748371179367729233934) (lf 1810593) (lf 1810593)) (node (lf 3326251) (lf 1108000965242306642) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2885902347) (lf 3309943) (lf 2885902347) (lf 2885902347)) (node (lf 3288719377) (lf 7896017197248293535772) (lf 3288719377) (lf 3288719377)) (node (lf 8781650092016033906830) (lf 111061479931978) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194321) (lf 1098962979258777626) (lf 16175194321) (lf 16175194321))) (node (node (lf 82209907429036952849072140) (lf 756694358199435294) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416622745) (lf 9371765740242601426990) (lf 12416622745) (lf 12416622745)) (node (lf 14430134471) (lf 909801896485928968) (lf 14430134471) (lf 14430134471)) (node (lf 16711884985) (lf 9076897052742051069988) (lf 16711884985) (lf 16711884985))) (node (node (lf 981886983952629915) (lf 927843788759089210) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325151) (lf 9372081013107238862932) (lf 17114325151) (lf 17114325151)) (node (lf 14832853205) (lf 9002758782482003574796) (lf 14832853205) (lf 14832853205)) (node (lf 3293449) (lf 945864778902454322) (lf 3293449) (lf 3293449))) (node (node (lf 100617059377319) (lf 7527109330774125920272) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 1107974029354909722) (lf 1663051) (lf 1663051)) (node (lf 2023655) (lf 909805195020812302) (lf 2023655) (lf 2023655)) (lf 3506487)))) (node (node (node (node (lf 1161938600137375748) (lf 3293515) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 12416524425) (lf 7600761203478323494936) (lf 12416524425) (lf 12416524425)) (node (lf 14027432139) (lf 909818389160312865) (lf 14027432139) (lf 14027432139)) (node (lf 1925323) (lf 8781559984283183562766) (lf 1925323) (lf 1925323))) (node (node (lf 86321394720907) (lf 3359103) (lf 86321394720907) (lf 86321394720907)) (node (lf 30240126951443) (lf 6862963501421172195358) (lf 30240126951443) (lf 30240126951443)) (node (lf 14027399313) (lf 5682236760618164142088) (lf 14027399313) (lf 14027399313)) (node (lf 139104933028053) (lf 1071941381897699354) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12080873624) (lf 1080956280485314600) (lf 12080873624) (lf 12080873624)) (node (lf 104466222637210) (lf 9372026952319524274228) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564384921) (lf 909801899707416584) (lf 14564384921) (lf 14564384921)) (node (lf 69827243728991) (lf 9002902911963730853926) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 10551960966121102983182) (lf 1144027565989544014) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 2105533) (lf 1157559253780561928) (lf 2105533) (lf 2105533)) (node (lf 8523603999) (lf 9002902897670079692812) (lf 8523603999) (lf 8523603999)) (node (lf 3244315) (lf 9002920943954426413126) (lf 3244315) (lf 3244315)))) (node (node (node (lf 40134925950981) (lf 3408215) (lf 40134925950981) (lf 40134925950981)) (node (lf 12684992677) (lf 9297870665461944008728) (lf 12684992677) (lf 12684992677)) (node (lf 61028197556295) (lf 134148203560993) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826572574799) (lf 7305649328194964455450) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 43433863553039) (lf 918823943845543952) (lf 43433863553039) (lf 43433863553039)) (node (lf 1098981675520925860) (lf 8043699237328807100446) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 12544308438262711230546) (lf 7305604282303086018568) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1684415537855774774) (lf 945846087204552740) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1261056277933719577) (lf 927837191689322542) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 12685107357) (lf 9371864826031473524794) (lf 12685107357) (lf 12685107357)) (node (lf 67626072694859) (lf 9002650696090946486284) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056895) (lf 111055640870954) (lf 1056895) (lf 1056895))) (node (node (lf 270367) (lf 1135043456478969976) (lf 270367) (lf 270367)) (node (lf 1468220762757857351) (lf 1157509776159227918) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 729169) (lf 7305604285601620901902) (lf 729169) (lf 729169)) (node (lf 3211559) (lf 945866980610162762) (lf 3211559) (lf 3211559)))) (node (node (node (lf 109961364504713) (lf 3309935) (lf 109961364504713) (lf 109961364504713)) (node (lf 131404458746023) (lf 8855148809891132719132) (lf 131404458746023) (lf 131404458746023)) (node (lf 131406606491851) (lf 909835981346619425) (lf 131406606491851) (lf 131406606491851)) (node (lf 9372026984762366017710) (lf 84665751126042) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 783713206245908618) (lf 954852741401444376) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8120639543) (lf 7600842279266732589100) (lf 8120639543) (lf 8120639543)) (node (lf 1761367) (lf 738665113867026440) (lf 1761367) (lf 1761367)) (node (lf 9372058511608756486326) (lf 891802894360690724) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 85232590957988797898440714) (lf 1116991674574110772) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4228243487) (lf 9371873843126332932172) (lf 4228243487) (lf 4228243487)) (node (lf 999919527894007962) (lf 7453223273088327909388) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3318163) (lf 111058862293034) (lf 3318163) (lf 3318163))) (node (node (lf 3557072901) (lf 6641539514444890226704) (lf 3557072901) (lf 3557072901)) (node (lf 13490512009) (lf 141297579278362) (lf 13490512009) (lf 13490512009)) (node (lf 2105553) (lf 738668412401909774) (lf 2105553) (lf 2105553)) (lf 3457327))) (node (node (node (lf 10403029131) (lf 3424633) (lf 10403029131) (lf 10403029131)) (node (lf 7583703085) (lf 8043618171436002656284) (lf 7583703085) (lf 7583703085)) (node (lf 7583965263) (lf 1157559260625666158) (lf 7583965263) (lf 7583965263)) (node (lf 16577896691) (lf 7748524308352129875994) (lf 16577896691) (lf 16577896691))) (node (node (lf 97316511015049) (lf 837759151492251678) (lf 97316511015049) (lf 97316511015049)) (node (lf 16711622809) (lf 9150422825756193669166) (lf 16711622809) (lf 16711622809)) (node (lf 16577650887) (lf 1107960283043020808) (lf 16577650887) (lf 16577650887)) (node (lf 68727731871803) (lf 909818389160345638) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 33537051025421) (lf 1080966176089964602) (lf 33537051025421) (lf 33537051025421)) (node (lf 516129) (lf 9372081014206750490710) (lf 516129) (lf 516129)) (node (lf 14832804045) (lf 891789696731267084) (lf 14832804045) (lf 14832804045)) (node (lf 3293453) (lf 108859839004722) (lf 3293453) (lf 3293453))) (node (node (lf 1035927981531652258) (lf 8855274904083629555728) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1486230763086635018) (lf 141297579933722) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 16040911047) (lf 1107963581577904142) (lf 16040911047) (lf 16040911047)) (lf 3408193)))) (node (node (node (node (lf 2483101701) (lf 3490125) (lf 2483101701) (lf 2483101701)) (node (lf 1342104577880981547) (lf 9371648634557661675544) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 13758980237) (lf 141298385240102) (lf 13758980237) (lf 13758980237)) (node (lf 16980467917) (lf 9002956941965119864846) (lf 16980467917) (lf 16980467917))) (node (node (lf 112710479093899) (lf 3473791) (lf 112710479093899) (lf 112710479093899)) (node (lf 1378133375436873746) (lf 8855220868584682405918) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 50033618231379) (lf 639585917232857096) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982863572) (lf 747687700915863588) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 116560313417880) (lf 783720904101576748) (lf 116560313417880) (lf 116560313417880)) (node (lf 4094124085) (lf 9297996782744185028662) (lf 4094124085) (lf 4094124085)) (node (lf 16711885001) (lf 9003083039456151584776) (lf 16711885001) (lf 16711885001)) (node (lf 115457138711704186097745982) (lf 9002920926362240368678) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 10671579279) (lf 1144030864524427348) (lf 10671579279) (lf 10671579279)) (node (lf 1450145) (lf 1157516373094875148) (lf 1450145) (lf 1450145)) (node (lf 14967070879) (lf 9002920912068589207564) (lf 14967070879) (lf 14967070879)) (node (lf 3391773) (lf 9002956972751445442630) (lf 3391773) (lf 3391773)))) (node (node (node (lf 40134926082057) (lf 3539291) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941189349415) (lf 8043618169236979400728) (lf 26941189349415) (lf 26941189349415)) (node (lf 61028197523471) (lf 141303753916458) (lf 61028197523471) (lf 61028197523471)) (node (lf 1648386740367253582) (lf 9002749782979330211866) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 81605370723237347941498886) (lf 1144003925214478352) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 65424633258023) (lf 8855419026968287068190) (lf 65424633258023) (lf 65424633258023)) (node (lf 14832804051) (lf 9002704737087451774984) (lf 14832804051) (lf 14832804051)) (node (lf 140204444672215) (lf 90168141103140) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1515673) (lf 1080959579020197934) (lf 1515673) (lf 1515673)) (node (lf 16980091061) (lf 8043735281518988918842) (lf 16980091061) (lf 16980091061)) (node (lf 104576584825608357357961242) (lf 693631311247785996) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105599) (lf 135247849472042) (lf 2105599) (lf 2105599))) (node (node (lf 1319071) (lf 5829855753602429288464) (lf 1319071) (lf 1319071)) (node (lf 118211393167559) (lf 1157533965415399438) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827037) (lf 9002704740385986658318) (lf 1827037) (lf 1827037)) (node (lf 3326247) (lf 9076897073632771997770) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1138699) (lf 3441009) (lf 1138699) (lf 1138699)) (node (lf 1071961176731410598) (lf 6862945485923151052828) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 122609439662223) (lf 141300532723782) (lf 122609439662223) (lf 122609439662223)) (node (lf 9372022478413690945710) (lf 1071941381091835930) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 927837191354310794) (lf 1134996726496591896) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 3825541145) (lf 7527109346167288709164) (lf 3825541145) (lf 3825541145)) (node (lf 12618104422856315822150) (lf 7453232278088559411208) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 13872528070710259286072) (lf 9076707901557701165092) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 120407194837147) (lf 900819991971561526) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325103) (lf 9372062994310682837068) (lf 12819325103) (lf 12819325103)) (node (lf 8389369947) (lf 9076536751577721241612) (lf 8389369947) (lf 8389369947)) (node (lf 3449251) (lf 115456908869674) (lf 3449251) (lf 3449251))) (node (node (lf 94569275629730) (lf 8043492064049366286352) (lf 94569275629730) (lf 94569275629730)) (node (lf 13490512009) (lf 909811792090505242) (lf 13490512009) (lf 13490512009)) (node (lf 1990887) (lf 7453232281387094294542) (lf 1990887) (lf 1990887)) (lf 3227955))) (node (node (node (lf 13624369291) (lf 3187075) (lf 13624369291) (lf 13624369291)) (node (lf 11879702701) (lf 9371783744745506291740) (lf 11879702701) (lf 11879702701)) (node (lf 5436448785) (lf 141303619731572) (lf 5436448785) (lf 5436448785)) (node (lf 2007157) (lf 891797396802551834) (lf 2007157) (lf 2007157))) (node (node (lf 6493974569610265067656) (lf 963859941058854942) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 67624059232283) (lf 8043708253324154880046) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973401673) (lf 945830694041829384) (lf 5973401673) (lf 5973401673)) (node (lf 1702429936633724986) (lf 1107976775717437478) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 10478164982626875817996) (lf 927851485340483656) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 466977) (lf 9372063014101892137072) (lf 466977) (lf 466977)) (node (lf 14832738461) (lf 1098955282677317644) (lf 14832738461) (lf 14832738461)) (node (lf 3260687) (lf 1107996566926999602) (lf 3260687) (lf 3260687))) (node (node (lf 10920724719606218145800) (lf 9371864802941729341456) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 113813212455051) (lf 90170758414372) (lf 113813212455051) (lf 113813212455051)) (node (lf 15503777959) (lf 945833992576712718) (lf 15503777959) (lf 15503777959)) (lf 3522881)))) (node (node (node (node (lf 4764803079) (lf 3227987) (lf 4764803079) (lf 4764803079)) (node (lf 1417261) (lf 6641539518842936737816) (lf 1417261) (lf 1417261)) (node (lf 14027432077) (lf 108860308766762) (lf 14027432077) (lf 14027432077)) (node (lf 16174915757) (lf 9076870019049658892302) (lf 16174915757) (lf 16174915757))) (node (node (lf 112711552966797) (lf 734172510832263184) (lf 112711552966797) (lf 112711552966797)) (node (lf 64325524299827) (lf 7600878300367170224158) (lf 64325524299827) (lf 64325524299827)) (node (lf 1522266157846519826) (lf 8781289765007005958152) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 1135043461982617780) (lf 7748380198661611896868) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 14429905055) (lf 963864889196724268) (lf 14429905055) (lf 14429905055)) (node (lf 4094074925) (lf 9371900852629469298742) (lf 4094074925) (lf 4094074925)) (node (lf 51133398278219) (lf 5682236762817187397644) (lf 51133398278219) (lf 51133398278219)) (node (lf 140204310257855) (lf 9076743931454231822374) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 122606218076303) (lf 1135024764781297750) (lf 122606218076303) (lf 122606218076303)) (node (lf 14295867593) (lf 1157536164304470028) (lf 14295867593) (lf 14295867593)) (node (lf 17114587343) (lf 9002956940865608237068) (lf 17114587343) (lf 17114587343)) (node (lf 3359007) (lf 9076870049835984470086) (lf 3359007) (lf 3359007)))) (node (node (node (lf 79791760605869319544422404) (lf 3440993) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 61026049810471) (lf 9372062965723380514840) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405666967755) (lf 17247977514) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203907735759) (lf 747682203894595610) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 113809185431691) (lf 774708756306296856) (lf 113809185431691) (lf 113809185431691)) (node (lf 12819292327) (lf 9372026940224896368670) (lf 12819292327) (lf 12819292327)) (node (lf 16443416787) (lf 738665108498317320) (lf 16443416787) (lf 16443416787)) (node (lf 140204310421687) (lf 1071946878650040356) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 14563877001) (lf 819754099167117364) (lf 14563877001) (lf 14563877001)) (node (lf 1564735) (lf 9371927876426256826426) (lf 1564735) (lf 1564735)) (node (lf 122610245066955) (lf 8781343810401557757964) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162371) (lf 1071965570347876394) (lf 3162371) (lf 3162371))) (node (node (lf 1351843) (lf 7822104113566684741648) (lf 1351843) (lf 1351843)) (node (lf 126458200129735) (lf 1157559254183215118) (lf 126458200129735) (lf 126458200129735)) (node (lf 1826977) (lf 738668407033200654) (lf 1826977) (lf 1826977)) (node (lf 3195179) (lf 9076870056433054236754) (lf 3195179) (lf 3195179)))) (node (node (node (lf 5033271307) (lf 3539313) (lf 5033271307) (lf 5033271307)) (node (lf 1071961176664227982) (lf 9297933718055750565916) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8191291231262545068174) (lf 1098989370558283850) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577380161132323012656) (lf 891797393312727066) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 44531361898509) (lf 927831143905607708) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416639145) (lf 9298140892434703007788) (lf 12416639145) (lf 12416639145)) (node (lf 122609976631495) (lf 9076545756577952743432) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130777) (lf 9076743930354720194596) (lf 16712130777) (lf 16712130777))) (node (node (lf 120407194820747) (lf 1116992774085738550) (lf 120407194820747) (lf 120407194820747)) (node (lf 12819292319) (lf 9298239990318203011150) (lf 12819292319) (lf 12819292319)) (node (lf 6241820701) (lf 7305658327697637818380) (lf 6241820701) (lf 6241820701)) (node (lf 3383707) (lf 1108019656671526954) (lf 3383707) (lf 3383707))) (node (node (lf 30239724216359) (lf 8855220860888101011472) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564270217) (lf 1157540563290570778) (lf 14564270217) (lf 14564270217)) (node (lf 1990819) (lf 9076545759876487626766) (lf 1990819) (lf 1990819)) (lf 3391797))) (node (node (node (lf 24740957921293) (lf 3309947) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879686313) (lf 8855419025868775440412) (lf 11879686313) (lf 11879686313)) (node (lf 14027448525) (lf 630578717978099720) (lf 14027448525) (lf 14027448525)) (node (lf 66528305913909) (lf 9076707896060143026202) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7674638256168252833928) (lf 810740302842593320) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 32439015923739) (lf 9371927869829187059758) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120901717) (lf 74774978379784) (lf 8120901717) (lf 8120901717)) (node (lf 14020102025499227619388) (lf 945847186716246054) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10537361549) (lf 981896879892283468) (lf 10537361549) (lf 10537361549)) (node (lf 1564861) (lf 1157502079175065608) (lf 1564861) (lf 1564861)) (node (lf 6376087631) (lf 909804095509250060) (lf 6376087631) (lf 6376087631)) (node (lf 3457297) (lf 115456908869682) (lf 3457297) (lf 3457297))) (node (node (lf 11879653543) (lf 9372062961325334003728) (lf 11879653543) (lf 11879653543)) (node (lf 1053955576194228362) (lf 1157555957124677668) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16174882985) (lf 78073513263118) (lf 16174882985) (lf 16174882985)) (lf 3227975))))) (node (node (node (node (node (lf 90119) (lf 3195211) (lf 90119) (lf 90119)) (node (lf 101716168319113) (lf 6862891440528599253016) (lf 101716168319113) (lf 101716168319113)) (node (lf 12249052440094493458444) (lf 91270269976614) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 136354878521512) (lf 9076689875064563744782) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 81000833945388945089052676) (lf 3441021) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16174686353) (lf 9372062967922403770396) (lf 16174686353) (lf 16174686353)) (node (lf 16174948557) (lf 9002641686692668473352) (lf 16174948557) (lf 16174948557)) (node (lf 139104933028083) (lf 945840592331096090) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14295474329) (lf 927833893154439208) (lf 14295474329) (lf 14295474329)) (node (lf 104466222637210) (lf 9371783757939645825076) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564384981) (lf 7748542312855034740744) (lf 14564384981) (lf 14564384981)) (node (lf 1153060609204125884) (lf 7453376409769309945894) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 14832345229) (lf 1080977171206242382) (lf 14832345229) (lf 14832345229)) (node (lf 1548473) (lf 1157533965012746248) (lf 1548473) (lf 1548473)) (node (lf 6376054815) (lf 76974001635340) (lf 6376054815) (lf 6376054815)) (node (lf 3424537) (lf 135248118464562) (lf 3424537) (lf 3424537)))) (node (node (node (lf 22541666164743) (lf 3424597) (lf 22541666164743) (lf 22541666164743)) (node (lf 97318390243469) (lf 8043492068447412797464) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523139655) (lf 115454224187425) (lf 44535523139655) (lf 44535523139655)) (node (lf 138554170245292) (lf 6125057707475405668378) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 1171471) (lf 819744752043212816) (lf 1171471) (lf 1171471)) (node (lf 12685058213) (lf 9150422816960100646942) (lf 12685058213) (lf 12685058213)) (node (lf 133055538446547) (lf 6125012661583527231496) (lf 133055538446547) (lf 133055538446547)) (node (lf 69826975031351) (lf 90163309264932) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14362787998) (lf 819750800632234030) (lf 14362787998) (lf 14362787998)) (node (lf 8389107741) (lf 8043681238323460374586) (lf 8389107741) (lf 8389107741)) (node (lf 52232909905995) (lf 7305550241306580729868) (lf 52232909905995) (lf 52232909905995)) (node (lf 1153061708313116862) (lf 9076897053841562697766) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 122608365592719) (lf 1144034163059310682) (lf 122608365592719) (lf 122608365592719)) (node (lf 1630279) (lf 141296640409612) (lf 1630279) (lf 1630279)) (node (lf 778321) (lf 6125012664882062114830) (lf 778321) (lf 778321)) (node (lf 3522847) (lf 8781596046065551425610) (lf 3522847) (lf 3522847)))) (node (node (node (lf 110512261177481) (lf 3211631) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318524477583) (lf 6862900449926877265948) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609439695047) (lf 141303619682354) (lf 122609439695047) (lf 122609439695047)) (node (lf 131407143362735) (lf 9002758790178584969242) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 113810124955787) (lf 900809545872900120) (lf 113810124955787) (lf 113810124955787)) (node (lf 3825655861) (lf 9371783751342576058408) (lf 3825655861) (lf 3825655861)) (node (lf 1810645) (lf 8781388844198808289288) (lf 1810645) (lf 1810645)) (node (lf 9372063017957968232630) (lf 8781541981979301953572) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 50031738740763) (lf 963869287243235380) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228309039) (lf 9372080998813587701818) (lf 4228309039) (lf 4228309039)) (node (lf 999920078253867162) (lf 738667307521572876) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260675) (lf 1071967769371164714) (lf 3260675) (lf 3260675))) (node (node (lf 3557105701) (lf 7600761199080276983824) (lf 3557105701) (lf 3557105701)) (node (lf 14027399367) (lf 747686059164614682) (lf 14027399367) (lf 14027399367)) (node (lf 1777873) (lf 8781388847497343172622) (lf 1777873) (lf 1777873)) (node (lf 3391789) (lf 9076897093423981297774) (lf 3391789) (lf 3391789)))) (node (node (node (lf 5033385995) (lf 3342711) (lf 5033385995) (lf 5033385995)) (node (lf 7583703087) (lf 8043591149838238384156) (lf 7583703087) (lf 7583703087)) (node (lf 1712209) (lf 141300801159242) (lf 1712209) (lf 1712209)) (node (lf 16175194289) (lf 1107970178647736346) (lf 16175194289) (lf 16175194289))) (node (node (lf 82209907429036952849072136) (lf 783715955963707422) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16711622837) (lf 7600896323561772761134) (lf 16711622837) (lf 16711622837)) (node (lf 16577650899) (lf 945830694041763848) (lf 16577650899) (lf 16577650899)) (node (lf 9445854497302812229816) (lf 1107975676474867748) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 981886983818403978) (lf 954865386523361338) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 516157) (lf 8855419057754612645974) (lf 516157) (lf 516157)) (node (lf 14832853197) (lf 9076545758776975998988) (lf 14832853197) (lf 14832853197)) (node (lf 3326217) (lf 1071965570347876402) (lf 3326217) (lf 3326217))) (node (node (lf 8486322024707362447522) (lf 7600896307069098344464) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 50033081294923) (lf 84670582890522) (lf 50033081294923) (lf 50033081294923)) (node (lf 1892551) (lf 945833992576647182) (lf 1892551) (lf 1892551)) (lf 3391803)))) (node (node (node (node (lf 1335435) (lf 3342667) (lf 1335435) (lf 1335435)) (node (lf 6789194545579406164104) (lf 7895909108658213191704) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14027432139) (lf 1157536166049300518) (lf 14027432139) (lf 14027432139)) (node (lf 16040943819) (lf 9002920913168100835342) (lf 16040943819) (lf 16040943819))) (node (node (lf 95117487743115) (lf 3383707) (lf 95117487743115) (lf 95117487743115)) (node (lf 1378133375436881971) (lf 8043555122140730982430) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 16174948497) (lf 6051171642093026263048) (lf 16174948497) (lf 16174948497)) (node (lf 139104933028021) (lf 9076897047244492931098) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14228357272) (lf 1116985077504344104) (lf 14228357272) (lf 14228357272)) (node (lf 12617998490) (lf 9372062981116543303732) (lf 12617998490) (lf 12617998490)) (node (lf 14564368585) (lf 8781596009781667708936) (lf 14564368585) (lf 14564368585)) (node (lf 69827243663423) (lf 891803993872318502) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 10551960982613844549658) (lf 981901277938794580) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1515697) (lf 1107974028146950152) (lf 1515697) (lf 1515697)) (node (lf 14967070935) (lf 891789700221157388) (lf 14967070935) (lf 14967070935)) (node (lf 3277083) (lf 9076707920249398837318) (lf 3277083) (lf 3277083)))) (node (node (node (lf 22541666230281) (lf 3424599) (lf 22541666230281) (lf 22541666230281)) (node (lf 11611185293) (lf 9371657641756916432920) (lf 11611185293) (lf 11611185293)) (node (lf 43435743043599) (lf 134151224066090) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826572574767) (lf 7453223280784909303834) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 43433863667727) (lf 927831143100301328) (lf 43433863667727) (lf 43433863667727)) (node (lf 1499191) (lf 8855364983772758523934) (lf 1499191) (lf 1499191)) (node (lf 1531287651155116117) (lf 7453178234893030866952) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 140204444672243) (lf 1071946878649974820) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10330573028833030774792) (lf 954858789453594670) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16980091067) (lf 8043708259921224646714) (lf 16980091067) (lf 16980091067)) (node (lf 50033349713947) (lf 639588121087950860) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056893) (lf 115454224252970) (lf 1056893) (lf 1056893))) (node (node (lf 270365) (lf 1144050655733727352) (lf 270365) (lf 270365)) (node (lf 1468216364308684806) (lf 1157516373229092878) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 729121) (lf 7453178238191565750286) (lf 729121) (lf 729121)) (node (lf 3227943) (lf 9003083075740035301450) (lf 3227943) (lf 3227943)))) (node (node (node (lf 109962438246537) (lf 3342703) (lf 109962438246537) (lf 109962438246537)) (node (lf 131403384938639) (lf 9150296715071022415900) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609439694991) (lf 1157536168196784198) (lf 122609439694991) (lf 122609439694991)) (node (lf 8855513644349823500462) (lf 891797393312661530) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 927828394321764490) (lf 963859940656201752) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3825639465) (lf 8855220876281263800364) (lf 3825639465) (lf 3825639465)) (node (lf 52232641470535) (lf 747672307753074696) (lf 52232641470535) (lf 52232641470535)) (node (lf 2039929) (lf 7748542328248197529636) (lf 2039929) (lf 2039929))) (node (node (lf 85232590957989897410068490) (lf 1135006073083625524) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8523341871) (lf 9371900864724097204300) (lf 8523341871) (lf 8523341871)) (node (lf 1810525) (lf 7748371178268217606156) (lf 1810525) (lf 1810525)) (node (lf 3326211) (lf 1071972167417741354) (lf 3326211) (lf 3326211))) (node (node (lf 10773132750418941878276) (lf 6862900443329807499280) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 14027399367) (lf 88521021210650) (lf 14027399367) (lf 14027399367)) (node (lf 1712289) (lf 747675606287958030) (lf 1712289) (lf 1712289)) (lf 3506479))) (node (node (node (lf 13624254603) (lf 3449251) (lf 13624254603) (lf 13624254603)) (node (lf 3288670225) (lf 8855274910680699322396) (lf 3288670225) (lf 3288670225)) (node (lf 5436465169) (lf 1157560360137310318) (lf 5436465169) (lf 5436465169)) (node (lf 16443662547) (lf 8781541976481743814682) (lf 16443662547) (lf 16443662547))) (node (node (lf 114908697059465) (lf 900809546275553310) (lf 114908697059465) (lf 114908697059465)) (node (lf 1531963) (lf 9297996778346138517550) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571270) (lf 74774978314248) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827243499579) (lf 945847186716180518) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 51129237069837) (lf 1116994973108994106) (lf 51129237069837) (lf 51129237069837)) (node (lf 499769) (lf 9372026973210245202010) (lf 499769) (lf 499769)) (node (lf 16980353237) (lf 909804095509184524) (lf 16980353237) (lf 16980353237)) (node (lf 3162383) (lf 945866977925742642) (lf 3162383) (lf 3162383))) (node (node (lf 1384489) (lf 9297996761853464100880) (lf 1384489) (lf 1384489)) (node (lf 1486237360156401674) (lf 90162772344865) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 16040911015) (lf 78073513197582) (lf 16040911015) (lf 16040911015)) (lf 3440961)))) (node (node (node (node (lf 2483134469) (lf 3359055) (lf 2483134469) (lf 2483134469)) (node (lf 1342097980676988938) (lf 6198817661073102192664) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 14832738507) (lf 3355787297) (lf 14832738507) (lf 14832738507)) (node (lf 15772262573) (lf 9076743918260092289038) (lf 15772262573) (lf 15772262573))) (node (node (lf 95118293082253) (lf 3506559) (lf 95118293082253) (lf 95118293082253)) (node (lf 1482805) (lf 9371729702649489375262) (lf 1482805) (lf 1482805)) (node (lf 1522266157846528083) (lf 7305550239107557474312) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1135043461982863540) (lf 747687701452734500) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 12282224793) (lf 819749701120606252) (lf 12282224793) (lf 12282224793)) (node (lf 4094124077) (lf 9371783759039157452854) (lf 4094124077) (lf 4094124077)) (node (lf 14564270233) (lf 9076870015751124008968) (lf 14564270233) (lf 14564270233)) (node (lf 115457138711701987074490430) (lf 909818392381833254) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 12819095707) (lf 981902377450422358) (lf 12819095707) (lf 12819095707)) (node (lf 2105521) (lf 76968632786956) (lf 2105521) (lf 2105521)) (node (lf 14967038159) (lf 9076707888363561631756) (lf 14967038159) (lf 14967038159)) (node (lf 3440925) (lf 9076743949046417866822) (lf 3440925) (lf 3440925)))) (node (node (node (lf 79790579942186610048679940) (lf 3318163) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 61026184060967) (lf 9297996766251510611992) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364644900102929465358) (lf 8187625505) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1648379043718479918) (lf 9076536759274302636058) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 81605370723245044522893318) (lf 734172511369134104) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11437512784544570728486) (lf 9150566932148176764958) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 14832804051) (lf 9076491713382424199176) (lf 14832804051) (lf 14832804051)) (node (lf 140204444672183) (lf 891802890870865956) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1777817) (lf 1116988376039227438) (lf 1777817) (lf 1777817)) (node (lf 12684992669) (lf 8855419042361449857082) (lf 12684992669) (lf 12684992669)) (node (lf 104576584825608357357895706) (lf 693631311784656908) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105597) (lf 8187691050) (lf 2105597) (lf 2105597))) (node (node (lf 1319069) (lf 6346364587667236257808) (lf 1319069) (lf 1319069)) (node (lf 1035945575865450695) (lf 909805195020738574) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1827033) (lf 9076491716680959082510) (lf 1827033) (lf 1827033)) (node (lf 3424553) (lf 1098989367941038154) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1006739467) (lf 3457393) (lf 1006739467) (lf 1006739467)) (node (lf 1071953480082833550) (lf 8043537106642709839900) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 131405532684431) (lf 1157540566511796298) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974385) (lf 1098962979258712090) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 1144003925751349272) (lf 1187857) (lf 1187857)) (node (lf 8120639529) (lf 8043618180232095678508) (lf 8120639529) (lf 8120639529)) (node (lf 14564384979) (lf 7748380183268449107976) (lf 14564384979) (lf 14564384979)) (node (lf 13872528070710125068344) (lf 909817292870205476) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 102814874558603) (lf 927841589735833654) (lf 102814874558603) (lf 102814874558603)) (node (lf 12819325087) (lf 9372081008709192351820) (lf 12819325087) (lf 12819325087)) (node (lf 6241869853) (lf 738667312890281996) (lf 6241869853) (lf 6241869853)) (node (lf 3482023) (lf 1099009158747635754) (lf 3482023) (lf 3482023))) (node (node (lf 98967322140834) (lf 9297870661063897497616) (lf 98967322140834) (lf 98967322140834)) (node (lf 1712329) (lf 909815645750247450) (lf 1712329) (lf 1712329)) (node (lf 1892515) (lf 7748380186566983991310) (lf 1892515) (lf 1892515)) (lf 3277107))) (node (node (node (lf 909811796654784651) (lf 3219847) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 11879702697) (lf 8043699236229295472668) (lf 11879702697) (lf 11879702697)) (node (lf 7583965257) (lf 5239505895649074839560) (lf 7583965257) (lf 7583965257)) (node (lf 8389599349) (lf 7748542322750639390746) (lf 8389599349) (lf 8389599349))) (node (node (lf 7674566190327676371080) (lf 981874339568369694) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 34638576115755) (lf 9298086850338686091310) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901719) (lf 1071931485487251464) (lf 8120901719) (lf 8120901719)) (node (lf 2072701) (lf 91267652730918) (lf 2072701) (lf 2072701))) (node (node (lf 10478164998020239958042) (lf 981894680869027912) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1056825) (lf 9372081028500401651824) (lf 1056825) (lf 1056825)) (node (lf 16980353181) (lf 1107962482066276364) (lf 16980353181) (lf 16980353181)) (node (lf 3293455) (lf 111058862293042) (lf 3293455) (lf 3293455))) (node (node (lf 10920724719606218129416) (lf 7896134284241535614992) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 120410282221707) (lf 1157533966891794468) (lf 120410282221707) (lf 120410282221707)) (node (lf 15503794345) (lf 1071934784022134798) (lf 15503794345) (lf 15503794345)) (lf 3547567)))) (node (node (node (node (lf 2617368583) (lf 3277139) (lf 2617368583) (lf 2617368583)) (node (lf 33538124898341) (lf 6862900447727854010392) (lf 33538124898341) (lf 33538124898341)) (node (lf 1810637) (lf 141300532297770) (lf 1810637) (lf 1810637)) (node (lf 16980222125) (lf 1071934784827932686) (lf 16980222125) (lf 16980222125))) (node (node (lf 918820095555379338) (lf 734173610343907344) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 64324987412517) (lf 7527109338470707314718) (lf 64324987412517) (lf 64324987412517)) (node (lf 120410953392339) (lf 9002650693891923230728) (lf 120410953392339) (lf 120410953392339)) (node (lf 2023543) (lf 8781397866791225835556) (lf 2023543) (lf 2023543))) (node (node (lf 12215107736) (lf 981879287706239020) (lf 12215107736) (lf 12215107736)) (node (lf 4094074909) (lf 9371927874227233570870) (lf 4094074909) (lf 4094074909)) (node (lf 67626206978131) (lf 6051171644292049518604) (lf 67626206978131) (lf 67626206978131)) (node (lf 140203773386943) (lf 945847189400862758) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 122608365592731) (lf 1144031964036055126) (lf 122608365592731) (lf 122608365592731)) (node (lf 14228750536) (lf 1157555955514064908) (lf 14228750536) (lf 14228750536)) (node (lf 14966972575) (lf 945832895749701644) (lf 14966972575) (lf 14966972575)) (node (lf 3408159) (lf 1071965571153510470) (lf 3408159) (lf 3408159)))) (node (node (node (lf 79791760605869320014209030) (lf 3473761) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 61026049810447) (lf 9372080980121890029592) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912858300559) (lf 111055640870945) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203907735727) (lf 7305658335394219212826) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 96217938927759) (lf 783715955561054232) (lf 96217938927759) (lf 96217938927759)) (node (lf 16577454263) (lf 9372062969021915398174) (lf 16577454263) (lf 16577454263)) (node (lf 16443449557) (lf 738665109035188232) (lf 16443449557) (lf 16443449557)) (node (lf 135805995245751) (lf 1107975676205875236) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1269787) (lf 837768497676632116) (lf 1269787) (lf 1269787)) (node (lf 4228341815) (lf 9298239979323086733370) (lf 4228341815) (lf 4228341815)) (node (lf 122610245066907) (lf 9002704739286475030540) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195139) (lf 1098987168514752554) (lf 3195139) (lf 3195139))) (node (node (lf 1368227) (lf 8043465042451602014224) (lf 1368227) (lf 1368227)) (node (lf 126458200178887) (lf 1157560353694859278) (lf 126458200178887) (lf 126458200178887)) (node (lf 1810649) (lf 738668407570071566) (lf 1810649) (lf 1810649)) (node (lf 3244331) (lf 1071972168223277138) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1812062219) (lf 3211639) (lf 1812062219) (lf 1812062219)) (node (lf 1450033) (lf 6862972507520915324956) (lf 1450033) (lf 1450033)) (node (lf 8781587041621250719886) (lf 1157559258209747018) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1657395039200477232) (lf 909811792090644506) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 26939175854089) (lf 981874339434151964) (lf 26939175854089) (lf 26939175854089)) (node (lf 12416639129) (lf 9372026947921477763116) (lf 12416639129) (lf 12416639129)) (node (lf 135804653068499) (lf 747672313121783816) (lf 135804653068499) (lf 135804653068499)) (node (lf 16712130745) (lf 945846089889234980) (lf 16712130745) (lf 16712130745))) (node (node (lf 120409073868939) (lf 1144014371850010678) (lf 120409073868939) (lf 120409073868939)) (node (lf 17114325175) (lf 9372062995410194464846) (lf 17114325175) (lf 17114325175)) (node (lf 8389369933) (lf 7453232280287582666764) (lf 8389369933) (lf 8389369933)) (node (lf 3178761) (lf 134148606820394) (lf 3178761) (lf 3178761))) (node (node (lf 1324083581899038726) (lf 9371729694952907980816) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 1646729) (lf 1071945232335880218) (lf 1646729) (lf 1646729)) (node (lf 133056612319394) (lf 747675611656667150) (lf 133056612319394) (lf 133056612319394)) (lf 3424565))) (node (node (node (lf 42333143965709) (lf 3342715) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879686289) (lf 9150566931048665137180) (lf 11879686289) (lf 11879686289)) (node (lf 14027448521) (lf 7305541231908302716936) (lf 14027448521) (lf 14027448521)) (node (lf 8389566549) (lf 909811795312066586) (lf 8389566549) (lf 8389566549))) (node (node (lf 3422773267) (lf 819747502097350696) (lf 3422773267) (lf 3422773267)) (node (lf 67623924949035) (lf 9372062977818008420398) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973385241) (lf 7453376393276635529224) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792889672658288700) (lf 1071947978161668134) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12684861595) (lf 1080976071694614604) (lf 12684861595) (lf 12684861595)) (node (lf 1564857) (lf 725164211529007112) (lf 1564857) (lf 1564857)) (node (lf 8523604059) (lf 945832893065084940) (lf 8523604059) (lf 8523604059)) (node (lf 3490065) (lf 1099009158747635762) (lf 3490065) (lf 3490065))) (node (node (lf 12416524455) (lf 9372080975723843518480) (lf 12416524455) (lf 12416524455)) (node (lf 1053962173263995018) (lf 1157559255659610148) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16711753897) (lf 7453376396575170412558) (lf 16711753897) (lf 16711753897)) (lf 3260743))))))
set_option maxRecDepth 524288 in
private def p34600 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11ec32f51098e6e1cd4592872b020e041458e8b030ab6441e1908702a1e70b641698a33020a2c0a805c3270ac61b5c381886b163722144414ae58e6a1ce45918ae515860b5c2498737164a1cac58d84bb16392ffe2e68399072e2ffa7f7c39d16312ffe04d80fc963719e427e855b0dae12b485a886a95cb2b9458bc66f20152b9639a8b170e761cdc329862307262b9484e8b0295cb1cd439c8b231632140439d8b2108ee1cdc592872b072e0e1433d82d30dae18042f485e310da304c636875510aa197c11b825515c92c5e39d87370ca6188c39a873916462c944af8393071a0e1458b909d160619ec5ff90f2962f19bc2fb85de95a721bc44347df8ba61cec39c87370c0618040e8839d0c51194e39a873916461cdc592895f0e56194c0e08ad31606076433d832105a6185c1518b1b0fbe157c3aa88870e052b4e3298ad30ba61cd439c8b230e761cdc592838d070a0c2458b8bff0cf22c747f7839d0c5207443014ad38bb243ba329c5d90e6a1ce45918737164a1cac1c6838515a6441c58186970cf60c841698c751862194c30b8b1b0abe1c0c44387550fbe0a8417f90f386122c5a569c5d90e721cdc879910915a5441e2ec87390e6e0e4c1c691070d2a0ab2883c60d0e6e1cd459285c30b760e341c2810b14d2441c1868549162e2c7c885c1450dda2fb2884c7350e722c8c39b8b2507260e3433d82ad1605441e39a895f188f01b40084bff98ea30c417f8c468ca7194c39b873b084218a2329c7350e722c8c39b8b250e760e5c1c682310c4618a42e985d90c020e7434a8b1d0cf22b4a328c6530ba61942569cc3117461cd41cb838d17fe08c41108ad2a20b018c1f6510398aa10b4638510185fe4076081901ca1ff01c40b450fd8e761cdc3058620a1f7127440fc00d103e212c3a350f98bda0efa87bc7bf10394126006803d0ebe1cf243ac03b0f571eac3afc8750ebd1ed63da9049076143d60388010a1e7132c34a50f18a5a126a877c7390e6e0aac34b50ed8e6a16742e850eb8ad605640c450e986ae056c0d450cba192432a52ed0e906360c5c52e50e994b20c9453950e7a17e1fba85ed0bd02f51b2e2dd87350d9543961c285bb0351055e0ab8010a1c7141c1d150b78b6642dc25750e18b6641d48588838a1830dec86087ee911b22344478880a1bf06dc1968353073543762ba83a4a1b7041c1d150d9a19a15127e6c38f06fe3f3286bc7fb0761431e23f859121a6431c2e883f321ab143c1d250d38aca159c1d250d187e61172867c7ed06f5431e23f90c70ba143362a484a0a197083c2f481eca19306f40df820ea18f0f2422e46cb88ba118c307864c8d8f1b1c2ea86caa18b1cb43988a3ca1870bfc14a50c18daa42fe3aa886ca17b16cc3ca8885107542e62a8857b217142ee0db8575013a062285cc4f3092a16cc25590b7907642d6442882490831d6442085b2a16716dc22e481590862052858c88f111942be1f98544a15b3b7c2978ed6a15722143ee50a98602287a853c49b214b053c40e878d90c21e32515ca2d0cf628aa851c27d066207441184c019802300c1cd50a182f60a8c3cb909f90de1f7a84bc513212d42760e8909b86620ab284cc4cb0559425e28b83a2a12b301c604839aa12717a42ef509186a60c1a847c78f211b212c3e0508b87da3fe410c47718ee221dc403508990122072843c83710f9421605b90838ee61ff2840cfd9100d41fe2f685dea0fb02dc3d7877390c21dca38bc72d0b0a1c5a3a0c7fb0e82201c1f6507b89c6129a83cc6d90d911d163b987450f5e077a83bc72d0b121c5a83ac72d0e2d41ce4428794a0e31ccc32e906f86f6215c42c87f0a0db12ec2524749800a000c0a7878f0e9241ae40583f0a0d322144295067903a21e64308878a0cb0f2c1db482b911e20aa40bc88f102d418e7fc8ffca0c31ef410b4fff9ffe1ef282fc2ab03b141762f586c896bb1cec39b873516c218bc5ae505b847a09045d950358a6240d2821d043075d200641b8800a0b30fc482bcff904354156030823b0435414e099810e8ea31d443e250518f861d36006874b8e9a1d2a7f4c3f11ff23fa2827cff1075d41363a887b4a0971ed41d990498ea2200a823c8770ee1405e80b81e2a08b008c39d87390c02180c1e081ef075e077c821c801106e1eca820c5e30c0140fe24d903d89520e9281dc49d207340cc1d950378bc6177a81ac4d107663f4c819c7fb10ee206a404c861101140c615a8294a05f0f2c1de502d882a0e92815c2b509a24072814c2932036126a813c83710414096425881ea047008c0f05021847a085a80fc73b0e6e104c310501d893a0a5480dc821106e1f6280cc01f0482078a80bc7ad0e821f4c14a50159fb21f4a809c5e708b540462f08c5ea01f0a7c149476990ea1da2806c4bb0225402e39c8737097a1a52804c84b0fad401e1f79005801a20244308742a00703ac800c06b01a13ffe7ec81de9ffb01a41f74fd180d23f427fdcff707e13fe63e18ff7906e20327fac06707e13fce1f883b31fe33f944034fef8e761ce43004fed80d600427f5cfdb04353fa6032821a9fcf1f0c10d4fe590ee1fea3dfc8610f7d3f8e0118fdc9fc313942534fdf87620f043004fdd83c63f6e3de8fd990ee1eb27ebc42d07653f56032823d04353f4e080849c9fa310b41f84fcf8046078a7e6c1bf04a5) (ReplayFast.packedGroup 6 0xe341c2837b221e04cc36986a50ca6045c55e8587068616cc5a08307027e449c0c680e116f9037e1b987350e721cec5ba872b221e1b5a06dc7350e76036c586886b0e722dd4395811b0ca60b34887810913c62d8a06dc7ed0f3e1e1439b87350e762ddc19381af22221ce45ba872b0b9a0e641cb82d3224628ec58c85a509ee2da408c811b157a194c1a4837b0326029c07c89fb01be1cec39a836b01b6064c08c8abc81bf1cd439d873916ea2c642808b4909ee2da42d28785224628ec16987ed0f3e1cdc5bb8327035e4444395811902362af4329834906f6064c13780df159201245be4b198e6a1cec39c8b7505a61cdc5bb867b1631449e41d879f0e6e1cd439d8b770ac606bc888873916ea1cac2e68399072e1a943298117157a161c2d9818d014e037407c89faa2470b4c0d785050259444639b87350e762ddc39c8b7500f2444451d81b10a0a0b6489187350e7626ac883d10700211ee642c87b8826306c4098512586f604bc3f7878790de1e1a891ca850ac62afc561812ca1330e640359098a2430e4c1c682aca23f1bb45b7511d87aa013288dc60b0c954466305864ca1cf439c1bd46cb8e761cd42e686cb0ca1445e2f186028f171e1c437877a8eb306c443987590f1604b288acb6302162c32889c53316dd444603c873b0e6a26ac39b8b770e5600448838a85035e158c1938abf0f361d644458703221f1cdc39a873b16ee1ce45ba86790cf62d8c0848b0ca21308fc60851078e6e1cec04a80930c5143f643990f390861e2a5b5cc0b183e08f46284ae180e6004255fc32702f52a1e33d9106947b1cec39c87370d2a176431149fd8e761ce439b86010ba6188a3aec5b301ca169c41f47578a5220e22d6c78710de20f22d3c7570ef90dbe3ad8834864b40f425487390e6a17341cc839708420e8c1b78325036206cc51e89fd008a03f2192c7390e6a0dbc81e8421064a16942d684f309fe2dac51e875d027e1cd439c873b16ea1cac2e68399072e04cc08d811901fa194c55f89fd0692169a3aec73506de1ce419284f316d613fc51e85ad0b4a40f421084130b8616ec1cc838d03122a1c2a487390e6a2dc439a87390e762dd439585cd07320e5c099811b023203f43298abf13fa0d240a185a784e6197c0c7857d90a214a6447879c864b1ce439a836f135e1cec5ba903d0826156c39585cd0b760c94294857d0eba16ca2bed03d08260dbc21085c307320e342d3857d03122b822bec7390e6a26bc2e685bb0afa2dc45878abf0b162d7c87a845ca173178c3264b0f82ba00422bec7390e6a26bc2e685bb0afa16045af8abf08ba031c0084ae18e721cd42e185bb15c215245b84ad395a6209a570c4a90e721cd439590b90b022dac55f88258232043a3aec46d08f62d7c4fe845d017a0042294c55b0e721cd439585c30b7620e441d883d0eba1d4c3aa879d0f2a20944418787095e12ac380868309262c3c2a18b710dda14c42968529168a05dc5ec8a8702a6041455f8a3d031e0da409643258e721cd44d7838d064e0c6c1928a87168a2b840ab90ba86df156c395867909fa12bc41288270ea61d5443588870e060dbc36b413182622b0c0bd485f90ee217a850d01b0521426603690e4a0d31ec480482909fdf04cc0924c138bae18025ffc52d2201075e0de81d696ab1ce439b8107020a1a725a9c7390e6e1cd45bc86a516d92d4634b8b4f82161a525a6c5b30dae42fc41e4b2d8e761ce43044b2389960e923eec67b06420a8436b87dd110a21aa590c393071a426258fc3df07411f1e39d87390bd2080430147818eb61e02112c26d064a089432f90690f8d2c760d790a090db0dec3f7875510da1b5a58cc72b10d61b5a584c5cd07320e5c02380fc95e71cec39c85e903f6180a53ccaf314f21cdc39d86290e7229a40e886210ba6180a579ca790e6e1cd44c0873916aa2d5c5848b030cf629a487e81d703f631b46188735072e0e1412a8c13047a2bca534c7370e7629a43144b038e761ce439b86970bb21882561c795110a1e1253cc7390e6a2d5439b8b5714f219ec5618b0894f31cdc39d862900f21cd45a9872b0b9a16ec1cb83850c4243f43068b0314f2025c4fa81b304e611ec32f885b0eb21dfc07280a704b2118457980ad16992c0e39a873716ae1cac2e185bb071a0e140d78563064e1c0c44587590f3605e409f830d0a922cb40a28b5095cb1d5c42b4ac38e6a1cdc5ab873916aa19e45a7873b021629e419385630e5606bc03c817b0f361d644458701130218843068c470e6a1cdc5ab85c30b760e341c2830d0a922cb43768b5094d30e5c1c68230900b216440247bb8eb61eea519c0750021278e27e86d68ca7194c39a873916461cec39b862113c613f42808fef1639278e572873b0e6e194c31087350e722c8c592872b0b8616ec4f186790cf62c7458181090216104c5198a690362158c1938ac30ea61e5444181770e0204fc2a28b1f0a6214cc62b4ac38e6a1ce459182d903621e1409649e38e6a1ce4591873b16421cdc592872b0b9a0e641cb8bff14d206bc2b1832720161c0c1b982d705b2220c4458ac314661d4c3ac88530f36197c0bd847708f601e458c89e3009203f25ffc73b0e6e194c31086230e6a1ce45918b210e5643cc36b886b10da21cc3a987550eb2220c42a878b221228cc0d88131004a2ffc4f1910d84e6)) (q (ReplayFast.packedGroup 6 0x10b45e68c250e6a170c2dd8c3d0a9214cc3858b5a9633170c1c6839915c601c40c48bcd0e761cdc2e98621082630942f18c2b0b760e5c1c281db04aa30f418685490a662c64592c70b0bca30d258cc0710e6a036c20387850c62031c5ad4ae3872e0e4c1c6838500de01ac58682590bd217945714b1188421882586c5d30b9a16ec56f85ed08b92b8e84a8c3518561cd42e685bb00de01ac61284611766416c2198af90e1630f256fc73b0e6a0e5c1c286510c9617bc1294acb84fe03e2564c59909dd2afe15a82ff03c62af67ed82149577123c14380fa951311f48684a87890a159c2e8465d8e661972542c48d01f129a6349856f0e0d27f619387008f4f14242cb847f0ba11d5e30586548a6b16cc3ab819286df063c29a836f0f4d1e2630f83a48eff13e4096417b836601fc2b0817a8e5706bc191807d02f517de397855b0d061c0a2e4c66f097a12922d6c2d90a0a16cc2d6812c82e71cd439b85c302e61e24038838d073201ac0c48a890b9a0e5c39c873b13fa03f44ff80db035e029c395910d10b6210c3bf80e500fa2b8c03f8b570b9217dc301839d2146044a2fbc0db0e6a1cdc2e68397073205cc3c4806b071a170c39c873b00e627f407e89ff08f609cc0388189151206bc27e8b790b760e142f485e30bee095422d8acb16022d8416b8631173e2f846088c2b02da08e483845c982e61e2403984fd0e6e1cd439d87390b9a17242dd8397070a2d2c1d18601097617942f485e309de095422d8b6d16022d841d48b6a93fb0f7c30486010416174c1b447898e6e1cd44d880108d971ed40f044ab897604420b9c17309560f2c0b944fd879612ae39d87390bce18020b9c73b0e722aec54385e9095605cc30044ab872e0e1439a87370b9a0e644fe80fb13fe16ec2318259150905ce39d87350e6e17341cb839913fa03ec4ff8abb0e722a1c2f4860302e6036c23d827303662de439585c90b7618ac365865d03ca215c5928859059a29a4438878910520e745b284fd0daa1b5c34f8b530cfa13bc5888493025a12ac51f855d020a2a22543c7350e6e17341cb839913fa03ec4ff873b0e720e4c543820f222d2aee39a87370b9a0e5c1cc89fd01f627fc1c28af3150e178c12986ca82e71cdc39a89b102e62af45604173957617341cb839913fa03ec55f87370e6a2aec544807901b617341cb839913fa03ec4ff847b04e6170c2dd845d16c205cc09f81430a922dca55fc41500de027a55ed09900212aee39b87351362441a4fec3df0e6a1cdc4fe8a3f0e721cec3048201008627fc8208a878b9a16ec1cb8385150d27f639b8735136204a402680110b9a0e5c1cc80f9011e27f2543c46304b62a1639b873516c2036c58086310e6e1cd45b0873b160219440568bba9507216c53cc8430efd0396139847b01c929d639c87350bca1b0a3cec4cb0f330f7c1d1477d8cda17942ef4173836602ac2c580e50ef21df444788590f3a1e640c8836702e51396272812094c70f341d04a53837a004251dc1b105b2141409690fd0dad27ee445879b90861e6a4f1c66d0bbd1e163c28a8314ea051c52947858f0a2aac0a18b3c8fdb1fb44f18301060630624f1cc3d05fa312a441c14717d91d6e3ad87a68fdb2f345f682ff17a11e56837865e8f0b05140a08aba8eab179c1e583ba8ea7183480f44078e6a101c531465386060862203c7370e6a2c0457e910b15e10dce0a28bec864b0f2c1d140db8e761cd42e685c307320e5c1c689ab2222036c5428189080e0dcc5aa8325002201c407c911c864b1cd439d83730e6e2ddc265832516c50dce1c691110b860e6439a873b01b62a141b9818913561cdc5bb801102ae43ac5a08b6f0dda31d2203c3732222194c2038ba28ca71cdc39c865309961a72329c7350e76036c542838d22220e5c08582ab046228f2203c7350e7617341cb8399222203f44fd8373171a03645de87350e760e6488885c3071a036c542818900e226ac00843738e6a1cec06d8a850e6e2ddc39c8b750cf219ec88a43698462188a070c60d08260ffa06fc755104e12ba06dc7370e6a1cec5bb856301b61d4c06f872b0e722dd44418a87161a0c9c38186752241037e06d875311061e5439b87350e762ddc19385630e561c0406f86210c1a1cdc39a873b16ee0c9c2b181af0b8616ec1c6838502ee0c2409f8b410a92447a06fc73b0e6a1cdc5bb873916ea0c9c06d87531106158c39587030cf22d8c1ce80df04162cb206fc0db0ea61e5439b87350e762ddc2b181af22221ce45ba85cd07320e5c07e89fb06d219ec5868abf00fa2b7c0e88b2d0e6a1cec06d875301c2037c5b143698e761cd406d875311061cdc5bb83270ac61cac38140e18e6a1cec441873716ee0c9c2b1873916ea1cac33c870281bb0c9c2b180dc81bf1cd439d85cd072e0e6488880fd13f6036c3a988110f2a1cdc5bb83270ac606bc2e185bb073a29e403f847502f2101c09f83e5174e152488940dd835e05ea06dc7350e7606bc39c8b750f0a036c51d850505b204b206dd1110e6a1ce439d85cd07320e5c06d89fb01fa010c022860881b71cd439c873b16ea036c5b484f710761e7c39b8b770ac606bc888872b01be0da41668653022e04cc55e85870b66064c07080dd16f9037e43587350e761ce45ba80db16d213dc06f883b0fda1e7c39b8b77064e158c0d791110e56) (ReplayFast.packedGroup 6 0x7560de81d483a706f40e941d9837a07620d4c1b503511c9e39a87268e4b1cd439247238e6a1c8a390c7350e411c1e39b8706957706ec55d47ef866e42ea0fac1f506f61fbc3dbc86f0f6d2f6614a87d704311fae3f5837a8feb0dec3fb87f497a30a5410d87d7a11a1f5a5e6c195019d2efe2f68457077d2ef60ca90fe975b3ff424d8ba7880640f24eec07113b92dde268852d16ee001c0048ba387e22e36844849c96ef13442968b77001640ea5bbc4d10a5a3fca232c1032055117e120823f1dd5097623285b908bd095e12b838104b9223e2e185bb071a0e142a4830b06e520865b28c108f97223c3e547fb86021bd2365c0230d951eb608184988d8f024c39d87391822310c6348c5b0046040c29686c7099a127440d88770ff63f7a363c10301261cec39c87350d861b1c33682af0c0631b40f781e10f661eb441b887710421f4c24d86850521215e23d85b3107e216442b910c96eb104c1fe4b6d98c2134462b4b6980423fca406c6f5210e20323a3cb17085a2ee235fc74700190fd608f86bf02410dce1b981730e6e1cd41fa4b6598860ad4637439982e60e625b1c0d901692d86049904496bf14c424d4b5d8a6212725adc2af099a220a5acd07d03c51dde41b877696af14c47e947438e860032418c81910b220c25aacbf70bc2314a431c84b10c521ee425887a96672ccc6374b1796822c5c6284b5396a608ec1208c2a96a744246044b4b87662d267f287bc968310cc21a8c4e966731442688c68962f10bc62d4b158046410c7e7484990c22122586d00507e12bfe0338afd8a660fc23a5c00d0e961eca441c02311052bee3858861109218e257cc22104312bde0348fe895eb1bd4833849c95c7065409347c58f8a1bd43f4887e95bf0ecc567c00d0ff621dc39f4acd90ee435a557c047019d2a5e15a9016952b01a439b873515f22bdc37586e920b12a4e38586388127024c4efc5d7002127760ca80d4908f21dc4234883a096078a203cb130dd22c520b9c6ef0dda05ca1fac37316b61bac5ac439994c21cd45ae86eb16b50dce39b8735165e2ccc3748b3084b721dc1e087fb075d057e034908a81272b8c5a58adf012601d462d825b047e319c0538aaf072e0e642e6806d01f20e1412c87350b76057c2f28c610e162be44ef8373015643a454b43738e6a05cc57e86ed15e1057e03a8c67014e0e5c1cc85cd00da03e439d87370b8616ec0af854302ba2c5c62f83f506e62bdc3758ae687eb1ce439a81730cee2bfa049c5d30e761cdc049862286e718b44ee80ab1529036e567862d1599024e12d80a70ba61cec39b809307ea2aba049cb0d071a0e14186839904b6029c872839715be096457187370b86024c037818901b6101c57d837315262bdc57a888315cd2bee39b8c7116322d021b9c4070e760dcc3168afa81b72b7c12d8b4915c5024e1c68385061a0e5c12d80a715be09645a58ae318b601dc04980da961b174c39d87370b8616ec2a483f70c412b7e12d80a70ba61cec39b8b0d07ea2b7a5a5c5d30e761cdc311825b014e0f945868ae300aa174c39d8737043a18842018b53169644125a9c25b014e0f945868433085e179c6284b4b901a20dc3e18217169308fc11d85e918212cae1cb80a7070a09641f285c30b760e34186854916562d245738b2f047e2c925a4c3e50b8616ec2a48399014e43942198b25154602bc5744b2b87ca170c2dd85490732029c87287370e6a2c6411f843315262be457b8af511071bac4414add8bea116a12dcb2b00e601ac2e685c3071a01c412d8add17b20e640c480c70e6a16ec1c2830d0a92319c3c285e318b6116c38585f118c12cae12d8add0ba61cec39b8bb907eb0fd43104add8b9a16ec1f285e320252abe2e685bb161a118212dc5d30e761cdc12d8add0c4601cc10e8b2b00e6316c0388bd90b860e341cc806b03122b8c39a85bb072e0e14186854918ce036c12a80c5155d036e5ec8c670606170c2dd85490e6e036c3858c610be6303c11e8b4195d21ba457740db8e6a036c203863116652cae571873b0e6a17bc2f585ed0ca2303c6308c4f0466008c6338abf18812b7612d85d315be2eec5dc8075175a0e6487285c3071a01bc0c485d30e761cdc39a83850c420fdc5e0830d0f0a1c2c2f28bbe84b7174c39d873704b6188a558c6e90dde2caa3f6cad70dd62b7212dc7ed00d601b45d685e307ca2b8c2e185bb071a0e1418685491782096c1818533165d1fb62f1821d0ba61cec39b862108061fb45584b2da0c608623f6c3970bc60e143f685e904a91fb62e18071071a0e14186839903121cec39b85d30c42100c2f1821d15c60154596880d106e1f0c3f68218965b0f942e185bb0a923ff41f68b2506e70dcc530c6330c62036a1b9c73b080e18b45758a610dde0dca592cbe10a6631c258ccbe1060631c2558c05517762ac41f6842d0bce2ed2558cae300aa203441b87c3042e416c2f48bae955f1e142f9870b18c1096e39a8397070a2eec5d68bc1085a14cc5da85f50be2096c5df870b01b618c457e4a938e761cd45588aaf0c5e2a4a571c5d50ba61cec39b85cd0b760e5c1c68ae30c42188c2098231184a178c6158b19176611842198c3d164a43bc6184b25964a1ce439a81730cee2d7a58cc73b0e6e174c3108413184a178c61585cd0b7601c458c8c090bea17cc60f845b186a))) (q (q (ReplayFast.packedGroup 6 0x2047fe817322052cae3a38b2b086610b45da4b2b8ea61d1c2e691190b76116c1cb8393071a0e145888b2b176642545a0cb5316c12cae5958a9516c23052595c23f047a2eba588cc1f16d62a5462a47c78e721cec04986030c021f1c1ef8adb8e761cdc1cb8393041e108411786288f8f1d1c2e691190b761d4c22d8421074a2e743e38c1f176a31545a0823f15291f1e2e685bb08b610b41b9c3730ecf06fc62343738b760e341c2917b061a0dcc61e8b2b17811d1e39c873b0126180c0f786010782173488c85bb0ea6116c1cb838d189e309456d8bfb162208c43a38a61047e2ee480190011712035c00e801500760ebc3b388028e8f0e343a98adb072e2c44118821d184a313c39c873b012618041e085cd223216ec22d8b6d181e1f1c5c4801d173a2ee43a38061075e2d2410b4b9d837e3fb25b6c7390e76024c30183970726076c5b0820f20061d1a588c75315b62fec612873b0b9a44642dd845b0e6e18a406d822108422e7206dc73b0e6a036a56dcc25189e1ce439d80930c0607bc30083c10e6e2bcc607823d0046077c3d987af10021efc1d884cd15b618a4311839d0bb229d42518b6c95b70874117918717392b6639d87370bb62c441b44ad195ca22521b4c73b0e6e0e5c1c681bd0bb60da206dcad901b62b4256cca610e761cd456c862f15b54636306918b80de10641fe5189903222528c3c05b042d461602d82ff17b14466049873b0e6a44628c1c60d07f9460607c80f7050601428bfc189066604428bec571065a06228bdc5650a9145e60659174a2ef095c12c827703d545d61b081a8a2e72b3c1d751718782181284ec0ff213945be1ad916d85be0b0a8b5c0d5019e45a613c80fca2cf08cc6345165885a0fb27eec0091fb9458e0ea81d7043a0a5c89b509d85fa42728aac10322a945868288218a2bf12ec1d2515d837a177a80fc21d203d456e15581d6a2b30cc413a839a97bb17b41dd4bdb97ba2f6c1cd5157837a417a8aac2b50521454e14b81d6a29b17a48a65151a17e1b5a51dc021147544ce0388a5298bf317c42c840310360e847f29132a29f134483e514d83f607a28a5c4a909354526327828701a1451e2448aca986b040c0348bad0f861f6461a514581fe30d28a1c403074943a6874880ea2830f041d15115803a445289fd0090d7d44f617086e6a277110487251398bde07a42fe864e947710bc51d5137843244d63eb8292a2670f0483e4a3b94760eba898c0ff05fa40c2897c4031ff90dbe2c0836ea25b0f2c1d044b7896e1292895c6050c0244a617586e6a24f0834373512189720e9288fc5e903fe0ae40f5511d852e0a4288ac0191b81444e21687411fad44461e0839ea21f0fc4886d0890935442e00e83b0a21317a412481fd03d131862978c60a20f1ddc3e150ef8dce180a875c81f093143a63a88216a1cb0f1c1dd50d7847e085a868c47d074142f6266902f8bce40ba85dc42d0759427615a8bd0a13305f40b0508d8f4a0dea845c23b003e078a843cfdd042d41f601183b0a0e3206441d506f89960e8a831c3a30742141c2b685d0a0b72c6c429504582660142821c29f0521410616182df024140f61e084a9074540ce3df8216a05708ec10b4bada04e3fdc29781011759407e0f781d4a02707e40e9500b87420e941e084a9076240cc3d64ff380321d327f4c74d0fb20a427efc519022131be06c808898d30abc0f64c678a5e0eec1de8425099a31861f8908910b1091e038819513ba033c12380fc98bf14bc42c90891ff9315e3b687c298a7093c0f44c4b80d214bc42c82fd103a40743df82af043608cc0f64c418032036400987430ed6022243bc10300d221da61ac2fd163b0a4c10c8acd852e08740ec4a3b87da27f61e0840307412216566873e9097008442548778a5e0bf41f8886f852a21863ed880e8d531c2435448598a5e3f4a425c42f0765211632e8ae51075210e02280fa86df06b41b7483f835e42f22d6c1b10b5920f618f8b1c8fbb1cbc3ee48378e5e402a3a3c62b0e8d089639782248fef1cc451d477f83621dfa3f4c72f13f91b5e39886d68dab1cc436a46d18e621b420bcc1af02f105de0d7817682eb06bc0ba47138e5a1c4a38ac72d0e291c46396871081c706cc07146d38e621b4a37ec72f0df903a60d980e88cb71ccc32d46598e66196232fc7330cbd04ae0d8812a825b06c4096412f836204ba37fc72f0dfd1c0e39787028df71cbc37d47018e5e1c023e8c7f70fa11e9642187a48e9f1fa43a747db8fd21f6a3b3c7e90ecd1e4641b87908edb20dc3b64765906e1d9240cc8591031204e42c88128f9b21643e647c990b21f22417c86f105d209e43788268fc721bc3f14811910a20423f3c8850fcd1e3e425878e8ed721843b5476190ee1d822d9c8450b6520ee41f85b2907320f42d947f3907616ca3f8c8390b650dee3f9837a8e7b1fc41bd400d8e7a00323a7c74f00191cfe39f800c831b06b40c6418f835a063a0c8c1ad0321039e0d980e6832706b40c94a898b222a22534c73714d12b2e0dd8aca950b06ec54245f7864217da072c1b301c93066399910c981306dc8754bed836a43a25f0c2e3213903f60dd80fc81ef06ec07b40f5837603d207dc1bb01f503e60dd80f8831306dc0c441e9837e07a20f5c1bf03d507b60df81ec83cf06fc0f347298e6a1ca2373c7390dcd) (ReplayFast.packedGroup 6 0x10cc5865197901e0fc28cac7d5103a0a4c24d82970952044a8c9c5a10e49464625883a2a31f183c20050678936419c3795183970e16441ff515987e60e9254bc1bf0021001e0058007152d454e157811ea23306ec0da910f8896033a272c1b503721392611d10f184601945eb510f80ce01a45e5510387160e0c184479382ee063c2948792a1d344fc14a50df85be07aa863c22f03b10f561ea83baa1470b6c0eb509580a2012c284848d0735418e139847b0cb91e2e16c8505025e1e2c07350598a1213ba82bc4750ab220e2814c2d90da5404600f801919a52d7e0808b5ea00710541d04229845a08a41884227844e08ac1885001866a29a2629c07308960ff2328c3bf0d8219423c4c5ef18a51a763c4869c9ff7183c22883fc98eb0af40f64c71891a03ea049c1eb06b60b6c0494c6f8ffa0eba62dcc5b18db31b421984351ec531b67b8842f1ecd319e1b285a10351316e6fb8df1085a37ca62ac59d18a30d7c3924c4f8f4e165c1d185070735310e1d283ff0742143c2c8856508fe0e6a605c58f1815310624480fc987b14b48874207840e075a618c5ef049e07b2615c1fb03a93096296849c983f16743934c158b22165c2534c1189a23182607c20103d1302e2848a86980710cc1f84bfd88220f241cd4bfb8b3e168432a4bf78a661bd21dac3b508b92fc60dd81b903f2012a5b6c5f116d92f36030874e97830cd430c8a6907492eee3118625066a2ee62b98706976b00740118cd4976717d41dd4baf8b2e0e6a5cfc64b018619325cdc6b922792e56273867109452e26136865c8d8316641af86c10e492e1e209918297070a1c07e4b818a12145c0924b7d830a04325b6c4ed077d2dae2eb860296cb04f41ee804c96c310841d04b558cc2178c5a983630c952d4e2f186610c9d2d062b3856d09492cce051809f04fe03ea595c6610c49024e0499158964b024c8314a8781262a1a3d3c0930f4d2c8604990c68ba3024c86f439b81261742188c09307350c3e187837d06212c2609c8b08875b13441d64b1980420eba39cc73915712c5e0a18a7295e3407c10a4aef95de2bc43748ae896231f6c1494a8f86a21c52546ca77155a05045944a4394862a3c0a28a8c961303ac0264b0784662f42579c2d90a0a1b5456cc65d15ca21c251ec8790de5223e181821a9043197454180e68ea7008c55f473b80e22f3239ccb3b02822a0239bc53306062bda39ac06d02fa028a2e6c061016916ee0be811289fb1c2c57a4397a20e02da1c6c3c1070b10bc010904f22090c360338c66848f0ad4441417380d2415c1cc40db83f20752064c40314c1024e06d873b0e6e0e5c1c6838515b2024c3118621084208c4579825504a61cd40648010812720843a980db072e0e14305825515e60c3406d839709fa0e14305825515e620840498b55085a05cc5fe40938e72024c39d80db072e13f41c2860b04aa28f43a985cd0b76116c12c8ad90c020f7c2e68fed048e223a51ec0db072e0e14305825515e6208463a85e11805208639d80930e7218043018821147a0744851842116420e92581c06920b12b6e081902894c301a4530473581261cec39a911a952b07bc8a94a758c16177a530d0e907d928f639c873716060e7434e48218e761cdc314839d14791f163e2821a8fbf21ec3e047dd927618b449a42d385a61f723e3cb1b0fe51d1e7fd87c28d8f0ab414f8b068d57100c1cc45c38cee1aaa1ccc06907d9036e27e80da87270fcc2a1437380ae31ba1b4c05718810c368088bfa81b74464049873b0e721cdc2e685c30b761d4c22d86010c060f040f780db18a20c34608837317760e641c983690c42177c1ce86c710421b2c2668b3313ba4332363c6710d8e31c21c9c30d072e1ce439d80930c060e4c300875307be083c06d91191822316c615806903de0f0439a85d90e8e07643ef87c7055e1b145b247c798a21b2c2668a7509462cca3a3cc7118a2304461581ef043a008c62182ff04321ef47f28fd9076207842668a7516c90e6606d91190ea631441868c1106e62eec39c873b0126180c2e685bb08b6400c56d4373962e2d02186d1190ea6036c62d8c2b0e721cec04986030c0217342dd845b0b860e5c1c6838515e62ff41b98b1717760e645cf8b09046208840688071164a2c642a4830d15ad0e6606d91190ea60dcc58b8b9d17750dce88c80db15e62ff43a98c5b0e721cec04986010b9a16ec22d8397071a0e641188421074a2e741b943998e761cdc314839d147a05ce2f08c6c81b71cec04987390c020f043a985cd223216ec22d8737072e0e343a387c707be05cc57982310c52036c201839d147a2984216839894c3307c5fb822117350e661cc806907da201c7f283af003a2df41108b8087332fc42f08c3082e71cec04987390c021d4c3e383df0e8e180c0f783c10b9a44642dd845b165605cc5308a95073208f44ee888f18790e661cb8393071a0e1484a8b95170601a400e8013075e1fe43fe875f0f7e202401d83ed07e2020428d82190732305254aca6122321cec04987390c020f0430181ef0e8e1f1c3a983df02e617342dd845b072e0e4c1c6838516c2425454a8c1494c3446439d80930e7218041e0860303de1d1c3e3875307be05cc2e685bb08b62c420b9ca61085a307c6058b87173601a400d801303be1ecc3d787651fee1efc01d91870436)) (q (ReplayFast.packedGroup 6 0x34c8ea8bd708b614b45ed86c78ce241ea272c1b5036e05945ef8be50e161394322caef0dda2c02272c1b5036e05945ef85bd072206ec1c585cf072a0e0c11f8ba901a647545eb845b0a5a13945ed4643836a06dc0b28be317be172c1c8864317ca1b9c3858b710cee2dca321c1b5036e05945f18bdf16f606ac0dc869f179e0bfc5778a3516762cf41a78265238e18bc11f823d0df22cbc59b8ba9178e27b40f490c10bf62ce2203c451231d0fd60da81b702ca2f7c5bd81ab03722cec5398a371686155c28288450cc22cfa10ac38b0b8a190c323870702ea06d40db816517d22f3c17f83f5042a25cc4b586e912e10fd60da81b702ca2f3c17f8be30b960e4437383f5168e19dc5a243f5836a06dc0b28be5179e0bfc5bd839107061c2c5ef83f51752093c5e382c3056a101a1fac70d0e1606d40d581b7037227bc3748a73146e2aa45a185570156141459888450c822cfa10ac1b5036e05945f48bcf05fe190c3238be307161714383817504660e541c181b90d3e0fd45ef825904aa029c0ed86450d8e15fc374870f14e628dc55481910aae08543cf87a10f8241cc3f190090f260a3c14e81768f270b2c15b46c7837228e43638bf116fe00bc0fd8ac68d8f2f3c5f1839107161b1c5e24215842a086c3c9807d184610645c946458c8627c459e43f58c1640dc0da81b907e9190e0da85bd072a0e0c0dc87270e4a191432189ff04a606fc4fa85de93ff16f41c187270c9227fc0dd81b5001e033a4ffc5bd07061c9439389fb0c8640da4fdc1b5037227d635d86bd024527c60da81b702ca2fa41c585c50e12191c38391db036a06dc0b28be3154629b459d83510b1a158c37c819123921e7a4f7cb3b0cee2ce2323c175036a06dc0b28be90cea1a2c323866d179e2f9417f8aa3167a27bc1a8858d0e162cdc23d89f110a214a40c749ed97be16f42e7823d23aa2b745e34647836a06dc0b28be902ea19d434589ed23b6191a4f8c2730cb9191e0da8aa3167a16341a889ef166e09cc23d864703221e8c572865e8c8f06d455183950706029c05580a9165e2ba4323825893df06dc53689f115ae186c30e8b3b1652158c193807f13dd27c60db8a6d036a05943c9832300fa186459d856313df1c0c4fd817893db1a2c0ba81b5036e05944f7896b13da177c30886130f262b5a4f7c1b5036e05948ed8be893db06d40db816512d62cf459b85df0c1a182c5eb8bdf0c5e18b4581468b836a06dc0b2868b179d27965758aed0a0a2116139847b1089276630590368ea71c2c356468b836a06dc0b28be902ea1a2c1c8838b072a0e0c4ec89e513fe0bfc30689ed037a457481b877d0bd2179c5ef8be5178e2f4c11e875293db01e40db838b072a08c452c807f08262b524f2c1b5036e05945c989e513d31834037841907fd27961c8838b072a0e0c4ff49d9836a06dc0b28be905fe05d41c8838b072a0e0c3c989d923b22e4a4ecc1b5036e05943c9807d11b6475c4ec8bd68f2708740dd81b7014a2e4c040807d14d51a2e0da81b702ca0e440dd838b072a0e0c2ea85d90bba19b43378bcf17b614b45eb8793043a27640528627172608845e2868b03b1276610e84191726088482f8bc48f270e0c1c581b5036e05941c8839517b6040c17f8be50b9616f40dd81b90f260ffc20084191726461415782b5178e048c0f684ef221e11248bb4793836a06e402a915317b105d60da81b702ca2fa48ee8175179e06ec0da81b705fe273c4e189f113c216042ab8351063e1e4a0bac38b0b8a06d40db816517d206ec8ee89ef0e0e27d45bd81ab072a06e45348bcf05fe273c4ec89bb138627a42c0861f0c36155c27f89e513da11cc15587f3046241cc03c8174a3bb06d40db816517d206ec4f591db85fe2f3a4fac21d036a06dc0b28be9072206ec1c585c5072a0e0c4f7870713ea2f141108b93014a476620c89ff93fe2f5a4fac38b0b8a06d40db816517d206ec4f78707043a455a4f2c9e50dde27d28ebc1b5036e05941c8838b072a0e0c4ffc52d0b922f6a4f7c9ef0dda1ba44f849ef93de1bbc4ff51d580e606ec0da8233019914de2aa86ed0a6d474e10581d4a3a314b45ed51cf8db218028e6c6d90c052e365c683ee848f134412351cb886608fc53050c185b2141486051c7846606ec0da842501a6471a8e4d07302ed471e0568ba8951f163454751c584e60dec879812c962706d455181b706a20d243c291c51625470616a91c0a38b16f41c186b70e49470e33a86d6822b1a3c3468114a38300bc1379124907320e441784d2954f06d40db8147028a1bb45284a71836a06dc553814314e12c5e0da81b7162d2ade0da81b70372281c0a18a1e94ff29fc0a08ab6957305042b18ab8a37f06d40db81b9144e050450851bd836a06dc37786eb0e7146ee0da81b70dd22c5e58b8aa8956306d40db8ab1151946e611e909c95fb019c180853315fa1c2c40650bba34e008c40183ae8e8310b41d183a50782100c3a090baa057018481551b7847e18da8dac56b031146ce02880faa36309fc07e51af80be03fc3a751ad820643ea8d5d0f918162f728d4c0650e9d469e011874ea34b0b046184c6180ce31828d1d047016946861de847f077d467e19c90a584ea08c21cbc39704352d765ae8531214946761ff847d08012f0611790c7084218945e08626a3370f341de51998032) (q (ReplayFast.packedGroup 6 0x20442044081836a06ec4e7807d0cea05940db86d710e22b9460c8aa50c32186c0528a9f148602045d2411582ca2adc0748a7105b2141403e8675106d03a603e867502ca06d40db80e902f62adc08a81430aae23b4112878502da2c5c8dd86fb110e209c2658aa109fe12ba08ac16502f619d40da81b70372236c1128785022a06d40db8a4706a216040dd89c3156e06e458b91bb0aaa1bec440888921622b9438987150d3e18ac60c8a6f0bf617e41ca8a5482f719d40b281bb036a06dc0dc8145028e270446c8a01044a1e14377857f068a05b4528831b0dfa220444490b115ca1c4c38a869f0c56306452685fb0bf20e54520416d837206dc08a40e980fa05942de81bb036a06dc1c180e9237e05b40b7873302f61c943c283450b4a27241398c19054221744298b1b07220c6c18a82d5150116963998165237e19d40dd81b50356050418c89d504e6306442e88530fea2c6c1688a9b0d1e185c55c8702872319d40d581b70dfa1fd454082d105ab1a3c53342a1836a06dc0b288df044a1e145258343237e19d40d582f5237a0c043478a6705a2433c85582a082db03a403e86d902d905be0da81b714fa050455a416d836a06dc0b285bd07061c943c291bf037606e433085fb0bf2014c0b68391005e00d44f9416d836a06dc52b8141151503a603e8165036a06dc4b582250f0a03a459b86d90b4903a60da8aa3036e059403e896b044a1e142c6872d162606ec4f581b9146a29b40d5827308f6306442d885d14f205b456285ff164e00c428180e902de21020b6c02f05aa03a40b687f48b4b06ec4f581b9146a19842fd85f9158a0e56029802f07232e445c7870b171508962de83830e4e1c94359860b13c505ee36c807d87220e2c2e2839507061c1c0bd85e10c22185c33b868103a201f46008225055a2c12112c16506022fd20e8c1650c8a2ce203ec17b0716171438386110c2e1a0439785e102ca06ec0da81ab036e06e42e587850b4a29b451a89eb16262c1419381d1158a17fc105807d164e00c45c841d184de00bc16a873d0f7207da03ec1bb13d606dc53686170bfe17ec0e88b27166e1fb423c807d044916960da81b702ca0e2c2e287070b961e148de85a48b970e442e586e70bca16f41c187270d5e182c8ae45a58722172c373869f0716171438386110c2e1cbc0b285bd036a06dc1c1865d0e4e16943c2461782ca06d40db87388b4b0d140b291bf037606d40d5831b0c2e050455c87e913aa220444490b115ca1c4c60c85a5156a47042fd8a8a8c2f05940dd81b5036e2724525858d0e26224444a8b1b15ca1c0460c855f14fa2a342fd86138c3a0752308c17b0bc20e2c2e2870702ca172c2de8391036a06dc1ca83830c222a9c0a281471802294418d85550cee1c0452788810dce42c434f865d0e4e1e142bf83450e2518460bd85e10716171438381650b960e441ca8383162e19dc53886e70c22300430985fb0bf2075430e83a08c270e2c2e287070722172c37385e50c261834632852f18d6457c30b81d50bfe1a2e25d83a28cbb179430586610c2745743108671082631246358c39186a3192308c5e502ca16f40da81b7070614cc8dd87850e4e1abc30586610c4245742098bf882f731cc1c585c50e0e05942de81bb036a06dc1c1817b0c1a182c62e8c2f0e4e14cc181878514da27ac59d83270ac61c0c4448ae518322cdc30986110fda029403e8ba082f731cc1c585c50e0e0594622830102f618ac33086210cba14cc2098c5c8cbb06ec0db8a6d13d62cec59b83270ac61c0c139847b20b619720bdcc7302ca3114180838b0b8a1c1c2de81bb036a06dc1c187270f0a46ec53689eb16760c9c2b187031112222c572879b18322cdc395817b15ae1874558464780ce14bc8d64645836a06dc53f45cf80de0ffa272c4d1201505d62f985de82cb06d40db816502ea2f2a10ac67120d905d610a84e50b7a0e0c0ba872505e7182c33090b882eb13942f581b5036e05940ba8be9042a182c17985cf036a06dc0b281bb0e122f3c17f8aa30dea27ac054887d238e2ea47fb8b2f08a22f5c61183f085e706d40db816523b62ba20bac38b0b8a0bcc383817485e706d40db816517d2085417984e50c1616f41c1868b0e4a0fd62f589e285e70fd43864175836a06dc0b28be909ca182c2de838303720bcc0ba87250bd62f3c17f864513ea4572322cbcf17c60e440dd838b178a0ab414f89e085e7139410a81b5036e05945f485bd072206ec1c5839507060bcc39286450e1a191c5d480d308a2190c5eb867123a1191e5bd86f90d5e2f3c17f86468e1b476c49446f997c617ac305915d0bc22f12323c62b036a06ac0db81b9152228c452f85810156155c573863d13c919160da81b702ca0fd44fd86438bd629d21fac1bb036a003c0df8bc7019a08ec5d442f38c560fd40da81b702ca2f8c3058b7b0b960e4432282f30dce17ac2e7c6610c990bce13281b5035606e432182fb05e61bb451f8ac116f2160405485cf0321190e13281b5035606e45558a39168e2d142c080a9069a064437c85cf85b242321fac1b50b960e4438486ef0afe1ba45778aa9069e02a40c887a5112e41d434f86e707e9139610a81b5036e05945f485bd071617141c1872702ea191c383864309ca173c57786ef0c89173e5ef85bd072206ec0da838b0b9e0e541c1823f1752) (ReplayFast.packedGroup 6 0xfee2e085b9090a151c1fd4ab78a5a2ad617f854c9563018c02e8d20955b3a8c3368ea0955741d4554c1930df31d6c44c43238646112c37c8c5295232d7c40e8a9110452a9e11e8217203e077a552c6d90d852a8e3ec865c954314cc1f74a9f85fe392a049d14d03f6075c04981d48c2f115c127861718612a6e00c91ae8fc7183c3f14a918f7e1f6c32e4a8b8dee2a2a546c2fd06023ad2545c2970d3528e600f8a3895030d8c3248c1e94ff0bf42978c4b099a0efc212887722ce2bda53ed05120a9108e0788310883b10742114a7b80ce01947964a7788aa110c1cd4a7388663e4a521ca43052929c602d8d3a94731d3451c4a6f85fa3f52536c35b04a529ae1808f4294d31b241af8c1e8fd3019c3f44a6780ce10bc4fa919694bf10bc5b447d785fa27cc3eb900e94bb0bfc10d49f380ca27ca52dc0a521fa04ba52cc3ab10b10fb682783ec94af0a0c1124a5580962a140284a4d80ae1d32525d06903c1292682380b29487053c3c887d89483008484283ae947f0abc6184a3b8046007466b4a398f8640aa51bc23302f528d6010805f0e9928c680d849c93ff0c0430849f5804227d24fdd039093127d602f874e93e70bf410c49f1855e2c1a365c2b50d9527be26883b08d2714bc033869293db09e418849e589a20eca211c423073527862c8917a939301a40338da8938705f408748d988020ff42c785670a8d224615688898666043a440c16b029921b619482ac90d7406c24c485d86a60c4242bc3d10099214e200919d175d21161af86548143027c19b80a0906f09e407d482786c61c9a3f6c52f05fa2b6a3f4c52f07dd1f8e224840123560ff23e4c23d1bcd1f1e1e987b989b20ef23cac5650ada0ffa3c9c52f00ce401a3c2c80f07dd1cf627683bc8e6b087439a473980ca0bf489f900e8e570abc366470f852a1bd415787090d991c36180853120391c0e2a3807c8dfb0a7c37dc3010a622b6a37ccc0b08011ace28683b68d5f09ec1294693903e126a33bc0631475197603291448ca3040c8ca4081836202021cbc061072d0cfe032909c81d30cfc074464580ca46e230dc0671821185e2f686508c2304045ae45cb878e2ff22d6cc4307f9169639885ac8447178c111455f88fa07422abc2dd2145155620991828a9b01a4596437380260dca168c2d10efd029628280a48a9717948e7452b8bca4732292c021202113fe1ed919088eb141481444098c162d4a1eac60b16a90e5601181de872317b489d43458ac61fa2191c07322310bd62f383d485ab0d948c942a18a162e6a135c48f1705089624180f88447198430141d188fe0e820ddc54d0b6a152a0bdc5f3058207b20b8c5010da905be2b4870682cb09d41294115845e0752074c315058e1cf206fc27706b6079412940a585b21b52040c50505b2449203ec165037606d40d581b7037201f433a80e901020744398817b014a25ac5518a3513d6045428287850b1a05bc191831f02e20c9c56b8b0516761a4c30f8b351652037c82b416f810206d40528aa3036e059403e896b022a1e141a880e903a206e451a82d90a0a06ec4f587310cea06ac0b78ad704d621b20b7c081014a06ac0b281b5154606ec4f5817b037228d407481d10e620b640db807d12d604543c283510a0a471459b858d0cea186c30e86171652158c38184750f8d02960bd80e90102074403e867502ca46fc28282d9014a20dc30b40a582ca02040d580e903a205ec18c91bf05b206ec0da814113aa06dc03e88f7022a1e141a2822502de1cc430c861b155a290c052807f04d62e9439e83030f92088a112c73104e611ec3ca417b81d202040e8873100fa19d40b281bb036a06ac0db81b911be29b44e48a111496141416c81150f0a16340bd831706360c5452d8a8114ce187c3498a7714f6454482b417b844a06d40db80811496059403e88df022a1e142c68a6d068603a40e881b914220b6428281bb13921cc433a81ab054209ac139817b14b605bc30b861d0dfa29dc58d84750abe1fca150c731035621b2112c1b5036e059403e808111be04543c28a6d14960d0c07481d10372284416c85050e6219d40d582f5237a21b40bdc1b703762724536816504d609cc52d861b02dd04562de838302f5020603e81650b7a06d40db8383010205140a388d9022a1bbc3c2817b8e4e1c940b6c66d0c8504560b28081028a06d40dc81b7028e28040748a4f05b2141439881bb138201f433a85bd03560e0c08a8a4908ea154c36b887110e62b944208c190afe29343c286610e4d04560da81b9036e280452782d90a0a19d436b81b7037606d44e0886b10e22c6c572817b14a2186460c8a4c810303a403e867502ca06ec0db8ab714e2141416c8081138604540b68a6b0dae21ac4388b1b15ca30645378619162e05ee2aa86fa82db06d40db8a470b0206ec4e18ab705b2141439881ab08ea154c5a64115836a06dc0408a470b0206ec4e18165156e03a453882d90a0a1cc403e86750356149408a8a6b08ea2d3208ac1650a4a06d40db8081148e16040dd89c3156e03a453885050e6201f433a81ab022a21ac4398b1b108211ec53786190c3a2c5c52e8702822b059455b80e914e20b6428291c300f902060b28ab701d229c416c85050e6206ec0da81ab0286155c4e78115162e0204299852b02da2a7c30c8857154905b623a807f0fe6))))) (q (q (q (ReplayFast.packedGroup 6 0x6fc2ee84a31dde3bd426882d50d2e251c63281bf133e1a8c4cd868f133a1bac77b4ba5837e3ba42ee84a31dde040c34b83e90a36175c2c88595077e3bac6058ef509a22e940934c0b8bae0fa42c985dd154a31922a2c3e90a8a16540904ba5893a0abc850454587d2043c2b581bf0bba128c088898318ca301c00785db0bae0e6c5d2868f0a8a302c1fe8a87090e1802605c5d708fe209624086008a8b0fa42b588250a892e960df8c0713060fa4087856b0736176c6948a87091618824c1cc650bba260c5d284a2930731944c18ba58a1241ba4c1c5b70b7e0fa42a38137021e20960aa81208d2f06fc0de8e95052e0fa46328c070bba176c2eb906f09961a6434d83a50a2a302c543861f0c32104c2c885930c963bb41df8ef11dd610b40e4891a87d30fa41d28573899631921f4cc65037e301c2ee8573094e3bbc412869707d23bd480d8eed174a413c4c1839b090a317482d905f8d1a0e8a82dc1bf180e15cc2ee84a71dde0fa45d288251dea406c776904f13060e6c82bc487090a304a827c1bf20363bb42b985dd094e3bbc1f48ee9001e049c09082df05860d4c0b48e3b1dee14bc180896a930706fc2eb859f03460efc6e78eeb085e13444c14ba5974a319280dc57307d2319480d8ba58dc2175c5d28125170240e609c9033827640c630390298c020a14864501b801e176c200919d0ae606fc2ee84a71dde0fa477a8825180e2c441cd8447089a3bac77884d1133e1c2c77b4ba598ca06fc2ee8ba50d320b6c161813706ba04825d2c4bf18c91bc61ae82c287d331942eb85dd0ae62a9434b8825037e17742b984a71dde100c603800f0bb6175c384901b16223bb477b86f10a5a21f44cb8ff707d210941df8eeb085a0ea477889770e322e92378c52d0de1406e2eb85730bba319436d86c9037e129c7778ee9055e040c81482911dee1c2480d502998ca177414b84c30d31406e34b87d510f21bc40df85dd0ae6129c777800f0a5a03847764c5d933a06fc2eb848508fa46844bc901b13152c468ce90ed08011a5e412857318ca06fc6038ee90bba003c2eb86f70d2e0bbc62e89971dee2c4418086eb1c76269c0b482d50b422d4436d839b090a11f48d08977130a406e1d48eea8d2f20940df85dd0ae6129c7778c65180e003c2ed869712d225ac24a8ef70a5a14c437489671dda38ec4b9919d080205a416a836521da307c31e850f0a951a5e37b8573001e0c3c34b8163065a4046184900786a6049a34bc30f104a06fc2ee8c65180e176c1ab830906520cac34d86970a22188c243819907352d06187830906ae058a588c1bf1dd2003c177830102ce38ea412c56d188915ce20181bf0bba2c442ba856d168215cc41284111dd920962ee8c650d360a5c0df8ee91dde040c266800f200e0bbc14987d9204e216471d882502c5401e0df800f02ce31cc71d4b11962234a68378c6496230e740df800f0bb6301c3d384011dda1214284839b0b3213346328ee90bba129477781031a521a6c14b8ef70a5a12744d389a510461bac5884d29837e3ba4081800f0bb6301c3d384011dda1214284839b0b36133420186f71dee14b424e8c73103a38ec43c816905de1bca639c85921121fa2635c00f02fa058a632c1bf037a3a542f08ef298bb06fc3768ef698930e9460584a4988b107c1d24c438bae0b8c1738606987325044a183a9128d30be2eb912a984705842ca8166983308ec11f8f18982308ec1208f3096c71dcc5b14c0185fe32e25fec0571a8d2fe603a8e2897eb0404853473981fe1ce2580c10116010fee23f83fa94bf018c52f47d781fe1f5a0bac1bf02e9272603189c88aab18342aa4bf18bce1f1a39ec5e7233517c62f8873c864701cc19146b38a2e1aca2a0c5410801277e11d8bd08647277c1914be9889243e25f2c42507f12f8e2f4820103d52f7e2978fb897b708cc212840897af082c0eb432380e6112c1914bd3837e2b8231bc63716692f3e15a908a979719843004b0987c62c225e3c5e11e652f160948122975f10b430d4ba9884a27ea5c9c7ff100640248269155172640c259ac0231fca3f641d78b3507292e96242839a90d7134443584991036208c7ec87db172645525d0c6870c452e6e011823d15e12e4e14b828b03ae2e460f7902290d71344435903095e32af414b82930fa61f547ec87bf15e2077a55ec1d703b207bc10e8abd03bd2e3e00e8ccc9717183c1fa4b8389a213f25bfc24f0811024e2f4809296f71c243e24b798cda1b6434a4b73895219b4545d00910f60a4c54586f282eb19b40ba465380ca194a5b8c52f1e992da6298852f1f212d762988f9096ab1c2c3784b5380ca01a473f4b4d845e455a5a3c52f1fe92d1614180fa968716643904b3f899a43ea59dc70905e52ce638587c4966f08cc4474b3583de45c2598c2dd05852cb611f888e8c6f195c31b46178cc2185a594c21d0c492c9e15a9018962f17f43144b1380b634a2583c5e11f852c06297910d0fd12bde11f821a95df01a417f90e895db18cc37a4aeb8f1a0532574c52d05fe2c0a53ec06907e11c0e00f82ff00c229f2185c3830b8a0e2c185870295bb14b4031919895af14bc78b4ad597760762563d0e70da52b1611e903295831ecc0f0488f80ca223a55cc5990e4d0c8e1dd8323077d28e60308a3894d329a4361475390c61d4a551c7c31545) (ReplayFast.packedGroup 6 0x22e40ab437186b627b21b6c27f04610a8e0ac801081b719bc34d40bd817a036c1b681b3035a227c00840db817a06b40d888b9002102f606d8149036206ac0d981ad00d602f409989b501da02ec50d8211143e0cb442e8a1283e7221c84f82a2817b036c03581b1036606b405e89b513960cdc0f940bd81b601cc03581b1035a03b405e8371066e1fbc1188c090312155c2bb85d106ea28945118a27145a287c3768a4e86eb010c08281d686e306c40d68a1906db011486d42b991da004206dc13301b507ce0d981ad236a0624082810713aa15dc4e689d113ae07cc84889ce83e71a0c2d785ab06e21bb44de40db836206cc0d689b501b60cdc04b8acb0b82062206dc1b3035a06c44da81490b620de41ba836d0b5206ac0128a190572287c1088a1b01be0d6c13c825904a6285c31581db01b60c441998a1d038607cc3db90131786224c42a83030e2a2e24517863f1451036e0d681b11432052416d80db143a070c5e182fd17e52b2e04b8aca9583084450d4a518132302a527c3e718c5291e02582dd040528ae0a98a13a2fa0442103c2db040d26f62578ad30dfd052e297814a8847122431241f98e4e1b0a0c0c48f180d05260998149184e06040fc84a9036206bc0d981ad055e044414b82ab17de305c08182910fb21db44de88b9136a00442118055172e005c8a18086937b0524613818103f212a41ae810f20de0e941ec83dd036206ac0d98575073606648bf8099113626f24dfc01f149a2b020fcc1810266284c1578c170292309c0fc8c3302060a5c14887d9204e291c3d649bd836206cc0d689b50022311c7f6806f179206a461085950a5e26fa211c1b1035e06b445c8a51140107e60c08149184e06c40d581b3055e0b0415d82bf182e040c09981f90846132c4de442381e2108c154831083f306ac602813303f22fbc0d881af03662e5c00b8a2b052e0aa414883110fb229345d880ed137a042c4d94a4d803e2932515c1331427132c0884203866e0c4413e8a1283f308a48ab4181830212a43cc41d38bc230b20c0cc2d036206cc0d68c17026607e414b829f021a2fbc10189b514a6074c0c08071011a2a1407c841b0741080e6168c17026607e414b810d053e2fbc2ab81ab06ba293c02582031455293e08681ab03a628ae188833703b1074e13f828303a5108e5be842283f30abc60b8149184e040c09981f9180a0a443ec90270f5a126c2668a4f145630ca527c121055e305c08182910fa63f6482381b1035e06cc0d68a4f136622dc00880b900aa2ec400f9019016202cc6148233084a17ac1df8c1b085e308403a860f18ce1952527c51b055e305c0818291201222745278bbd02fa05445d88b97003e015c35f801714a62fba527cbc90a6230da44ec15305730cb484841f98292309c15782b905820af46198c17185a04cc0fc889d148f1334515c4d10e7a306a44ec103113a1eb20fcc1ab095204440878333055a0c440fc80db142709fc025489d8356208c3ed8291053e024c5f744ab8996044a150c3c120dd05260a48133095506060868111036206cc0d689b502420234150905b067628aa0a4c1b1035e06b40a481330302042c45b8a010022056c0ae8a07142230dc80086ed142506060a4813305b6043c61b8333021e06c40d68b95030206fc37888b8830305f40c081b1035a00440ab81511812287c51385c90dda1c1c5164149852e305c0d781b3035a0abc5e480ff029204240828a470a36293c0a5805900be42b45cb8bb101d62272527c78d0faa0a42523cbc9182e06bc0d684a1023a0c3c61b8301148d052660b8bc901fe0a5c0d881af035a0abc52788b7215a0a443ec879102920c0461b4a4f982e042c1999091149e15ac8da90a9023a165425190d90bba01bc00850a9836206cc0d688b9136a29460468010949f2f240d881ad094204748548c36945706bc0d68a2b020e2914528867b149d28ae0d881ad14562872856c05900be42ae5cb90a79fda2ec2851c34d0321217616d885ca1430bf489a89f2a13b04043a65085847a077a83dc2fd0f861f644f9906d83920a4a63ad13100ca44fa126c24d18e941a616081ea949707640ea829703de292a82dc10d022215c40c446cb89a21b2a827c3d70c09079e12481fd03cd406e6d88e0b0a66386277acef51c7238c42968e2e9deb42b429985311d9d34a67928e450a663c4a56bcad71e3e390c2998f1095af2b5c298852d1c812b5e56b8e4a8a8b1e542a24c658ace0fcc2a44a93908e2a4a62ec3150fd531262bb8188981715d40c447eb859e1faa3e8c7d11131301e14380f8974b0d6c13d83109307198434bc6250c420ce42b787068ae719bc25c84a28a8b141c42942858ae60a121f4c5650a0e163c1cd428587d206fc6038983050a163c2a283d7074515a624183ba8a9731241d1428593060fa40df8c070bae2e941428eeb23421516869839a850b0a142128ba50a8a06fc77485dd09463bbc081898307d2146c6328c070bae152c77a84d1207600740998cce8a971b645bc85690736150c21e8a68850b06fc5d2898307d2301c1428a8707490a160df85dd09463bbc2eb83bf1dd60fa428d8ee90206302c24e84d11dea151434b8c6518720b9436c854b0c0e0a1409990c8981706fc2ee84a31dde175c1df8eeb0d2e3ba408188230fb60a4c14882af024e302c83c8c649817)) (q (ReplayFast.packedGroup 6 0x1fca5c4c2d70da92d8e13980e696bb12ec03e4b0f837e19c416084e7024e2c3c25344b18b2215942588a4f073628a48684b29832a0482592c163065a0c22590c06900b6357a58bc70b060608f43e24b1182660482569c3030f892b3e15a81e3202a0a3a565d02d231612a45d44ac18b2e0e8423e8a2c950f0abc86149e1894627842534a858cde12e625c807c88c30e1c171905a8133167c060848318ce06a48ba837d06fe0e041ae80fb01f23fbc04c806f05e6118242bce8705fe39821e8c01f04760e5a04cc48301f603e404c8a5307a1026624180f901f604cc231845d0c1e02641f4915887a304cc1e88187021a043c26482ac813315141ff8099021d15a64ab801087a304cc26c80110736175c1e8856910ad01f603e84a2871b0e941d184030719152e825839480fb01f42a5437180fa0dc23dbc07d0f6d081e03e820694ef01f45d2454580fa151252ac07d1621214e03e885287d301f41f4485d80fa2172314c07d0c51107603e841c812701f40494a4f80fa29da3f1c07d0fc5089e03e8226845301f41144a4780fa4252517c07d189d172e03e85ca8b5b01f42d64a2d80fa2c92515c07d150d1e9e03e87a6945301f45904a2780fa43b21cdc07d07350c4603e83108897112c5c34a258a5a2e32203c073080d1a4604d91b08c1307540eb83a10746187430286090bca144434882e70dcd195e42487bf086a08fc8db82170cae2ca2511d001162d2886038819d22d5287e031842f143b00845678b1894370d6c0694a1985fe275a50bc42f2209285612780d2942710b457f4a11882618343104a0b8a5a0fba503cfd90729281611083689407020c0a649ed80e63fea4ebc74d1fcd2756305907e93a32d8c3a147d784421f5a4e7c60d0c4d273624d83af095244424e5c221042d26f6010874c805300a40ef49b7936e00ea4ddc1f110eb21d40f047b59f9e008c3da474b80461d2c1ca45c581b2276a0dcc5c520a906de11d833e80fb01f40db81b90976043a4dcc41307411d160df90928b7b1d1405a438ba01e005489f4383885a0fb2185c4d1221506d689f829280fb0c2c0da81b707160e0c03e830900ea0582185c5bd061517c61e585f0936f1d8439f49b58ce2190a45ed02b0b8b3f6c845407d8b7a17142a1807c913b0f7c5b047478e8e085a446c20f0c09215610786068f7708ec1ca407da20601f23dbc4c1098e0e6a37fc5111fbd18a62d581ed06c20c422d8c515227916be28884a28b5707ac13b81ec8b53143428984a28aaf0a0c07e44398bd207b21dccdd51bb210b46e9427f8606089617f8e2a840f141c2b7839a84070d7409241ab866a1c1a0c0c72720ba1c920aec5850dd61c4c44686fe82b7055c7358b5d1f11055e0a48f990a6639b20a4c52f0a5a39d2078c3a9087103b63dd8898817b2b4438a40b98cc2178c302408f826602f405c81af036206b4500811d141e0d7445b81b3136600440768a0304fe023c07c8225150a16e42448a0d077228240d48a0b075201d40ae8c4d07ce2842076c1b1035e02f445b81ad1402052405c8011036626cc076848d01e203e41c48279140a0844503815b212103c60d781b1036602f44d980ed008e22dc0d68a01029202e4008805506ba0abc623809100de319c0d48a0b142a16542cf8a11141a0f9c5db8bd501e230fc17e80ff17a103c611986330476316460685ef03d103b60d881af017a22dc0d68a01029202e408e8a0f002206cc4d98a0900a20a0c06f8a050422281c5f685b90b2a167c07c8a11141a0ee4048806f0752282c1f38c4c817306bc0d880bd116e06cc4d981ad140202e400840bd817a0d740788181066606ac16d8311040603b4103815106e209fc0a4889d02ae16ba103c1a90b6a0622101c149017a22741ae833303560b6c1888157036206cc101804b04ee155a0c0c157017a05240d881b3040e06040df85a9065a16ac31485ab0b520cb42d845ab8b520cb41c4820702ae03c405e835d029206c40d987b701be155c07c85b90b5605440d447b782ae03c452a418182ae03c405e81810f6e065482d47b78302081c0ab80bd029206c40d9832d0b62226c314c557018a00422d8c20702ae02f42d881488303081c0ab80f1029206c40d985a907120cb419d8a6d0aae060407c84890c5116a605e87b7040e055c078835d029206c40d58a2b20b60c440a883750b5209e413b804a8f6f081c0ab80f1017a05241c782dd14aa28ac02585b1817e02e42d7c1b10b570dd42d4c5a90021155e4dc89b7042226ea103c15701e202f41ae81ab066e080c1c782070461055e08b80bc81e302f408b81b1036603c4075806b11360042078c0bd029206c40ab8097011a03c444e837500222a5c45e8a6d0aad16a645e8557842222fa1bac8c50021055e05e835d029206c40d581b3148e012c4db80df1372084444e89ba817b055c0be80bc82af06cc0d681b1026626d405e837502ae286413f85a90aae28848998a848b53082c1ba4157835a06c409988b9017a05242d58157143e16a456045ab843a07541bac0bd02fe0dd22d4d0f501bd0dd605e8133035a06c445c8157029202f409981ad03620dd41bc8a19036626d445c81ab143e084450d837105ba155c5108a85054643fa2abc3c100a10de619b823086eb06cc0d681b1026626d40a4827f04f2286450d8211143e02f40d681b10266) (ReplayFast.packedGroup 6 0xe3c1bf88fd060e1b7c6268c4f120e31642dc812501d2291c12a872911f6244c3198903998e240c67b4c6387362ede5db8124989f313417585d705c20bb46178c4e989b0b84176850b024930be23f8c0d89021812481c29f1a290c1e36f82eb05da22ec62c8c4d120e16e437282e711fa0b8447f86e3037e175c1c7837f01d2095439488fb122618cc18386051206123c606430791f6241c0df800f0bb6123424283cf114203441fe80ad18b6376415a8e1c81d322ec0d888ff0bb6175c1c3837f0c561994327890d185e3f3408f8733091a0654450830704e6418c4808ae501d1316617682e1024a1b9417682e101ba2edc1cd4c4f81ba0e6c2cf811e989b120c23f88a1188b00c4481497592ea12344574c3f8066231a606c0311141302e18082fd19dd3026483890307522422455c02f006a22aa603c8fb038624525f9c8ff006a2552277c59b09dd2f5645d81dd117d2ede2cd811e94bf0bdc2c68a5e975306fc5984a5f85fa0bfc0c786f90e25168e2d1859f0b2e049c2d18ba908b216442cf859714be17742538425078e06fc00782af176e048411e82df1f7a0b0c43b835302d23a2a5d4c5a30b22167c2cb8a5f078e06fc007812702422edc16f823b05860d4c0b48ba8976f06fc0078121149a0b7c1618353125205a417e82ff1d25297e0df8a5f10eb049c090835322d9168e2d181a310ea168c0078a4d01a9297e007816914bd21d600785a30b3603542cd858f078e003c50f816910ea297c74984e105fa3f14297896a943f003c1878355164921d62cd858f078e003c0b4828114be0bfc270896b0a5a3a122d1c3c7037e003c2ed85d70b4621d42c7859b0b32287c12b864b04f6094c1aa8169176e0a042748e72976f13a47d24a5f878e3e1c1408e66943f21d42d18a1f09d2381a50fc5d70bb621d42cc86550b460f1c11d892d086613a47ce48758b460f1c2ee85db0bae0efc703823b10ea24b42198f9d0caa164c7d284a7126614b47cb45a38b46287c0df8257001e176c2eb84cd0b1e166c2cc864b04f6094c1aa8169175210bc52f88f3131a259437781471d252ea61e38e25050236da50fc5a310eb06fc12b85db0bae2edc2d081a5108b1abc32545a3878e176c2eb85a3047608f470e865517f6166442245a38bba176c2eb892d085e10b470e86550b32164c71284a7126614b470b43c7837e0a141e38bf3205e3d0450f88751bda10bc2d18f5904ae09044964875975221d41ef8cec90eb029c50f8285078e2fcc8178f4100463cd45f68f5302062ea41e081bd1d66005443a8e5900ce42ec21681a3108921d60de8eb3002a0a140f8800f033a2f5406780d710e9287e14283c717e640bc7a080231e6a2fb47a9810317520f0400784250b22167c1d787fd0ffe20248048b471cb230240b48a1f05de37b45ea829497e72ea406e8bf307ae0e6a5f9c3db17510f1e5f68ba901ba14245f9839b078e41625f9c4cd17da3d4c5d483c1050a2fcc42c881b1fca301a5f9c59b0b1e133479a8bed1ea6040c5d483c1050a39645f98ded00c6007c604874f1006301e83e8c06981306f4759801718d635da5f9c00f0b36163c72c816905de2ea406e87a7099a2fb47a983c11e6a06f4759828501aa08cc5f98c0789d23d025f9d07d0ffe200c804904d0f2e071c1ca4b718bba2dc25f6c5dd16b92ea60de8eb320de2ea2259c5dd0966128a5eac2af15c52f0e06e85d7077a13645274bb7837e176c2eb8121149a049c32a82df06be0b0a5d4c5e11eb9168e2ed85d7175226145db85a30ca92ede2ee85991ec2129c2968f528b4708cc5d489850c5615e479a82850bb6175c325898d04f6168c266859b110623cc1599075112e13843d28f530a5e063a2d1c1bf0b460d840d182529753176c2eb85930b1e16545268654971b142c5e54b718a1e14242514b4188820e6a422c1bf001e176c2eb8121024e293416f80d50586211470e4a4d837e04848b78126935b1774251858f094913762ee85d709ba0efc2c884a68e9707c400a874a9327088400b9051230d2446018802f128217fc47e467d935a264c33e894e8287003c4b581430571238e13e90c88407080c0d448e1865e0c2246ac9730c6624a245bc1bd04fe222e0de8ec1151a38e22bbc63d183d0a062998187860625aa06ec5db037a03742ba85770c42189c140818706f1221e0de832b04610be617b82f890af11a41f3843685f30be417d8e688b8306fc13a825481bb03742e085b50f6e044a3cdc23b03e223ea3cbc10305251c060098a4c8ae306f472d82211c7115be5b88f548acb39442968e528a9f003c1948b40899312dc6c382fd1a8512de18182ff1a6d037606e8c44868b215c72943319cf63a0c2968e908093012486443198bae181206ec5db037a15b42b780dd00f22e341988621050208c206ec4c901b904c6012812e81bb06f40848565096e15c42b7856d0bb6003c3ca86270662426c5f0837f058a0b9c38083190262234446a80dd0f36222c1a286ed06120dd218cc9a3135a03743cd888b068a1bb4184896e8263153c2828797122226940df800f037a0c240b389711dea2b5c18c81f102611e5e06e812d0f2d1c062a788df11c622dc4708bb71786221c380831b17512f0e282812d8f0e04b25dbc6ed17530c2446d4ba5837e190412a44b78bba12da5c6c56d0ade176c31347f389f2))) (q (q (ReplayFast.packedGroup 6 0xf0401f82af011e2e1460b806b0f561f4c0818bef03de1dd40eb9009223900fe1ef803e808301bc394403f878240bc60d8c05004606c40d98b85007e1dbc3af8041007207bc0f8801317de04545cb403f970a0f048178c1b180a008c0d881b3035a1f4c01f8763008200e40f881dd0006004c5f780b1172e06f485347d3a05e306c01181b1036601ac5f781bd02961eac0f781d7052e305c14887d30fb23f943b083af007210940098c2921551eae01181b103661eac811406b802a26ea01fc78d0782301401f8b85205e306c01181b1036606b40f881dd17de06f403580390006004c05890aa80d72e140f88bef205e01ac60d414b8206305a01fcb85078240bc60d8023036206cc01f87610ebe1fe41d7842517822fbc00a814b18422e1c02a80750e7e04045e4414ba05e306c26681af035a10bc5d88ae317920404033814a978340bc60d8023078206c45c281b3007e01ae2688c330bca305c081902f183606f43b08b85004601ac2ec8bc1172e004c39f8055002101ae266902f183613446198761170a1b342668a53024e01541b285a10e7e01ac0098b969683114c5a050dba3362b041dd40418082000401f47ab8f5600fa869c56d073541e63369078906f120c41b50cf89a21262614c8010eda433c2178435184230a430781af036607548c5821d172e015c0098084a19f06cc0d680b31632018c02b83c11842400c5cb50c1811e2e1415781e103e245745f750b985fa2c0a85bc58f0a9142ce002800305fe44da856c20503a942a629885331e8929c6034806514e1300e2e390b2840320047fb8676812308040484ac380c6300a13ac275231a08c2524c59522e9217602b801901b2292439f47f383161f9e266812680f701ec05a43058fce0c1218ec269063a0dea235c04508d50c7e0d887f285a30ca442e4177863e0b445618176987f164423e839a83e71a0c0f985f68e7b145437344e38b2e28b217ac73d0f32298c17a85070ada165c258c55f07350ede1e585e709c619c41db83250962129a552c5e515492a5e2548403160102462f481e907be2c7c0278489152e02ec0488c3ea13f0df41c4825295ef018457b5095885e2c62817d02f0eaa0f2c56047b98022175c3dc5093a1ae10d45a48b18906f030c41b441993d246342c884191372157c1d2850f21a60e6a848c277041e0dfc1295087847a461a83fc2db05860df4156505d850603d282dc5ed077641941e484e90735416620989eca09f009c15d86c8a0970e841d1847d0f6d404e3f7857514a6076404a9012a02b04cc588804d034603bc3db5013866606225c8c2af1721403e270839aa00b166c0629174912322440884ffb9f720bfc7a54fe7a2fe043a2a2c54509493f7e3b483729ea7164429d843f0735385e07780ce98e3040402c80130d7d11ae13c8c7081e311ac0784d778b1a02bc3198aaa8fa341d43e8824498b30ba4107406b80da01ac0d44c4f8692162c0c94c4d86fa0e2412c4c3f84f203e2617c3630e4912de69a84b71a8512d625a83a497e718848cf8624950717847b44225844a38a241dc5930a85125e81384968ef7002c1f745a7a0c62a0c46543778ef6169c3c3883b06ee04ba175c2eb06212f561cc806920092d8e27d90b695db0f6c1d14a478dba0e6a4bac6e10735252e1a1819092831a3437348c3870e230a41cc4950af620e249ec56d122312141cd469189121a42176c51905da1b9a078c58301e1232e23d8b6289bf19c426f84a691870e2419a833903b2083a460cdd718323bba45ac241047a37ba455c1032012409443d829309361a0c37948a78206040472f48a58206040473248218cc2446a3abcb8701c228a44dc47298c1e10542d646e5885a08f458146df80d2421a2dec10121f50f3e21a82410b790e2e37a821b0e1208cc3ab42e18a5a040c17f8c3d093620743df887915da086a013c2e105da2edc01343218d4e24c218ac51508fe0e6a013c02701ba175c17586e5185e0e6a0fac8ab187e226a074c92d130e18bc4c64027804e316201ac315064225c2013c0e905ce0bb40fa80271182244401a88a5091a25020fac2eb0bae0e2c0fa848f0c0907d617682e705d60a740fa838b05c224f407481bf071e0dfc1e7828d04a90e2e17682e705d60a740fa82e1127a119c074848d091622944a5826f07160f3e4528943037e003c49280d103ba02b4648438b837e0e3c1bf8fcd04aa029c3158820853b012c2468050804f0f5c01382eb051b175c3328604804f0bb417580e9071e0dfc0df825505c2229c14e82850b721b8c00785db037a1b7c3948a470782123424283cf01a20ff4461889b12ea22d4451802718b60ee4319828b051a0184790838b1d3d230e0df802f1196230c45f4a47837e003c2ed85d70c0a0eec2478487115603441fe88cb117e226c461c0ad0771229e4618bf3005e1234453429d97aa077401a802f1256123445141f58b7203a437181bf037a0dfc14e8c4d0dbe1ca452381dd03e931362eb82eb0cca413a0fac1bf071e0dfc0fa893b060e0952523c2e103ea257a481c5db0bae1994327429d99a2336c14f8cba83eb1cb437181bd01d206fc17082ed058a0e3c1bf830704aa240c523892d12ae232c1a3826303ba06c46688cdb053a07d2523c6330c5a19a449a43078bb6175c332864a81d31b8c06e81bf037a0bac17382e105da) (ReplayFast.packedGroup 6 0x8f46ed48af982e306a3a3c0690e8d152e011854a828b033c22c8144815b02b447988af015224b2476c8ed115202a449449ab93563272818d0310c41443630c860098c706fc63150a18a0e043a818c1bd06720db2491c5d7188640c245dc8bb1246243a446d0a11119296e13e86049247141423a488d809a06fc0de85d71826009c4464921809a175c818482d856a296a3acc91b124218b4491457b837e0d8412a44438bae110c1dd455189660e6a256c9a3132215444cd857b092a12b223ac2d90eb211d2256c4d3095a42d441650298bae40a2885c5190d6e0492881c511021d255e4ab89270c66257a81cc5d7207143f60d981b1113543e628b8600a1db003c2ed85d704964522874c241047e0a1241cc551107130de2eb8125170230da378c1bf0de131160cc839a83eb07d44508c451175439e2eb8606a1c303048d950d5804e181a860c8e30c0942be173810c978306fc5e050ab8bae06fc2ed864d0c9611141b0847f04a609dc3024bc18196095a5d8c1bf06ba45b24acc9591762266a4accbc1133e1a8c4ac50a786ba2ea244fc1bf06c2227a3c5c8e30c491246017878a8297052c334855f07ae106c24850a184fa0c62021c1bf037a0a0c021820ea09f17742eb904ea11f06fc13d8254a10704d409282db022141c633285d7222e180413b847f120540162ed862495cb2b948314fffa11e053a42bc8570aa641c27f9c0250b4d3fae222800f0bb6175c068848f0c9d385e33281bf037a175c88b860107c2083a451c1bf001e06f413b820f1c2e094a44fc27704a902b645188e7015a227a451c0af0156228a6bbc00f019a120c06a4c6f8bb611f4240862098c709e41294c378a3240e2619c1bf001e095412b8279019d30b60de86e18a221b844484c298a2e40e2610c5d70c0e122c5b54c17984206fc60b8dd0984306fc11d823f1dfd306e1428c111bc1305e11e8df6969f17740de8333169e0ab2602c105020e1a6a518ca310f2d1a8649d86a1126d2fbe4b986a112dd2f5e72784d11ca52f264a886a112992f0635086a512bd2ec64d786a712b92e5e09b839a971b144428a83a2970b123c3254995933e265424a89a696c7041c0b149df80c2277a529c1bf14a521d60df8874955306fc21e843f04ad2a4e30f8922935707c46ec40e981d21f763ee86330c6226aa436c1bd10d90516222839a8287050c0a2814111ed2a3e39987311351299638a8a8f0b0a23d2529c3530585292e1b280d4948b03fc85047118b1a2aa43884a0f8b1a11c232dcae50cb528362b3858f0735197e2b38591215d09b613684770cbd014e1ef879917ae082c0294a09882643544dc49c788262e1c2aa89c694031adc62849ff95ee08fc54987bc93a719c425349c7874a0e8423f87b680a7042402949c580de294a4e0c2ab022526ee0058009047a3fac84249b3847640ac00f8ffe906f09dc1ad81e504a907a62fa81e89043082c1ef86088fa70074009874c8b970ad40f0443b888e10ec3db904b0b960e9232bc4350042015430689b908260f0432b8c6e8f5704cc026471789a240ea2dfc0151fe50e4e3538716866b16dc2df839285cf0cd4173477b869a35da238c4710ab22d8a38bc34b0e2d1a3e39685850d4e4382173c2e70d1e0ab23bac3510e251dbe2848b8c8ed710341cd47638bc233aa394c01f19251a462c8859501a915b607d8837050607a2277cb5d0bba28ca26fc5e3104112761bf83870611089e23f848d019d074e3ff90250ffa20243bd849c835f10fc1fe415189760c92059c133023d027625d808f88420e92046c53f09bd022e7f685dd00f900fe01f902f1836022c6028023182e02340de8bef2016023c00b8421172d023e8178c1b007e022c6028c170046023480580dd0bba176c2eb81b10366023c1e0848520fa1fe4401875f209a00e48608b85170204cc631408f811a06f404e408d8022305c01f81ad00aa02345e489ff186d023602a808b180a00fc8178c1b21ea28cc5d88c21085e008c0d981ad0166420c1d9408b982e02340818be302a206fc0088055170a022c8178c1b003a06c40d9873f0ec2450401c408d82a206fc0088055007e40bc60d81b3035a0abc0478b85182e007408181af052e0444089811b022e274c0468b970026450444241af820640bc60d801d01163fa20a8c1bf002201548178c1b099630b40498bef02a20abc0478b85182e007400a8103053e3fa20a8c1d301262fbc2658c2d098206fc008803f205e124c0d781ad02a2041c2778227148913be0d7811914ca089e14f8c1682a30434092811f02a213bc802817a83a700fc0d881af036606b4084810b141e26cc500859b0f6e052e2468489074100fe8178c1b099a1344619803f058217cc0a58bef0bc241e4616414b812600fa045c01501262fba01fc03f011602765f7906f03a5022e266808b011e3fba045c03f07460e84201902f183630142668b85011602740ea81d90212048c08581b1035e06cc4d98a0909120a0c1d480fb0182283204ecb8507460e842b6814b205e306c26681b1035e06cc0d68691013a26cc4e089c50752271c2af859f022b144c1cd409d843a100c3f7809d15c62e5c1b48bb08117052c0de902f1836008c2688c33035e06cc15782bf0576305c525821d044e2e5c009836901162ec43b590f50e8601645e4403fa05e306c60280230366)) (q (ReplayFast.packedGroup 6 0xa0475c42f98bb6175c32a8710830f17745ae80dd0a92038c18782f91cbe3cb486b818685f3038c18780dd037a175c5b28e611c5614b400b896b130a12dc1e68e5d085e0be46d54b6581c60c3c06e81bd0bae14cc140896b130a3a9c00b84b7079a29ac2178de105f303ac5b291e081c70c3c06e85dd001e06f42eb8f371d8239a403291db0002005c00a8d8719fa2d741e68f6d23ba3ddc86b81bb12d60be48ef8985085a10bc21584271f0237f40758b6511620514071877921621c544d385a123c30e6c09991b4a3bf175c1e68f6d084a0fc44038fe5075e0ecc1e084cd2096167c58851dd81ba003c2ed9003082a462c1ff8a2907ba4572101c5dd0b52135c1018120a3b7476c1d281bd1d82132c2f08f84a3b739a40df8f050bba100c8178f6d004647744048b5d0826476a8eecf3700ca17743a1810116ba3df28edcf371eee435c7fe4b378b3a2cda5acc5ef037e2d628ecc23f13ad475e53889d6a0cf040c340868520cd41ae29682ff115641aa8eac52d07960e841929089880612a41f7908921e1279601089e4936708844d951d180d2086a624c33b189113b62768126a22f122c1cd43f98c1e0fe421e9116a39f122c4dc51cd86020a4a0b7c60d142203840b78624a39311fc51351c78c1a1a5a8aec43f22b905be19c816e91832304120823f1dd923066ea823d1bc91f2631588c104821f228e2c48f01a1470e0378756a1b3183c1fe83ff087a14e260ccc191c25159e8de84bb0ace164486c50cd8736142c28890cca38302fc8ba51bf855e2f8a535d1bf1e5629ac72751bfa37e46e41818f6ca37f397417f8e74a37b12ec25051bb818201328dcc30105fa3d0a871c50921c546d61ec80ef0099022e25d808a97cb22040894a0d8a362f9220bc60d082e103c5068852a1df0bfc4ff455781fa155c135838f21dd46ce2c7859707f106be03981ae97e308cc6074ba388360f641d04b598cde29d21b7c75517e2293a18bc4d907350c1600f806304761b7c84581b916b20c5c3d983431fee1d3453e83990b02154c0c7836f0f3e040c1824b0b82062e8a54cca9914be2c2a8d0c67116b90f4e2f391a107a60ef28d8c10100ca275a59bc6bd18a12bd6298810106062d5c57a881d0e121efc59b8654a357164c26f50658e4a094c32a45398a7a14e23b5c4170ed5412603080651b49275600c90488fc70eec83284e91221112622485e70812137c33091ab0fc630ba1e9c3d307351f8e22484df0fc62fa400786bb13a946ae307914517d1467e20183729fc708f47f1908697bb0f2c5ee43cf80ae03641e751998c661f4254ec2d9025d0bae1458a9c84fb09f417549ed80e627b420384510ace277406a81a30a8d212e268884a8f2b1e54287839aa32f017c6905195850601328c9c0630e99464615a82fd13bd2d2e010843516962bda8c6c42f16ed461e15a82ff0371460e25d838ca2ff1434506468f89ea1a3a47dc8fb0021451e2c581908137026c8a3517d8b16063a8bbc07101a9079616e81e4a2df122407b46ab88122cac21286aa9657182c595509980da426241dc433047e2c0a2b5c2d502c205a42b5883aa2db00740118cbaa2d71e54287915d889e0e6a8acd1672185454e43e86f2a26b019402d8d38a23b10544f65117889a0e6a86fd1070b9931f600a801718f9436e17490dea1af41c47be85331edd41c629785311eed29760348a5c98eb41bc17645398a720e6a32fc59f040513263339116896f132425b8d6b060235e21dac597076902f605e906287e7164449e865f0ace0fcc86641e584ee079410749938582049a3e8c34f0fa10b8603482e09073016c4c9437783620dda18dc4f31071057618d815c982f03fc63a4a7f8bea29fa42ecc1718351c4612e911c864f0d44388406b803601aa18ec2cf063907ce19381f28f73004c42e43c987921ee2569c06515a50f3e01183ce962f019458b4a218b7228824c1c60b13051e4e08087928d2704043494a0f941e076233cc4a90cf1385e8388e16879b0f3486d4aa180ce2a82849c0612125272e02e89caa18f040c1484c2786a244d23b7c5e30edd0cd619a8c268eeb16343ba4aa58cda2a92862c06121ad2e9613d8ba4928314444a0444b80e6112a632c069042d2f2e2f18bca987f164463241e78bd2079a5eec45717b9309e2b38c3e927b143c49e4c0f8bd2303a126c5ef049900fe01f8c2690d7040c4354a4381fe290a5a2c6c90b321b12511c069161908be210822f141e431a0ffc5e903fe1b8c3014047891a011c5a24a0f83aa0e9451183a091af108480548c98a160e6a463c48d01ed22e61b0835b023d1a0e34188b9118e233486288d7141e23224aec2cb05b22572491c04d12451abe0df86aea29b1e641ef914ca2a3175c60646af86aa1aba8a6c68d0c0d45262cb85990ca944c687481bf037a44c24a6c0ff05fa275a341c1ad036222e233cc6830cfa19e44a64b85888a2e140a246838d0619f28a2c5970b32192a89fc481182544f64a18633124944ee2f08c9ea26b16340c95133837e030c12b4255837e06f413b820f06fe0952898ceaf04763a7a895c8911887310c0884423891e108a60bc8af053e305a60dc1bf037a306c6e34c17837e305c70d51258a1212341cd511d98b622bc49650a18a1a428288cc5e11e7d44462f08f8ca21f178478a4c1b9b7a08f46dd4c179bd6) (q (ReplayFast.packedGroup 6 0xefc4b28f6b07520e544b081f119f60e743cc4187876603ac2ee800f0bb6175c24f85a509ba0ff42218595030e06ac3618a4c8357003c07585db07fa038c13a85f90c32175c1df830f035629ac35086eb03862672350c99f075225ea13ac3b3001e03ac2ed83fd088616542eb85dd037e06f432582571866033c1be835b14a209d43668623004e06f417389410225061e26e800f01d6176c1fe849f030e038c0de893b0d421bac49c861f05ce24540e4892489bb169424f83b301d6038c06e85dd0b2230fc2a384a309ba24ec37589390d421444346839b0902471a350c5a51262127c07185dd0bae1b0c3508e6706063cd226ec3b301d616442ee80dd0a8e128c26e8aa9073616a428888c38bae1804303864104aa44cc02647958bae44322d2c0dd076615162c785dd00fa151a24fc3b301ba17742c985470a8a01f624f807c8a8b0ecc06e85930a8e03ac2ee800f0bb6128c22183fd0742137600785db08fe1e52221c3b301ba151c07584b30ed50f4e4968931075224aa1d9c0eb01c60c3c00785db07fe0b4c1e98443076615144b58997030e16941818f2f09a23cd426e86db8bba06f42eb89a70d861bac4d2861f05ce247c0e4894889bb03ac1e985db001e100406e85d714aa167436d84dd024218f4363c51921f11696187854512d6061c07585db001e0ffc20080e301ba06fc7268e3d0ac6247c30f89a50dd6269c52a859d150213744998451047636aa2a2c30f01c603ac1e9844307660b4c2ed800f07fe10040de85450b4a1b1c1198a8112e61ba44b8861f1232230c715822114f7108469b48c3837e06f4298888f1d763bf43de8fd9038a0e52363c5a501d60b4c2a285db001e1004071830f037e24a436385311dfa08f411d8f7908a237d236dc36518ce114460f46c78b4a0c3c49480eb05a615140df8e3d047608f46d589ed1cc5169607582d30a8a176c00783ff0802038c06e81bf030e1bbc37683031c7a158c2d28a550b3a2a0426e84511b5608ec49c861f1229169654989b08ac708844f484b68a8b038c72685311e5d13761e980eb0bb6003c20085dd037a175c3908c1f14d20dfc223c5110db6146444844438bb6003c20080dd0bba06fc2eb832317d2111c1de88af04ae0c54499892914d21bbc390893a87a7176c06e800f01d610043d38597233a28b21d9c0eb05a6038c1878e5d14d63d94298896a85a7177400785db0a8a129a075c0e3061e177407583b305a60ce41e989e1088639741408f2a88871774252850701ba06fc3638a4f16822d0c4578257085724ec49986ef12510f4e075833905a60ecc071830f01ba06fc8f2896b14d60f4c3d384dd0886110421544dd81c60b4c8f280eb01ba0f4c3d384dd14590f4e1d9830f01d60ce44b58a6b09ba03741e944dd81d60ce416983b301c60c3c2ee81bf0b2e129c8f2896b14d61154229842b915e095c499433981ba16442a442d3876603747b182d309ba152419c43b381d603742ee83b313c2165c3d38549094a0f6628390d107350ece075842501c60c3c0dd82d307b2479401183b305023fd47978807101604047f29025093640f41d743b38376038c16991e507b2008c5b280eb084a17742eb8e611c9a2ddc53e8e67100e17847f28e65075e0ecc36c83c1099a2f2c53442d383760c3c72f82d321ae25aa1ecc0e3061e06fc71e828105090ce62ee8fe11ec50b4e0718e5f06063cb20e1c30f12e225e41d48a6a835725944c686eb131503ae2ee80eb23b6478a075c0eb01c60c3c2eb8bed037647945b2896b130a06ac4cb83bf14d610bc21383a912ee03740dd83d707b60e6c4cb830f12d62d9407181c312920b4c4d286eb134e168447b83430672263c1e6c10902410ce60d6872f0b0613cc2ad853485a70c3c4b59001074a187c210891f096e312411088df1c9a37840d18142838706ec5b282d3134a0ce426583a50386187c48f42d383760f3448585ff134613dc16943cd8376071c5b241ab81c647944c2830f12d60f640d589490672269437589a70b3210ac488433981ba06fc383833911860f32215c5db0f6e106c34b848b074106ae4c2830f12d603742eb81ab134a1bac4d38599122213043db81090216119c87288d111be29ac564856308561ad42d289a2922303741d183a50a1224421ecc30f12d6038c06e85db0bae132c83783a50a1212141cd8599134e1bac4d2861f123e108430c84b7228a2684110862d1e61070e2ee829703861a642ff890a879b247c0e1890a830f06f445b8ea681d7038c18781bf0bae061c8ee91e123c62fb48f2896b130a0f3453580eb14f60a047978ee90202008c59f919a81d7478c18780e323ca25ac2eb83cd14d610bc21680dd1cc636ac0758997075225dc58883d907ba068c1cd40eb8bae0f3453581bf1c7a008c72680dd001e176c09991b521c60e6c2cd9149176e051411982af01d61b7c11084b6a3cb14b42998e60a337175c4cb919b14d60ea41ef8976a3c7038c18785dd1cbe3cb4181896b16ba435a8f0c5dd23b5477e2f08e64a3bb17748ed8b64830f17740c391db96ba06ea0c3c1870b6e038c06e85dd001e175c5ae83cd16ca005c8ee8e611cbe397469b852d130a10b42178e6323b636aa8eec5b701c60c3c06e800f21ae25ac4c2830314d612dc796842d085e3cc46f091db81d6068c0a24b6581c60c3c0de8e2b1d4e) (ReplayFast.packedGroup 6 0xa060df87c91831070e18780e305fa02ac2c8896b028216742cb80ff0bba175c13a81c3050214c4705919113be1cac7d541c38156050413a830f01c60bf42cf859112d6165c07f8127055e277c708852f203505e607180ff025202ac212830f050a0bc401f84b1067205e41d9896b060230ec7a68def1392157c29e85790b2e167c0a188df020a070c14f81071622263c60581f1002a2a6c4ea880f08e20faa29ec0dd0bae0e6c22e850d0a2e0ef2258c2f101c602ac06e837b081e12c41808b971bde02ac0df859f089a095c24f90e90ade239a258c0ab05e20dec2078285061e03740df896b212e0e6c2268257125212c429888b51eb512c60df87c91e9d103e2c8869086f7037400785db0b72151c8ce42f1815603742ee85a9028212c20e1c93f11d2051c4a4417981c60c3c0de8a8d1d6a3aac299896a8283177460a40ab8aa202ac0e1817906f60bc420781bb108a26b44798141020e2372178c37b02f2070c2a882f10a7a06ec22189848a7b06f471480e3135a149c08489428a4f0a7c25e8e5685e302ac1788a6b0386038c0df82ff1b7239fc725823b116e08043d987c3072a0714632437b81560bc453581c301c60dec26e82ff1b7210bc73f44dd9b5210bc728437b85fa0c047a6842f1bdd0bc60bc85d709d20efa0bcc1c30156154407180dd0bae05e41bd82fd06023d346f7842f08660bc48dc437b82f2070c055855101ba175c1bd8da91ca210bc2198a6b05e3127c35982f086f7038c05581c302f203742eb82ff1b7239fc217843314d6127c1df84d905e30e441cd417981ba070c2a480ab0aa2038c0df81bd130a103c26e82751dea110c1a282f705e20bfc0818be71b7239fc5f5823b003e149c28e892d1072095c8ba862b11e6063c3cf87a520e6225c0bc871511ba263408283631286094c14c825f06f5137606e81c30a92103c4c280ab0aa2038c2ee81bf094a129c2d4839b09ba396c6dc8e4b047624b412b830701ba070c2a485dd094e139c61744dd801e1bbc376898d13161b0480085690516250a207c985038602ac2a880e305fa051c22185a511e51006350863307a502ae2a8800f0bb602ac1fe840109ba103c34844dd861e15444b280ab001e176c1fe840109ba24a42d789690bae0efc29e85930b2a25cc32a88d5057202bc7018e1309a21dea348c0dd0bba151c2d4839a8b5f003c286841689bb176c00780ab08020ff42a881bf0bae095c2d7864b09ba121c8bf45af81ba17742c985470b521daa26ec00f0bb602ac2008a490d2102ae06e85af01561524259859309ba1a462a2812689bb02ac06e85490b2612cc0dd800f061e16bc15c89650bb6175c494865511aa02bc60d85e10ae6386a055c00f061e16bc15c89650aa203744b586910a1a02ac2cc839b09ba24a405788a30e421ad446083e720ae258a460c1bf11823832451c0dd0a1a240c1cd44dd8b323f3461783630d6a228c61040ab8aa20c3c4b2800f0b5e0ae42c581bf0bb6175c4b984dd06a2095c7e685450c56192c4a988af112e1e9405548af861e25ac07185dd037e1c5483a86e90d3e0ad4351897115ae25bc4a084a481573f341878c27015622a42358abb00864112348c00f061e16bc15c81270d22151426e46918d2216bc09381bf0d6e22bc12b8a6d01be1322457c6910aa20c3c4b289690bba129c4b585d7077e056c1d489610a2e110c13a80dd0bb624a411e88af0c9e1c6488b46918aa216bc09382df001e0c3c15c81bf149a0b0c1af84dc8b5f0c3c422896b0aa216942218c6712e625942ee85d70232045c1df89690d9a254c0ad86a70d2216bc5ef8fc48d2336dc2178e7c8b5f0a042988faa8b4b177408c84a68aa30c3c0df800f0bb6175c0e185af0b4a1a4432a855112ca0ae449488d5108a25ac69488af1eb63d1c2998e54915f0c3c11d8db31c1a0a0470f484581ba16542a44691837e176c2eb8257117221122a8c5a50386176c2eb85510caa127a2d2cc670acb0484360811e8aa3038c2b282850b4a0c047a68def116a15422d7c1c301c6176c2eb818b0242047c25986c10a8a195426e849f0aca15bc18085a59ca236a487485508adf0a1472d88b5028e24ca2b2c0e3037e0bf417f8e7f1c9636e411e8551886624b224fc0e3093e0bf417f8e8c8a8b06fc2ed85d704ae427c7e68a770c95137618789650bb6175c494865511aa02bc6d98e0d1c3e0a046f444b381ba42da24fc0e31caa0c047ad44438766159472d43b3a15215ba13ac1bb01c60c3c0df8ad7050a25ac17e8a9e8387003c3ab40eb81d202b464e40e381ba003c2ed85d701d60ecc07182330b4a070c457827507fa193c32a84870b260e6c259854684eb038c0e188af0b4a0ecc07580dd001e164461f8547096643620e1c5a50766037407182330356151c07581c3096645720e1c5a50766037407182330356151c07585db001e0ff406884890aa106ae0078690830f294485040e38766038c06e854481c70c3c0c38929076603ac06e85dd01c606ac2c88aa90a8e16bc1cd41ab801e03ac2ed8b7481c70c3c0c38929076603ac06e85dd001e176c2eb80e30b262a04413863f0a8e0ff4251893d0c01038e187818712d224a41d980eb01c603742ee85d70d862fbc7338f35111e1ef47ec81ab0b222aa42a3839b16e216a446141ab837e3c0c0de8ebf12d2003c2ed85d707fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c2eb82b90b0e00d460f897306a2309c3d087a5105e225c0a1869f14d241d4090851922ba293c19c89e104ea25ac221815b047a2c54011901709ea040c2694143837e410201ac30f01de25a400782b90b0e026405385dd0bae0cf41be837f06be0d6c0c98973125235dc06685290f4a225c01a8121081e010c253896b0286080e28b85190c0d050e04c80dd22ba293c13a844302b6070c11e84d114ca3a042998fa6806b25cc39689690b0e06b406e85dd037a175c34f8a6920ea18bc4b685fb154a2404156870704c624fc01a87ea825b003c06a835b186503be077858f0b6e176c06e800f10a604b42708274825b0c3c077859912e60264053800f0b360ae461387a5112e1e7c4088597025a24a46198965028618b44b6835b12a60d442c7896b0af2038c15a87130dd225c430c896308d20f9c2a9840482870c3c096892901de165c2cd8c3306b6254c1bf859912e6003c15c83510b1e16dc2ed80dd10a615e404c80a7115e225c3d28c2681df0c3c0968929013203742eb81b90736050c247848d01de09543024143861e050c4b2812d1252209c4b98099014e003c06788a90342227c08c908f12020dd40d4c96d005e18b42d3414381ba06e41cd8467061e04b4494882712e61cb404c80a7001e45743d38483090211f45e0854912c222a44b68963057225ac0d982730aa60d442c681a9118a07443ae80e50ef214a40c8814311b613ec17841d18bb606f423541a98366140c01885b30f02232a096c099014e0c3c007823303521b0408e8973057206bc278850d0a160dd44b782d9184e04b43d041a98466026418781a9118a143408c81af81ba003c06a8d770b2e0e6a0d4c30f12a60d1c119809901c603742ee81bd0bae04a40d882cb023e2edc0d08ab912e61cb40dc839b035206bc2a482b503ba25ac480857f0386139c36284431dea08f411a907511321fd4189821f04fa24620e1c1c3078e08f47e585331d15070e7a5823d1f6106e62838910835f0c3c4b98233013203740df81a90a9225ac69488d50c5e2594240896c8353003c2ed81af087e122406841878bba12e20bcc0e3068a0bf41808f54817b11dc57940ab8bba175c36e86c8813302f405581c30156037404c87a70bae303404c80ab0b2e02f40bc811f03520e041bf80dd0f4e0e6c870850b03a102660558597017a05e408f81a907020dfc06e87a7037206f48658099009905e605580dd0f4e05e405e8187090612041bd804d09ce0c6416e90c907022ea20c3c0ab0b2e03743d3839b0406136c285818705ba439a0c3c1790bb6003c055859701ba151c1ff839b0a161e9c0df82c306fa0e040c381d1817a06fc0de85d7009a21520dcc179017a02ac06e81bf04ae3f3455488b9089a06a41cd8121023e136c1614179817a02ac06e81790372070e32f81208373165c18b845c82f3157c05540bd817a02ac2cf80dd0abe2e5a05ec179015602f40e181b91b52157c72d8285061e037400785db081e425c52a839b089a3954120842a838702f405580dd037e175c12b8aa90c821134363839a837302f40bc80ab01c603742ee81d1038611c40dc88e7060a16a40a083b2860b038c17b88b707ca003c2ed837b081e0ffc2b18933122a160430f89390a6e20d43ad818e83870c3c06e81bf125223b411d90e909063914207844d05a625ac1cd8e430a1a144c0e141d182f202ac071830f01ba06fc6dc8da705fe24a411e8db3089a10f4207839b05a625ac28685131b62070e4b4849512cd02f60bc80ab061e03742ee81bf001e0ce405e81c3057225ac49481ad0b020d340e883051b5e36e40c88da7175614b42908529047a406c6d9814113c2110429e87a71b5a119c241848112c21fc4454896d0786169a182c1d1017a0c3c0e18929015623b411d848304ea050429e41d1861e02ac19c81c312d602f40bc8da9088623b40a084830a79070e05e80ab02f20fac23880ab067205040e18a6b08a6127c0e88da90886090449941d1815611c40718597084a0bfc45b8db91cfe049c1578305039622f20e1c0ab0282165c09382af03a20f040e141d188e2008c055842501c62c541d781b90ffa3944221880913920fc20e1c4710046038c0558141068a040c2ce8597067210940de83a1074612a44fd84d101be06e47288e291cb6110c36d83c683730bfc11d8db881bf038c49988e71276297c22140bd82f202ac21281bf0bae08cc12b8641037211045358471017a14f42cb8127055e037c8b88b14817b06fc12b862b015619045408339090611f40e888ad12fa23c44c0897f03860d0c2c080bc88e3038c0df8a9f0509074620181d10155110622984410a79070e07185dd037a0bfc37786ed1c52110c4d884a52002149c4a841b9837e095c31580ab0c822a0419c830f001e176c0de82b912d625cc4b681ad06a206e4201855308e6070c454906310b62054205846b80f22fca0dcc30f01560ce44b5823302f210944b1847d0a7a165c0a082750886049c0b982af037236ba0e1ca8112e606fc12b862b1f9a427c241846b06e214f44b089530b2e1a3c4b44179815605e40e183eb8abe14f20e1c0ab01ba05e42ee81c30b520ece1cd847f05a60a0661f83a0838705e406e837b172d05e6071817905fa02ac18781bf0b2e16442cf814112d225ac0a188db0386113412b892905021254178c10712cd) (ReplayFast.packedGroup 6 0x17742eb86cf0d86046c540863d1252099c4b6411b861e259401780310bae177436786c30e3225a427b80bd0d3e18ac04c80a701ba003c0c38961023603bc09082270a2e0e6a08dc5db0bae24a432782630bfa2402077c03101320c3c31f80bf12da09cc45440bd805e1a7c018862b061e003c07789730d821adc4b4896f0236045c1ba82bb02620b640d8873109ee00bc018871b0e321a7c3158099014e0c3c06e89291fd60e6c05e896521da160c1888313030e25845b8850f0a8e27b44b3896b04ea125422184d304721fd441941878b060ea4078883109a902f60d88731005e1a7c018862b01320c3c228863d01820ce44b688a912d611ec05e831b12c2143c4b3411b861e00bc07789730d6e25bc360896909ee0264018800f023604840c380d5019a18f40218b6a830f00bc34f80310c560264187800f0c9218fc4b280cf12da010c236890115b22e2208dc00f061e0ae401780ef12e61adc4b786c112d21a7c018862b0132029c16282df06ea046c1a689290263192431f896512da11b4579411b8b0e064c3d087870efd03be017869f006218ac04c80a7061e177400785d70e120294361811d0572163407740a580620264187802f0d3e18ac053800f0d7225a42c280a503460ae4077c351155502963848031013203742ee800f0bb6175c05284a709461524288915d07fa14e4243864a814b02640188bbf061e25a438480dd001e176c2eb854712d6101c0ad80a5073611145c290ab12ca122c1d48960814b009c01781bd088d0206384802f0d3e00c43158099061e03742ed85d704660d3c7f5865508a2116419c839b12d615fc83a8893217e1b7418780310132037422c839b005e1a7c2ee800f0bae25bc361850d014a0dd2017c0310132038c18780dd0bba176c0de85d7005e0b544b980ef12522fec7f58655069e0e6c22880c109e20ce4454896b0366099408d8953023a1bc44b489e1058a009c16d8ef512de2fbc040893e82370c3c01782d512e600c42eb85db01de195404c8451067225ac2bf892901ba2fec7f5839b09e20d3c326862b01c6046c15a82b103ba41d448088930bf642fc36a896e82370c3c01782d512e600c42eb85db01de195404c8451067225ac2bf8929018222a41328feb17f618ac05380dd0fa209d435190cd12dd03be187802f0132032c4b280bf115211bc053800f01de2ec437890a706ea009c480896f04de1242077c30f005e0264065896505aa25cc018862b014e03744a980ef02360e6c5c08961037225a41c9918901e1046e187802f05aa25cc1a580990196259405f88a908de06cc2c480310bb6175c325872d0c56029c007848b090e25841fe8963108a25ac2a988570d1e140c4b48119118903be01780ab83460262017c30f005e25cc0558c2f0b322932055c30f005e25cc00782b90062026406e892901aa03346bb845108b218f4513833918a21c944b684f112d60dfc1c082670b020c3c4a98929069a00c43158099014e038c00781bd03261e843d187870f9a091415881dd1202010c865813106e900be007830f0062026406e8709015600bc06a8d7708b20e6c0778969024214645f740ef81ba00c404c845901cf1e9c516402f801e0c3c15c8099014e06fc05580e712a6309c3d087870f4a0d4439681ad006206f41ad8a4d04960b0c5d4811b070e009c16d890106ea25bc49f8505153a0c74891802f1232236c45480970461039e007830f05720d442c68709006218ac04c80a701ba176c2eb86a70d46309c4b4896f0f4a142c0138897035e05145c280c30736163c8c788ae8157003c18782b906a21634018862b0132029c5554031813203bc01880ab025a049a055c30f0156039c390897301de25a40c38bef0d4e009c3788952830f062c05580e70e4200c418789650132038c0de81a103523a2c7e58ee11eb203fc032907b0bc21e447e38187029e14c47de41a992e62354316908f12d9039e04c81a301de00c40738126815700c407780990bba003c2eb80ab01ce1b342d0871d18660352073c099034604b2055c69f061e00c44b280ef0132029c2ee800f0bae00d44b986cd0d8604b41ae811706ea02ac8e08837211e22a40d4890081570c3c04c8031006a25cc077896912ca160c05380dd001e24a406888d5069e41d444a881901e225842468515073500d60078727104e292a018c0ef013203742ee85d7006200d43668a810b3a307c1b28d7701560e6a01ac03101de00d42cf8126806b0c3c07789690062254c09b89730d4e161439680350132029c06e831512c213d40e1915d07360ce407384670906120423e896b125222a44b6896303a206cc13985530eb9070e0778519024904de2ce8720806b0c3c018896f006a2314077896912a61a9404c80dd024e032c49480e7026e4572073c0ef061e177419c89e104ea070c4b540818e620a7c14d8ac6806b03bc094812480630c3c07789690132038c0df800f037a00d406580c106ba24a44548c1f022e09944b983750e5a0d3c01882c31752009c16d8901009625bc5f7893f005e020414d8cca80630c3c0778969001e00d408b837509f20264065892906ba307c4b9834f0b0a030445482650b3e029c06e85dd0bae1a7c534831512c211e401880e70ef20ddc858882b0e26134c249851f0a8e25aa01ac2af084a0c3c07789690132029c07180dd0bba)) (q (ReplayFast.packedGroup 6 0xc406680e30bb60d8444f85c10eb200fc01982fd05fe22dc2b881f1096e189465c8b09083900ce066802f01c603742eb803303e2180c302851507360f846058ca8807f2434489862d120d00c60178099001e176c2eb8031007e035432780ab093e00d4074403f805e026406e85db017a00fc02580d10a8e24cc22180df064629aa06fc0dd013202f4025803f01a2151c499844322ba13c4019802f02f2109401880cd01c6037c49888830a96143428582b103e222fc416893681bf175c24a892f0a1e144430040d1809600fc05e80990356113c2218932809700fc01780bd02f20264071804b0156165c2ce845511ce24c449d8a6b09a2297a025c02f0096038c45b80cd007e02f40bc810301ba003c2ed854701be29ac01180d110720ffc20a84b681bf026406e800f0792293a068c02f019a038c17e82ff16a622dc1d3874b08b62e8c65c404b807e038c01780bd02f2040c066809901ba06f47f5845708b211441cd8a6b0a8e24cc2218ef505fa0bfc5a9874b20960f7465c403f81c600bc05e81790206109402580cd0132029c06e834104ce0344315845708b211445358547004600fc12184430f9e1f2c81d87a510a2133c0c988f70182418c45840d1805e02f40bc804b019a03742ee85d7093e18bc11e80d101be151c072847f062a0e6c534850f026e2652019c02f01c606f401940df817a02640d580de81cb02641d08c3f2096037e2ce844f0886269a068c0dd0f4e2b0205ec0dd0bba050405e809901ba0392025c09901ba034402580df01cb45741698b710501037e068804b028203742ee80bd8672278425287a707b1012e0688031126a033401780990bb6012c535832308ae0ce424f80df1341012e017817901a200c449a8099007e012c06880bd20950346018802f0132003c2ed85d701aa193c4c380ab093e00d43ee40bd878200c449a802f02f200fc06680230132038c06e85dd0bae10943d383af13321ff42688849017a03441808f6114d20c54025c1ab089e012a068c02f093e03743d38425006202642ee85d71cb2396c53483150c6a06ac37789a0817b026406e845908a2151c025c443134100fe066802301c6040c018802f013203742ed85d705fa0bfc45b823d0426127c7f5864f0c9a109422c8a2720960f041ee9173002a32e2019ca8d1c5100c6330804b0bae02f4007809901a2035406e803f00660e6c01885dd006a1b0c07286071702143c84186f081cb429c092813b008502f6007809900960344143802f01aa068406e803f00660e6c01880e30bb6175c28685090a0e136c08e82d50caa127c4ab8607051602f41718889062102f689e8950809702f406e8099007e00cc1cd8031034215dc073845108ae03940178a6b0132030421285dd0bae1b0c4f081791852049437890a70096046c07881f4823700bc0718c0b195e32e45bb8cb681cf026401f80330062039c08d4131a14e439a08dc5d701ba0e6c61480dd0bba175c534839b024a1bc4853860701e3143c84140e78132037401f8033073600c42eb850d0a12136426b91bb08b6151c303902913d21182066c02f01c60a1417e8470817b026401f80310066003c06a80cd017a037407340e58a12138a06fc23d088502f62ee85d7017a18f45348720817b175c2ee86c301ba0e6c093814306fe048428b80a58086181a019c031013200bc07180dd0bba003c2eb85b70156035406681af084a11648ae84550282127c534827514d605e4011812702060abc0a1837f0242010c30383c1008a2c541d7826b047a1ffc2108443204a40fa018c0990066068c04c803f01ba00c201fc00f09024712019c02f0066127c2fd8099014e038c06e85dd001e03546bb84250bf2020451381af0736457452789e1035609d453581790046049c08182af074612a44fd84d101be0d0411e8237007e110c4d388f71216126c3968c27104614a43ed8c5d218d00ce04c80dd001e3fac01980d508b20e6c040c50b0a320482019c0991fd603742ed85d717f600c65c6839a805f026406e85dd006200bc05280810e321c6c0198feb0736136c885818080670c3c05280310132092c01780810e361c642ee80bd0302009c31f896d01e202fc45480a70c56046c48080dd22160e6c2ed81bd20c6169c42d803314f22584072848508d5046e7f990c881e30c3c01880810c92259405e89690b0600bc38c85dd014a1c6c0c089530c56026405380dd001e0ae41a481930f462064078896101df1454113839a817b0c3c01880810c92259431f896d08da1ccc0178719014a254c34f862b0132029c06e800f0d6a25bc16680bd0572033c0d6858b069244944b081710a0221a443988170a52210421b819107ca148c2a4896a817b0c3c01780810d6a25bc018864912ca18fc4b6846d0d3e18ac00780ef02322bcc1ba4081861e02944a9802f0d3e00c431580990bba003c2ed85d712e61b34362872d01020d2c0138929049609441888313017a02fc08c80cb11520dd44b2864b20ee17ec48090fd0596226413787f4817b0c3c4b98081125202942ee802f0bae1b14366850b12a60d2c34f80310c56026405380dd001e0ae40a2858d018641d44b288970f4a313a052c02f0d3e00c43158099014e0c3c00780bd06d602944b7811b0d8204744b982b90b1a2aaa052c02f061e1adc0528972823702f40178031061e) (ReplayFast.packedGroup 6 0x11f4241804d0181011e01f80350062009c01780dd001e176c0908125033205543788047233a291a023c031004e00fc01a802f0242049437886b703322ca42eb83bd08ba097424090aa807f00c406e87a7007e0c5201ac0310a3200bc06e800f0bb600d42cb81190736120423e8483008e027c0b08c6f0c4a0cbc05f4047805e05fc01880dd0a3200d42cb839b08fa12042ed81bd0bae18940238a5b0461011e0be802e807f00fc065832d01a100d609980310a3203740de80cd006a0b9c082804701a300bc00780d0819b00c428c802f01ba003c08380cd073603460cc859102c5033623e84810062176c637868d0d2d00d60188519005e0374089817f019600d41cd40cb805e0664808803e806b00c401385db006903068608624808f31bc1cd4031819a011c0608051041a00c4060804700a2032c0688287005e037c0cb81950aee0c4452b818301c6428409240998cf202644a240e38bba175c08e86c3214d037e02380c100a200c401284f1005e003c090811f0a0e136c26b86c11752294c19e8169066a0444017813f037e06f483f86750d0604ac3fb8783135e23e4294858d031d030606880cb008e2aec060811f21ce035e16e902881a300c402380d10a1a141c02680d7188640a206bc04721cd034606580310b6e171c023802f0bba175c1de80cd1652048409284630c7a1b0c09840cd8062011c81c40cb808e304a050cb2502d100c62eb804701ba00bc05081990061028602380dd0142127401f913f0735028602380dd0bae028401f80308143011c06e85d70142165c01840c387020e2418440bf910e0e0418440a181ba17742eb812714a61b0c5348e17144d011e01780dd0bba175c3d3847f008e289c1cd86c3033221d401f404781ba1e9c01785dd0bae13c428b850f17022ca4090819701420b745d480470d3e1b0c2bb80bd951e43f401781bd021e22440aa8675017e11d446788d311a2233405e889a817f2a3c4cd89911352268c45980bd88f60c6a050c02f01ba1e9c28b8121032e2e0428784f10bba06fc0de85d701420b6c161869f0d8629a42bb862b11120c44156825f021e19d40aa88bb095a0b5c369847510e2196c46940ab86520c22050c50f0a2e044204cc6790cfa19ec4c84081928e24fc4a28925179225444a786790682156c0ae406b8a32439a027c3790c490126370839a807f00bc00785910b3e05a201ac48108fa1e2c18c403384424612018c825073500be01880990066032c2128233019a00bc06e803507821e9c0938121055e145c58a8a4f14d500d604c80310066030c2128081046603340178bc314d600fc266854b03de07c40278034807f00fc04c80310066030c0658a8101ba177400785d7024e048452686c30a320e6c0a2883722a100fe04c80330062032c2eb84590b2e049c1ad8837174a1812019c031037e175c019803f00920d6c03584eb17524354161406b801e026401981a3019e012401785d7007e0eec5358081019a048416f8043181207c48228034809300bc2eb803f077629ac0198579010200c411980cd0132029c071800f0bb6068c09384cd09d61664270858f02f22364081804900d60ad47e788eb12be256c3d987b10686064c3778147204e40243cf8e7f09320a4485a851d09f60a7c257406b819a00bc07185a31ff50126066802f01c623bc4bd897712aa1bbc0a382b51d2500fe04080cd007e07c41ef8034807f00cc0188099001e06f401f804903ca068c5574049807e00c413b8049176e00ca024c2e9009100fe01980cd005e026405380e3120e02f401f862b015623941a1806b055e0ad462787a5024e225c2cc9077122501ae0078099006602ac06780d7017a02841e085b7010200c411980cd005e03742eb87e314d61ed403584cd006a0114090403f806600c4017849f1866423c2d0803e817b241c0198031019a00bc04c80a701c606f41be837f04a20d6c0d38363093e23fc472803f05160ad41588c4f11fa1e842fc82ad217e243c33a86d081430284482800f0bb60ff4483802f01c6177405f8301017a394205fc5dd1e9a02f61f391db12150286482800f0bb60ff448380330af200c40178099014e038c17b82fd05fe39fc1f3890b096621142c98c3311ca244c315894b0df22992040c02f01c606f45468225111500d601780e3181630046544033806202640198251049608cc066802f01ba00d40f7808107360c1c1c8872514d60e543d988010142009c35b86b51fde4322050c6650bba175c70b860105ba0f040c084cd20f9020601a8031013200cc12880810cc2176c2eb864b0c021b7439240818bba176c0de85d70a2a17f41f185090c9607940c04035806600d40138222806b00c404c803304a2092c06e800f0bb606f41888035017e02041cd8665051a12140508bf2810300c404c8251037e175c04086070a161b7428c82c3024902062ee85d70a2a2e042848b6b0de218fc361403580620264019825101ba06fc00785d7019e02041cd80350586136c36e81210a2e181a040c48d051900d601880350a161b74526403581ba175c01a40338062026406e800f0bae00cc13d908f0af60dfc1ad80cf091e0e6c04080bd006b181c8928126806700c40198c3306fe003c04c80cf025a00d405ec043023d012e1108fe2806b026406e800f0bae180c07786048067026401a802f093e))) (q (q (ReplayFast.packedGroup 6 0x166432a84e90e22011c24e8163020a030c2e880350bba06fc06b8c6b020e221c065869b05da02646ed82b51c41011e06e80490a1a13ac1cd4045809200c401780dd001e0114286839b0b36163c8bb8a1f02d101160248031005e037400780510a2e0e6c0ce804722ee011413c8a2115c629348278371007e42640be811306560e740514051809200d401780dd0bba003c02880a5004e14641cd8579013e067402381690086164c0358c0505d901ae018802f22ee025c05385dd0bae1a7c366812d06e218ac1898333017a1cbc06f80cd00d623bc4bd89610dd60c9a052c051009200c401780dd0bba003c2eb80a50d921b0c16f8bbd032a277439d859302c20dc41cd818302720302052c031005e003c06780a503360352052c0cf06b60292067c049014a0b7c3788142814b2b8c0174051809200bc06e8051033a2e5a028c0310bae014424e8049001e02940674051809200c401780dd0a320e6c078819d22ee0d54619863f00a10336018802f027e26344798943120e033448d40df805e04fc47a899f128e247448480cd835a06341a882cf04d2423205ec031131625e44ce806b89ea061a028c03109bd012606e81bd00d6009c07380510bf602f40788048817b06f40df806b004e014407380c3041e17fc026802f01ba02f428580df01f20e6c2cd8c6a817b014403585ff017a039c1ab8120817b039c06181bd037e01ac0138051041e013407c830901562df2028c06b01ba01441cd86dd00d60374028839b0a16039c0138a5302490146073806b004e03bc073806b006200bc06e80e300a245dc0728a1e80a301ac07180cd00a2039c05e803101fa1abc55d81f5015a1b6464f40fd819a0c62078c031005e003c2ed85d7033a033c8bb8355143e30cc2c98b9e81df294c5db40cd80d617e406e85150736039c06680350bb60cac31140e7805e003c073816901ba311403580271859039e01780e702aa01ac06e859522060e6a073c0dd00d6039609080df8b1e232206bc031037a371c60d8dc31b8210b449640bd80d600bc06e800f017a14441cd80e301ae19d4035802701ba02f4288839b005e037c086817f019b033418440e3833200ba06fc10b10da027a046c08d005d035e06b8168817b19d40358027037a224204bc1bd066e025c1b6406b806a00bc2ee81bd00d602f40aa80df0d2a044444882db023d037e017806b017a055406bc3e902410306018802f01ee45a48bb40bd817a00bc035817f006a03742ee800f037a05a406082d50b420d941cd84db16a2049482783111122143c06f919501ad037e01780bd001e05a406082d506ca168406e839b09b601ac827817f0622132439340c1805e02f40078169018203740cc839b01be0394071811d01de420a06fc0dd073600d42ee81bd024a2e04283869522550306017806b02fa00d406e837f0702067c0cd8b4f073603e4088850f124102f6017806b02fe054c1848353023d01ae01780dd021a01ac1cd809f0156153c0cf858f0241027e017800f184501ae260810e806b00bc06e800f006a01ac47080c1013e0e6c39280bd02c2037c0869001021d037e2ee85d70a1a045c36440bd81ba01ac060809f073600d42ee833b0e0e02f428981050d3102f601a80dd00d6030404f839b0e4e037c01a80dd00d6030404f839b0e4a0cec38384f10e4e177434c876f0d3e00c401785dd0bb6175c36482db06222ca409086630c9e318c05e40df8a1e2f2a04fc5a10b26027a060c0c101ce037c2cd891081bf037c060802f01ba066461b839a81cf037c060802f01ba039c0cc81150249037e060806b006a00bc06e80e505ba037c0cc839b01df143c87340e78b36081a072c5dd037e175c161811d0d85037e06e85dd070e0b6c34c8706818301ac01a80c101be081c48880df8bba175c3618143024d030606e800f005e01ac470816106761c1c04f80350bba163c0908105020e1a6204fc02f001e058c0b4833b061101ae01780dd001e01ac04f80c1073604842c78169019b0d4c5db40cb8062255c48b8d2b044237a2060c0dd06fa1c1c26184f1013e01ac06e837d0e0e0e0401a802f0bba1a644e180c1019603e449140cb80d600bc1be803501ba1c1c4e1809f0cea0e0419e8031027e003c05380cf22ee03f41ad8363004a1e54341895d025e1e0c879852910e61b5c4c4914711f103062848120813f065c017406b81ba0dfc01a802f013e067c1cd8517027a40a4035409f81ba0df4383803502660e041bf80dd037e06f4107809f0736145c035409f870200bc2ee800f007e1a64083816102c6163c803403f805e003c082816102c60b440664035806200bc06e81bf037a009c17380350d1a00fc06585150bf20e6c4d680bf013e037c2dd8a2101ee066406883d50182095c81783a501d202b438884031a5637a46e38e1f1c2638341108ab681a300bc0cc81bf001e034206fc0cb006a17fc2eb914c81a30c241618169019b163c09340cba0be00d2060c02f001e0d642b540bf806200bc00785db0a81027e36c8034808f00c4017800f033a033a01fc035005e0374007833b065e05840b3859512e900d60de82e7005e0374007870706760cbc0b081670b2a1bfc1cd4031807e00d40238031037a42bc637804701a200fc01a8031004e0374616839a808f00fc01a8031004e03742ed85d7008e165c285839b0902) (ReplayFast.packedGroup 6 0x274c03586cc808b013c0248821008a39040498048808b39dc0248caf1cfa013472f85731cf613fc15a80451cd600745ae915f237a1a2c2ea85d907e6146c5158e7f0b2601f40f785fd0b96192c3d787b11cf221e4431870b0b862d5203ec1d703aa0a94373861d0c0501ae2c9917a809338bc024804680a317545ae404fa34239da026ce7709fe12ec1d2841f0836403a024ca851ced011e2f08e7a808b054473b404385822f8a01fcbcb09be1b3c3544035885e38cc8d28da48063100c1e08382805f11f486940278aea02540c4400f806a19a400785db006a175c24681bf037a18143008283004e083c0798423006a12242ed9030801f003c01a802f07ae2232017c031008606fc017873b04ae00fc074800f008a01240df8257037a175c023804d0c02327466c8cf719d23464013823b05fe083c0618928808f00d42ed8046807f00d42dc872706ca00fa024c1bf037a0114012800f006a401482b8027041e0e2406e85db037a188c17387070d1a0442022c00f006a176c022804703e901160078035053a010c0df8031005e1cec12b8045032e00fc0754045837e095c01a85b9006206f439380e9193a33646638cf719d2346417f823b1252301c05589248087003c01a85b9006200bc0df85db0bae192c3278c2f06c600fc0ca825304ee010c09286b51841010e01a85b91402308201fc565001f04cc01a8669007e00d402485c7090a010c017800f009e05a420b8044809f06fc0de85d7018631643024049807e00c4017800f0bb606f41fe804502d2058c061817d009d011601a80430b7203742ee807d0a85010e01f80350b7200c42ed85d7024e0b7c021848b009200d42458485091a003c11382df0b7217740df81bd0bae011462c85ff070207e416140458062175c1df800f0bb60ff40df8257015a035c01a85b9008a26ac5b58a0101d1011601880ad005e04fc00788fb1142243448388e5121218c42c18ae50f46428a021c03f024e0b7c01885d7077e00d42dc81bf001e06f402880450d3e050c526806b18a20e0406a80e918b2010c6e38e0313563022028c035090e0e82022c03f024e0b7c01a80310bae16e42ed80450093192c5008e16808b00fc09382df055e00d401885d7077e16e40df81bd025a095c02282bf0e4e03a40218dd9193a371c70f8e031bd237dc00e89ab05fe078460487b118b2238c80480c3051e072448c40438062175c05680430c0901160df8031025a095c01a85b9005e294c0a18c5121320e0407480f5015a387201fc035006200bc0df85d70316065408b819702320efc09980450cd6012416a806b04ae03a401f80511e4638747ac8f9d04760f4a028cc7512b100fe0df82570062175c1df8035001e176c24283fd00a2256417685ff0ae600fc6ec8f0b1e4a3c4c8c68f1880a3003c01885db006a12141fe83c1037e3c8c70e8f591f3a3ec411d8061085e2902024c0350b7200c42ee81bf0bb606f42eb86cd0e4e193c84881650632011e2428624808b00c42eb8119005e065c08b8195006a16e42ee81bf04a6011436689030e4d01160178197032a06fc1298133037a316401885d702320efc08b803505aa025c01f80451bba37646ef8dd30e1603a44c6848b080101160178195022e046409981bf037a31640cb825305aa025c01f82850062175c1df8525008a01847918eff19b23c2c74f8959002a04d417683110ae60aa40bf8f190226040c26884a921d500fe01f8045008e0124608823b22620ad467481f111fd012649d8321124d011e0de8d171eb21e6c77040458062175c1df8035001e176c074895721d2122c243893b125a24c41e983fd08661a9c7c7403f8062175c1df8035001e176c01f80e912ae122c24383fd05f20ad47038ded047a0f4a01fc1bd193a38746e38df703e20ad447f4035809204cc02880310bae011c1df8045005e03742ee800f0bb6413c01a803f01020e6c05f80e3013e049c84c816902fe0afc060851b0b260c443618545015a195417c83a3074a17fc2fc840301d20a2470f8de91c1a087455a40818bae012428c8517206500fe2eb804901ba06fc0de80c318b200fc101839a807f030c01a804700a2413c02480e3024e00fc2e88112806b011c02880310bae0efc0228049006a00bc06e85dd037e003c2ed84a90a2604241cd8107017e038c046809f02c6049c17780c30a36164c1a98a6d01f6195417c86c3061202b419580d701020e743134081837e01240de8c5900a201140408c070db22172040c0310bae011c1df804518722b6c7004051808e012401780dd00a2144c1cd8199024e0b7c5298107013d014602385dd094601140248035006200bc06e81bf001e176c0de85d70146145c1cd80bf0332293409382df14a6050c84c809f0ad60df41c080c104620144082865518b202b434a80990102372442e8c068147175c02480dd01460e041c4838f01a20e6c28c90328147012401a802f01ba17740df81bd18b2439c28c82ed07361a6c0cc803e812f00c401781bf0bb6175c0cc819720c901ae01885db0bae193c32582d51499014602480350bba0bb4082869a808f011c1d180dd009214341cd858f0b3600bc0078b62808f0374024850d0736163c2cd802f001e05a450f80c3008a00c402388430159011e06e80490a1a0e6c05f80450b1e166c017800f02d2287c01885d70bb6)) (q (ReplayFast.packedGroup 6 0x13fc1d283c107ae100c04880450bc239c465a841f084200741cd80770aae0fb41c181a3084a285474441679c5a38c40348091194a00745ae84bb0d16460c1d285d90782369420183ed07061094719824f2271058e0908e2881bb40bc01e804501ba058c0af809100d241bc59183c10806059c29683ef100e202c7f29009204a21ec0b482ff0206430c37a86a7184905a6655830b1cb9059e73a8e6919721344081801502cd057e2498bd71c9e396c726815f01c6040c0f68e55184a0abc40d885f16761ab20b1c16902c5050600a801d028105a601e902f008a01a4048906f16460f0454284031cda32c41c2801d1b620fb41c1842516fe3a020b3c01d1109058e5428e5281bb40bc01e80451c5a38a47158e3901ba14b4268918d01c644046d28a3f1c65057e7278e5b231a038c6d4824f1ca905768ef81030bc239c465a84d1002a007402741558a5a2c320a9c3ab1849051e10e823318c90516201817282870bfc0a0c06915de459c4eb413d97c627c4607404989ce012201fc425078200fa08dc0630b7d03064068a7c807b00f408d8e2700d60302096c42502bd047e3cc9089163d046e08d811f007a01ac2f88045024201a405f852d0926477c08182ff0bc204b473880230262109420484df04662dea09dc4030273260c1d2411b823e011401e84931dea046c7144131987a0fc4254880704b60e8a08dce2b020638e413f811b1c6a419c1498adb0faa19fc51e411b9c5619b408d812f88062c8a096c045066239c474486e51cad047e01e8045023e46847438e61019e19b406f8e811ca608f452e87bd0be203ac736412b847a01a450c41218bc2395a08fc0451c7238c41db86711c5a38ac06f8e331c5208f407587bd14b904767ec81c52109046e081827f1ffa202c812914b1515003e00789b48233003c5c54117801e40da08ac00f15c1043600782a28213003c5194107801e0fd2082c00f02d903f600789d881f7003c4f140f9801e43d207ac00f0ef903ce0078c4681e3003c7f64011801e0042077c00f0bbd03ae11e842d01d3211c31b40d589c2128201ec03d1c9201140748ca705ea0f7c3cc8e3f0952035472184d11c962b5c5bb80e3092e10947228865007d03a601e8e491c4e011406a8e4315ae00542f08e4701ca38fc268801d1c7a38ec03491ac81ab00f471385e1150a391a060c5e11c8d00f601e8e371d26399c022807d1d0a14b408180d5196e0bd43cc8b1f1ce612a4201849b103a2024060800307dd03567338e851d2614b48178e7301aa00540818b230183100c2108d4100ba469c3c2407d950a035201ec07d007a030402280e501d2031e063852d20de132c1e083df074a32b420180ea818f14b483784cb07820e94201801503e2006c06380eb89a2074c8a740c79cba040c2e584210f66031c69c40e99cea03a43ce8cb881d339a40f882a10d95039e02e91ac81730e8c5e580b9098244a2060c493037601142f08e91066240bc7388b7709a2038c21284271d12137c1ea860b0812198438482d50e4a08cc8a280c11cad00f603e80e701d2033c01e85e101ae32d201ec68b09760e941e0801503e2006c2f08e650842107c2e58fe70f6604a43b2803c81d32a147368e6101d21e7465840e9804607c400a85cb0f661d9483784cb074a0f0420f8421007a04a47f340e78796039434580ce817f1784748407d80fa38e402280bf1c5103961e5906e817f38ac296827f017e119471640e3885a2dda06fc00f14e901f603e804481bb2a14718407d9c5201f471540d787be1a2a03ec2b51c72461c6d28e31097640bc34583a509fe38b41eb841f015a0e6c71984e1034601f409340d58bc23a3a068c0b9224e2f2a067c5e11d0503360e38fe88197102462a82f2818f01743a640c3826646043d540c180d21f145b38ab305f619642be917c817f38ac15a810300d209fc5ff918717a213346d2823d177e38ca03ec00f13b2028c337835b166201f2056c023047a10b405681e2817b08cc10e86aa815b2bec3d7408d88060232055c4cd1fdd02960f780b881470bcc59b8408813f08a456a404d8be641a2022c04501260132023c2ab22ae132c34e40459c5e011402340998102157c22e4045808a003c02686d90cda05b416080958be61b145a2882702f501167178047205e39ac0268091195e00747178015012a39f402284d11cbe39fc46b8d3b013239e433081ff013e07f4051824d0621028e305804d0e0a18843118403043a0da47288daf147e461204fc04d0f1202e46d783c100ae221204cc04509a201340488caf003a235c69d80951c5e02641578439046620e47284099808a134483783c113de39fc3a987fe812f107c1cf4095914e0112046c21d165501f605c85b104450136026882100f90136007804d00fa3904657801b1cfe011472f88a71ca20bfc578823d046608ec73c8daf0c860bcc20480110d7a1aec063812681031c641794027801e04cc00884cb074a414c0888333004d01f6717804d008e01ae00784cb0efa0e9430a8b78809b013403e80451c8239f472f88a700d60bd4735407d9c5e01343cc84cb008d01360228e7d1c82013472f88a700d640bc735406b972621ac81e914e809f43ac81e8884809b32bc7178e4103e2006c0228e7d1cbe172c3d8900922aa0a7c73d906f07821b2c1e58e6a809317cc3388b950582) (q (ReplayFast.packedGroup 6 0x1bc32b8dbf059e0a046d243458d1613fc1eb8287073614e427091bc8687016c6984341938e01cc32b8dba867b3a9c74a8eaf0046104c58f8cbd0826271c1d0807300de2fe41e08dbd1a8e03fc0098328867700740c74339886a279219bc435236d0cd603986571b990cce08a8dc6866304546de432f80e63b6475686571b890cb62099120834f03840d38b86865741547ed87ba865310d402f9172864f10548af4323844244da190c4cb2286153218ec4cb011d0c6e11f801910710c6600c9192862f315c1b943159fee0a0a189c77101690c36031805d1a490736593908103990b4600f82d084eb21e413a8a7c86170aa40bf811286133b5475586451da10c1e00f89bf152a3fa2055c2af01550a867558a6f1da1083e10782a0860b08f417642fb94360b0a17cc0ff23990bde034805d1ab10bc65908eec85db01a417f8a5d1fba2f4209bcb43026e0efa174c06900ca0112173c70b17ed0b8e5f98bb90c450b7e034805b1b2d0b767af90431d690b6e02b80611ab10b5e07f82d685b31cf430142d785fa06c2169c2ff03610b4611d8af0859f0b3c00a801718ed0b3e64780131a3d0b3666880131ab50b2e66f80131ad10b166ab801319990aee3d987c3154d0ae6201915e85630a940eb42a380ba018c0348d22854314cc57f83011016402443d870e853b1f643e182ff16390a6e17f883a845b19843058b2b0c4208b43834291884a2bfa0b8c01502e102e683780b8851f16248cc416f882605ba146c4830ad90a2e20683a482bb019c0ae42898826273a143c41109690a1623f83b4835b06b429a428381fe41ea140c065129909f6180886f15fd09ee0338533161909e62f08f5e84ef10cc4ff4275884a0e2a109c0670202084a139ca03043109be66280131a9d05b639f874d1fb205b2135c42d00f909a62f280ea839f00540f88103039d0846081804e839f1d2c3a687a90f661f0c3ec9023039e0724145821883c3006c034874d0f861ecc0f8822104d2078410c41cf839e08443cb41e185160782134c2210e9a3fa43d4883903ba073a133c9fd22e5099603280591add090601191650706444c40383c1099a3f64120426381fe097e3a6907a84b708847fc9086828f10240a38b2a84ab015c6c440cd80360332122c06d08422d840be83d71665090e02a8010848341145c88fee8473178467c408d885e018c33085e304762cd43de8807042e02341cc42378bc237e211ac5e11bd508362f2820c84632b443ba4227885a2d1a112c42d1619087e3a781e484271d3c4078b46841f133463041cd88664412066c73f1fb20ad406685ca8397072c0e68a44841b1b645528b5b0d89081e11d90b884072c7c54b879883fb1efc32841f9878242520fac2af0316049a0f2c803101e19da0f1c1010a5e299a0e9c435048203a20e8c5e11f51071e34984a9074a100c3c941c38bce0f2c18641bf8bc2383a0dec3db209506e60818e2a836717846da41b180c247620d7c43516961fcc1e841ab9a8e004c65e41a9802635520d3c4250a361c5a0cfc101095212545f2419d882603845c3851b084a2732091c18b0245064e40090270325066e506849a833317847a8419783e226ca0cac5e1190d064e8a78191a07a433a0c7c4d10b7905c600d806502e1063621d8754830f006c3944181802e06020c1c01b192d06061108a3882f3104c58f4171a13a1ecc0b6c7c3210a07148104169847620e20b1c16302cf400c20a918b1452173a0b1c06f200640b48c5855f22d5057e2f08f7a82af17847dd411d8bc23e52063c05d002e2c32056cff714f9014601a85e70bc617942f4804500a2058c0568e491c8a38fc72180e31c9502b62f185e70bca02b472c8e931d1639cc74280690a5a10b411e802307e21d1c08e8806815b178c2f3815702d202b47468e81018e059a056c15f09a23a1c05682b51cc105a672a8e5301c6396a0abc5e30bce393c73a81571cde01a438585e71c9e39d42f18e6f047a29ac3e2415f847a10b4034802302bd0146028803482cf178474441639c7238dc7188e2d01c638ca0afcfd70a961ff40e28ac482bb01740348d34812b19b404a414980c610bc0a0c02100f9025636c809480fb132c83783a50782100c1f6403d885a27ec2548740806b01f401e804520d20b040bd8049046603740ae803502be058c0818149028202440bd823319722ba4216842f19664694646414180d2005400e81410e9a20e43e18d4318ca10845b0821d0bfe17f459586250bb202520a4c1031cea29ac0a48a5d0f861f0481388ab21e22dcc738416380d6033a0afc0351cc2057c0488caa82bf39a429680dd1cba05ec119815f1cc646946d5842f0e8e08741108a7b1655057e00e80150a5a10b451185e100d6229201ac0dd02f608cc71c8e311c5a38ac574842d0069057601e807d009201147148e531cb614b40ae815f012232a20afce4d0206037472782c1003a40ec2f084cd20f2395a0aec0dd1c9e011426e842d234a395206ec17b05822db4276859f22f101f6022803d205e037471b8e591ce6399c749807d020605040488cb682830bfc0a0407d81ba38dc03e8e8481bb40bc01e804501ba058c0af816700d202440ae4167892638b47158e391c6a09fc77a84d10206419c5184163807a011481780dd02c6059c067803d0022011481780dd02c6059c03484bb0d16) (ReplayFast.packedGroup 6 0x126016832f1da210bc0244133803a040c768806901e6354400981331dc217cc0a18ee28267040c3a788031da2212c024c0f91b8d00b601680491d4d022e033803080930cbc09982e9011601240168eb901223a5c011803082670cbc04580f9005a3ae46df8069004200c2024c04900d2022c01680ab197d022e024802d0116024474b8069035d022e016808b1d7503a610087c281830c0c06040c38352332a045c049005a022a01ec4d10079022e65f801d085a022c6df823f055a173406c8d4901e62d8471583c1044e3fc458c408b81e203e46a48e2b0026084a024c02d065e3ae2016c32f005a01240458eab0186008c0488e948187030c018408b80920cbc0168cbd1d5602ac031805d1b7a022c6a340c380c601740748dbc815700740184049815601a4016832f00920a84061813301e209c2099c4bb0266414c86e8fe685430cbc01680ab009201a407c82718062099e01080231b75030e034916d00610126024809101860906010801d191d0126048842d01f2014402480c3003a332c57e8ccc818701a4018c4bb074a00c41d140ab865e00b40558e9b0186370c8d081f79dae461c76a40c381f201148d0830881570dac05580c31b8600440fb80ff00a22c3c76b90ef1da907de11f8061003a04c46a6806d008a0bf45e88b4b072e07d615787f28263004c4e840c3803a03c46a6805b002612ec07c804501fe45048b940ab803a10d46e180f11a9a016c00980f9008a03fc17e804d85021f4c11987d9052a0abc21c402d81563ab41978ecf00d2013474e81af01563ab40268e9d047a0cbc767842d074e3314061825d04ae371401680ff00a209146e28cc51a9e03644ed916f118e0e82016c23d004601a4216820104b21ecc3e1884d0f762c9c57b8639005a297c52040c3847a008c1338281066502ae026832f01563a5406181311b7a0cbc7558063035f2c7c201824082633aac076c0f904060142061ccbd00460cbc7558103018636f410087b320320abc0988eb481870cbc755842d0186084c00980e981e2351a061c0f91c5102ae02680e9018601a4216802502060cbc19880ab0542008c11e803d15d2133c6e6823d085a0d7410087b3109a1eec8458639059209c4159871301da07da055c42d01f2014463080ab10ed030e026832f1d3608f401180e902062e8c0fa8dc30186011417e9017055e06ba061c0f307be030a0fac23d020603e402282fd14de405c3e187c1055e409c80480271fde1e5c76984cd0d0a1eb2074c04d22da03a42168103065e07d4150823d15d2096411e842d05d6333400982451aad0a862168dbb047e2ba475241f580d210b4081803d099a03e412c805105fa14bc43b81f50e9103a61978bb51d360cbc11e810306aa091c76a85e501d21ef4150805101f2370c1ac8af686ab08f466184351b860d541acc2ff1dad0d5607880f91a9a004c8eb404d809a3ab475a8103065e3aac0718eb305820d7c098c32f1d5614b4216801d207613341aa8dbd00c604c21aac52d085a2b8c028806702610136048804c867b08fc06c80b5055b1dcc82387fd100e19da133c01301e2353a12cc06904cd01361568cc5065e3b3c21683a71dbe0bfc19e8edd0be60d6407f805102f60b0402680f301f216ac6a7905d04ba371412c80d906aa279a1acc01d1d9e10b42f98edf1d9e05ec0a1823300260bac0798d4e867b3b7c17f8ecf085a27fc57e8dc5066703e4028433180d210b426887410952433c40d881d1fca20241d689fd0731099e1338bd4855b024415642eb9dea42e402842ad867a01a42168103065e0ccc1988365003a0ab42968130855b0cf4197806906660cc41b2801d06b217cc2168103074e05ec16082330b560dd412e8dcd189a0964100837f06c60d843e1884d055a2bdc31c8a5f05d62a621bac01d01e203e46ab8ef50026288a1b2c42d199a28dc5744331885a0cc41b2433381c62e3c199436580d23b9c8358ee486b722ac4054333885a040c26880e315be235c162433180d210b4199833106b50cf619783651da60cf41b5c09119850cf676b82ff003a0cf476a83751b8610d41b543759dae0bfc0bd823301f2011477a8371911e0db645587c086d708fc5a58397099a062c4c94365865e0cf404a8ed4867b3b5c081833c86bf024465e402b805602d21aec42d040221348db435b9986038c6654359885a01a403e433d85fe134427e80e316963bd407c8dc286673b5c666842d00d20cc600e807c865f0d14197833d1d7a3abc76c834f06660cd477085f308323544771833105fe016c00987d306af275c3ec915886a731a4861433380420cca198c091198d0cbe1978ea7138e01cc32b8dbe865f0d14209860d067a0cbc7568331066a3acc0ba8eb51d62271c1d28bf909520c041a9433180420cc219ac4d10826402a197c33d066a0cbc4e343358832024419a89c700e6195c68f43538a62419c37d4335869e0cd41a989c7022a195c647435380b6007400987d306990cd602d8ccd003a004c35f874f204a200c19a819c869b1f0c1a64351903e2d7a1a7c0ff02060424718434d85fe086c35f823320122a1c21c434989a2013a1a3c4a916bd025616080948683104c591433d867a0d0474f8ebd0046104c4e38b1f00ea01cc0378cc71c66371c6a8801304760a021a0c33d06820cf4011823d0826271c58f807500e6))))) (q (q (q (ReplayFast.packedGroup 6 0x4de00a801d038d04ce0488cf080672d7c87b8652805b40bc07c802d17a601440998033173a04dc05d81a91e5e3cec6b88f4f1e8a03fc00b842d0a6617845868f51003a009c67341a9860606a47b28f891b16056c3eb822106423e520d4c1a91b2235fc18a8d9a83530c0c1a187c31fee06b407f87d3027a06a20d6cf7914263dba0d4cd071426343a09bcf991eaa367c7be801704421f5c0628fc3003a009c689413381f200b45e9805106fe3b3c77a85ef18620abc76f8ead0606019c75d80ff052a1f643ea8ff70f7e21e4065c2910715031603280ff20a227ca060c24f019630c203fc2ff0685010e2f08fa2805b40bc01680339862093c8d280ca805b03e40168bd3173a0c3c021803300a2040429880bb00fe3cc47958f2d1ad610b406385e1003a3ccc0138ce08177019c132407f860206ec0608133026e35b40088531020205ec06280bb132627ac2668b57144a207403f8aea826f17cc34f8101026e35cc10785e10cda35d209bc3010a62040405381db002e0ddc3ec887d0f2e0a5437a86f305320d2c15b87e50fc21e9458d8c270bee2fd2099c5e100d63d22060c3010a62040406081331e7a0af47a041338266005c00a820318f504ce18083770fb21e5c14b81331eb2080c108801d19d104ce1808531020210b45098b0b187a0376405878f033d030679c8f4704e23d2a019c0510a620c0c01980c1026603746bd8221068615343e18403204e0d1c1d240dd81ba36042168a370e6d04ce1818d7d068600443e1902702f60b045ab80c50fcd03061818531020203040998f6b1ece35ec17387df068504ce06e8d8101c6361206ec303002e0d0c1bb87c281833d8c7ba8b831ee100ce1818531020229c41418791204e053c5ab818b099a264c141902716ae2d7c2798101060614c43c8814d0aba05ac0a7858703163fdc05380c106c62bfc550846900662e6441f8367035900ce266818b006503060608d8903fa0d0a060c4cd09a2365c019c127055e00ca021c0f9005a2f4c5ce80c11e86396c7a68f371af204042978067002e010c61891a5055e3d8426885bd1fa6407400e882318161f6c01382dc80873d347ad842d0426186c00e8f61008633ba060c0f9005a2f4c5ce8b53018217bc6188035055e46942f780dd1eda3ddc6c38f87002e02441b540dd82020bf414a87d50f7e0bf41a18d9906c6363a060c0510266030486b8f6d1eee361c7c08221085a28dc3a340c182022d4c17e82831fee03741918297027a0302099c05102663db47bb8f87175e3e02099c05102022d4c17e82831fee0374191829701822d4c0288101035103068138791020203047e9819f093503766d08d99044e363a060c1010a5e2da46cc87d31a1902b602d9051068500b607c802d01e2112c0dd8ef50c2e0c3c0568ea71d6a0cbc75740ad8c2e17d401a8133015a09fc06e80ad0bea04dc59e82e114fe3afc0608ebc85c33b543858ed0815b3b0453f8ed6805b2e7405691a501f20e04016802914d63adc7168ec71d5244d42988bd31d860b8425483a508062a8440588090f1e220432840ad81f20e0418780ad1d4e3acc7548e2909a200a451f870c815b03e41c0802d04fe04cc5e981bb1dea0e242f78c31006a0abc1ae839306ca3afc6258a43015a13340c58b1101850d9630d84d1084a0d921c9c2751d6d0d962f7836486bb0d74761438980523b1c76582bd8e1613f459e84cd05aa1c8c15e812687033b047668e39005217bc6188bd31d6a3b5c62584d105823b9a1bfc0291d8907a675a8b031dad030629983030e16030459c84250c6208cc5d98b6f0bfa07a2191c05b06450dee2f08f5686f317847db427580d20bfc86187d90faa3fdc3df8274862b0c54509437780ce3fdc813909d14b22bfa1bac42d01810dae29784d1031e186c00e842519fa0d963058af486c70a0c7fb9027168e21640e583ab21390d7e00e825e867741c47ba833b19e50d7675c8ed71daa134438643599e62038c79a40ad8a5a430c0a18bff0fb20eac056435589521bea1a1c05b15f10b6616c8604866312fc1cf432f80a20c042fa80dd026e2cf43858ed514fe3aca098c01902610c2620a912c85d701741c142c98bb22d72092c5f31326049486d862884e3040c138420f885a083a159c0131a990a8602e8013161904c602b813084e710b410942718a620c045c14259987a12a41c6421189a2084210acdbb00ae3512103c42d0e6d03063858533018106e621a89fe836f018402d8d1e835f008421a8ade835346fc17e8bf117a104ce032834281f7183407d402d820206e2014c02901ae00b2026c42f04b100b60168ebd198e00a4757832f1da206a4028804d1d3e04cc6e3842f036e081c770851b042904ce00e80f11aa2004c60b91a11dc101360288ed100d201346a880f10265013617e80ff003a004c02641a9805a00a41978ed101f204ce8c18dc680f714bc080801d00d2004c63887d30f261e3c3e18272805300b476c8ebd065e3b44757802900f6080c719407b820603e46e380f3004210bc0348d5101222c7c74f840304762f54156807b14c100a60168ed91d5e0cbc7688cc7003a00a471980491aa214bc17e806901e2371c21781e310ee2c2c0fa87488093004c0e34029805a3b640168cc7003a040c757832f1da204cc74f804901f2371c11d8259055a08042e687b30051) (ReplayFast.packedGroup 6 0x2d5c2688225194105be0328262819f379c649801d0c1a0cd40ba8dec817f030402f823500ca021607f835f2275017e02f8a850182021402880bf00a203fc51a87d9004246bc40780cf03da078c7aa40cf81fe3d147a6830105f20a5c0b7405f8182021402880ff146a033c02f82fd039104862f780de819f00848d7880f0bc23d240f68f5e817f03fc51a8282810b0d14060826503d60d040678021020604840308bcd0e7e003441180bf0ec21da414f91c3082626e469f83a5078203641108369095200e4042856102ee1eb20f5c34103d507d6010832883d703fc51a87d9004209dc0cc82d70e720bf47dd82950bde470c4dc82af03d636741e081ef03e909de07f8a350506008407f8277052e0a7c7af830102dd09de07f8a350fb20be413c4191832227ba13ac0210206018439f9047179a213c4018435047e06c419c863914be02da0b1c5d302c502fe08180610d7e402414982ff017d0996010826504ea32a46588cb300c2040c307873f1fca178465a906f020e0f044f78cb684eb0d0407f8a350bc20a0c6754265804209946548cb1047e040c41c841918f1099601080ff05ae0ca41e0906f0ec508962f980fa83db10bc57f415980420074651413380ce14bc11240c1812204cc81780c11982056400980f31a9505f605181ec82b303048178eb71d9a370466091151d5203d40be813302063b14587801109760e941d18265237a14fc0ac810f9456425c0874265a05e03047668eb705fe37047658ec304ee0b7412684e1050a1c9426f417da05e030475b8133020613bc7624133818240bc75b8e2d01fe3b347548cc1222a370407a80131a9604cc04e8ec4826703048178eb71c5a03fc7668ea905fe3704030853108323b0c41d82dd0bde09d462582af099a07b4093823303163ffc52e40f585fe018416989d70d7e0b7411990090bde0d4a060d02f01ea030481780f51be23d940998f2b06963d947b68f630a5a09941b18d7b044205f412685e11ed2132c884911f06170c2c188417d9ec63d9c636823f0e8d04ce81780f51eca3cac0be8f6301ea40bc7b68df1026614b4030801500322f34411880f063d05f681780f5012233c46f88f2b003210646bd80ad021229aa0b3c60f02cd03d681780f502fa17845428e04829f1e3c804814e82fb40bc07a8e011c12378c17f83191bfe14b4034832106ca05f46934365844215342f0840316463812190ce011bc637fc028807706420c74702407780ee004218cd02f01ea046e2f083411c0903d6048831901ea40bc08d80ff00a20d0e25d868b074a13fc1eb841f0736035629f80d482371784249834300c60d941b382e705fe046c0e4c7c30fb207221b3ca851f45072614981c904310d36330860b1776403218cc09101ea40bc18c81031f3203fc0288d010bc23e5459180f308063cec6c5831780fe088418b417d82fa19443df880904323ff42018734863f43c45d383ee8633024481780f506860d342f083191a023cec7ca801905fe0c740568d8a863317842968255002a0064296806306321d3c39f8b0d235a1f0c411880f0ec210a421890f107de13cc2ac84af105242d44028813078a102c06c807f0072307418f42558bc2338c68182ff16460c742018255039215321a6d02f1e8634142f08fa316460c742018a051b1d0d0e7c88cff1e72005400c806106470bfc16ac74d22c21f64836425599c631fc17f8322833f00643a6831904a905be02f87430f1a14c41a8819f21f503d68e1902f01ea040c07f8011068a01d473640f5812203d4817816f05fe0b5405685e100320d0468142d5869a31fa0b7d02f0bc20d0479f416182de15545c391cf0cc2118a07ac091205e363c02b80171a0a006406c85bf001a1f0c3b48f43044243140428f9f02d6183c2f0834310723e8c1778a6b046603d403a82f305aa05821b2cd01150a340a1b1c10106290d4602f835086bb01a4589434d8032005403085bf0699053e8128103060214c45ab814f05290b860818adc83eb0064170414f83ea053a170c05705c10d2e0848264868f126c263851b07f10cbe5a0905a86430a7c3eb87ed1a4e12a4047431581e60142170c0d9136d0af62df87c285670acc661413d94e63802056c017015902ae01691a10107020c016815101563adc0a880c18bc22a147b440ab818203e415e802d0052020c2f082e10156024409e40ab87ca014403380aa85c32a147bf413d950a33e2041c0c105c200b409e808302a21784173ca851e7d020e15e813d05c20f9401685e101f201440a88b9d150a3e847cd8fa30106363209ec13d057a0b841f2802d0bc20b9c21680f900a22a147af8afd1eb90b9e5428f56827b0af403482e107ca00b42f080f900a203fc14182fd039604f43a68ff7003a2a1468a8a131a350b8606082e08197019c29980ca85c30af41f2802d02a200a416e8ecb1d9a3aa40788d4b0666020e03482ff01fe0b9c299887d10fe1e447fb8751029a2a8404189f285bb00a476342bd805a045415e8eb90bc22a147b942bd818200b40a88115056e1784016811502a20adc5428b9d1b2a005c5ce802d02a20adc01681511f1a36540488d0b1e92007411080c501f2011215bc0291d850a66032874c8523005c00a8c8084e3005c00a8c7e84cb04040818e5c849f005c00a8c82841f00a475441ad80523ada0d4c06706c5)) (q (ReplayFast.packedGroup 6 0x8cc8e891070169064634f807d0ce50266060842f00c60f94010803f00520e9c081873f1fca212c0aa8d57199a3b9c0988233013210220b0c1e300a1017e0608021007e0e9c02f8ed71d9e040c07ac0f51d55017e01f805f029301845fe405f807e0d3c0608021074e017c76f80f51d59017e060803f00520d3c01086bf204a017a0a0c3a5078212a407d405f9412017a082cd711af235d437e8d34807f024401f40fb80421d3c50e88230335019e0338ff7204e427452c8b468147008410f405f88260e942548346807f017c01f80a30ece0b3a051c03f002a005c02f80c1014610bc2f087670006000403e8c8681cf005400b8005000600041278c85007a3222051c03f00be02543b38290812b01d43ab403f81f600fa026c421027100fe01f804d1bea039c04a80c100be17bc06f860b1bfa17846fc81070cc2028c6fd81ff16ee10941ea831102fe0aa425540fb807e0134542823681cf00fc026809501820f941d38c5b192a007402f80f3061a178403e8df8812b00fc0268df3012a017c03a80c1074e06a40b04095807e0134060805f0bc2039c6fc404d818202540a4804c812b0134542804d01f6041404a40fb8182017c01f804d004203ec0a081a91ede3dd48378b23063a0f042018d7d13de3cb41108fdf0ff105060848cf281f70e9c8378b23063a231c2098d7d19e63dbc6368f7104ba3dd47bb80d909a21c2c4fb8b4313f1039e1d380750c1a15545c384630516473c50886890e89038e40188230321013606080e323060132071c03f01c6057a051c2490146079a071c0c1009a10bc0318021007e017c2f08cf91f0a09148c6852d1b063e0c1f880d902f6201c11991a2817f018c79b8d6b0a5a036418983f0809b00fc02f80c1074e178405f8f72807f013454280fb007e013402f80c10282007407180e70cc207fc12684cb22120c2a073c069034e040c07382d505fe025471241a780d209ac70940e78206134401e88d701cd038e0a0801d01c604146f68de71bde134429691ad11ae0a8a071cde71bde37a407180951bd9056621682a081cf384c70f8d2b09a214b407341419936040c651852d192601a417f81c91fee44bc59140fb809a2a1401f805f018203ec0848c991c1600740818e1105fe0b543b3835c81f700fc02680fb0206379a07dc05f0182379c6498de5003a01d42f480fb034e37b201fc04d150a01340608159007e10bc030814082eb01ac7e2403f82b2013402f803f020604246838fad16460c7420183171b2100fe060815900c20084026805f007e0b5417f81091f5900fe0108bcd10ce208c401806104ea0b5417f81af020a05d401f8fb8835f3ecc0bac07503390566026805f0182056408184cb071a05d20acc0c1009a052402f815902eb04247a2415981820084026805f02b204140d48ce51e9605d46b780570fa61cfc4328fe5007d06a603a8b87082603842aa843d0a760e6c0c7c3db0661056602f804d018204247a3815900d63d2a0acc02109a205d40ac81ae82ef018c03e41759e8a134446b403f804213444f2803f13dd056602b8d6e809b017c1a1804c819f1b9c5e5408580c226f40e4404d810a017c060804d037e178464f8e1502060914696805d0fa61f0c6f5807f1c450136060808500be033c02685e1020600846888fa9085e1d9c6ce822101b205dc7dd838d055a130426385cd04661024179855f144d01362f080cf0182021402f82450042013403089bd0f86365403f8fb6819f178402f8245019e030404280211ea23d247af8d75085e14b4063413380c610bc0aa40cf82063d42042c0c1010a017a05fc07502c1021603a83a702c1017e02f808518fa0c7402f8085002a08e2042c08500a20d04042805f23bd0216042805f0182033c0ac81751be602fc64a801d00ca0404099852f1bee063c6fd866d024105660678a8501820084067808500ca017c0ba815902023dbc217807c82b3019486b8a671ede0cec0ac85f30cda037c7b841758682033e02f823702ea017c06080cf0bc2460c7b940cf82ea021402f80c1019e019451a87c321ae299c7b78f77067628dc4474175868a05d20bed1c31b0505d602f8237010a017c0ba815e82ef008421a823f21be43120bac0c102b217847bf85e90cc203f430691c308262fcc0be415980420194080873f208e27d4401909d109a1f0c21a823f03ea2cb48628337067218e405b823104d9021602f8e4d00be02146f040bf950a37d2042c05f018202fc0428f2d150a078c79740cf8202057a05fc0c100be021405f8a851e5d02fe010810113ea1834411880302ea064479a4085978e017e02f8015017e021416785e1063a327a05fc05f002a005c02891c318f1021602f80c10396021400a8ce502921d8a042c341068a005400b8085053e470c209824f19160d541d24085a386321a02fc0c100be021402880bf1b620cb40d940bf991a00746d481031b720bfc05691c31a39021602f80c1017e033c174808502ee098c00e8c9905063fdc5ac8c9d142605620bbc0cf02ee007464d81a9193105de06782fd05d205da042c2e90109033e07f8de51926272400e86bf10f617846f580cf150a379a067cde501fe191c2978133099a13446f48ded0bde19b416086cd1bde1c243fd40bf817e0cb4067417781fe0b52067c0bf00be0304067816f003a056464d8283204e) (q (ReplayFast.packedGroup 6 0xb400240a9802e078201bc01d039d00be054802f006e37143378151015e3702054c02f1b7a00bc01b8dc502a2370401480a9005e373401780371b8a05446e08029001e372c03480051b76099c25d915f074636fc20183c1056a0fb45ed82ec806f00dc0178b230162104c6e140b1806e41bc1e08b23080600bc6e68005205e37041338dbd0a5a3ff44038fe513de01ac6e54037805e40bc6e08029006e02a605b8dc2806f00bc6e48dbd1b9a00148178dc104ce00a4034852d1b7e040c17f88ab20ce202c3e086bf216602f452e402f816600bc01b902f1d8900de0178005006e40bc74c4037805e02a401b8ecd1d523adc8c3806b1d9502a60728036813b027465f40a58a5a047a01bd02f006d023620f84c7074900de0178eb7006e00bc766852d1d923aa405282ff06d900e60808350806f00dc75c818d006e00bc75b4037805e00e401b8ec31dae3aac8c385f11da900de0c6802f1d923b347548ec7138e0bfc03a8af7006e38b201cc103005e02dc7618ed71d560bd4381804d056500be0598005005e00e474e8ebb1dbe00840468ecf085e05da052c23b14b9023601481191dba461c7564039807200147528e97011a10bc031852d07e2202c0028039231a00bc33a8aad020630f42548a8b05fe3a52046c039000a3a5c0028039005e02347518e9b0042040c26880290c1e00145658d45042a0d24009879d1975023601481191d3500e60178039011a03bc0468ec100c610bc014852d07e2201c36c8fe503f22f2a046c42f02060234052918d048e08ec75a40a580c610bc12c8ee6811b040c3368063085e00a4083808704023ad43d9823b0f7608340f7863b0a5500ee5d08222807300bc03580391d7200a42f180210c1e3b047538ebf015204247154039805e01ac0608103005e00840148167029200e41a481930f662f3c3ce81aa80733b9c759870302f2030a017c029016600140178e9d1d5a02dc0468ece805f00bc00280f500723a547528ea11d360bfc217852d06b629f201cc029009a00a40a4803900763ad40468ed68077040c01480871d560bfc19583df014900e60a48103007200ec75a8ed71aae333411d842f026100ee08180870e063aaa01cc2b3010e0b1201bc53106d9003626682af004200343af87430ee6036401b83a9007600e40ee8129024602c201bc2af00ae004c006875f01b204c43dc81dd03162f1401b40f5816e00a2017c0f5000a04940178028824b02cc75d402f9d2e00bc05b8eb8805f3b0401485eb085e018c29683f1100e198459a8233071a020420484c1005e260a090c40d0822045e3db8aed073503d6014860b016619cc08b40ef9d82463475f40b382a202cc0028e991d9a03d4754918701dd03d60a88eb681df468476540c98ce217ac07740b3805202cc19680b7882604e2059c0050166468405b9183018307dc75540b7a3063a6a059c0051d2e3ae4753808d005102be07e8028813333a4676803d19c9017e11980c8807f104c30681410741001601f805f013203046df800523063ae2002c03f00be36fc75380611d76030404c8eb9085e02bc00282591d8102be7538ebb03c638ac217806100423b04296918d14fa3afc07982c102f6201c6a48233208e02dc05a818b01b202cc65f409d8026352202fc09100be02bc07a809d059d02be01f805f1b8a024407a800300be00fc0578dc3018200a42f782cf01e636f402882fd0a5e312c26684d11b960b040bd8125046606140fe821a81eb024401f805f024237140608029048236f46e680f5150a0934884911f062205fc806909b069904860488103007e017c0578dc3018200a42f782411b7a050c6e6410f85fa01ea057c05f015e106404882ce815f024402f803f018236f46e68241015e13bc07ac05f018200fc01485ef1b4a412407f80f4815f017c01f8dcd018200a46de85ef03b637141a780af01ea03cc0db40f585fe1d341ab40af9b9a0bfc014862b1b4a41248d48531018a46c4108887f21f61bd413084cf0fa102a681a84d1084a2bd2044c0210265017e048805e810f10bc12c405f818200fc014805f010e10845ac8138810f02a402f80c1007e0584057802916b203d400591830042330c6a680d90976457c1d184030782021c1d884cd237a14fc086810e810f00a46a687f90ed20224043821d02d60d3207ac021074e048407a4161815201da090c0630e86202415c8a16815f460c15940a9868a017e060803f005217bc02f8121000a02a476f819b1d9e10bc756876700a209f48b3873681530484002800300be01e4060803f005217bc0b0876700a206ec1878ef5151a02bc2178b470e922cbc405828d0f1e402481289eb029a0a54149849b0152157416381e9115620f2057c05f0242058401f80c10ece01445468ef5000a000c76b8eab015e3b540bd806b04660dc476940af8042134407190350c221d44057888e82c3066c02f412180be05840cd8191018200fc0908ece82c3017c0608021007e0e9c081819b0ece058407ac0f51dad066e060803f02ce00a20c8c0ff0ece0142090c0630145017e060803f00be09bc04c82b3085e06440098d57231a030c0bd81211a8d06462178ccd231a030c0bd8cbd024308cc5744099818200fc0148413164604e202fc0c1004200fc014805f00c610bc04c8edf198a353c06c8ead05fe04840c88edd02f6) (ReplayFast.packedGroup 6 0x3da2043cf851b4602fc7114081810e03da026cf771c2202fc6cc403b8296023408b860b01fa198402684cb063a1e6401d859d05e6427c06082230d0e4294311403b8cc2182c1ea840902ca030401d404d8cc203f4305804d0ce6020484f90a505c505667a78d711bce339c0f883ce829f378c7278f431e7609c401c413380f617848178f3e826301ec5b083cb2232008c0cc804d113a0dec2f08f4919d610b400a8213062904a601181290665021e44e802301e6014417481010252346c6858087193d04a600a8171038e3eba090c5e11a2238540cb8d9c823b2d841e5811c823f3e347d18d8d1f36096c0b540f796c20f2c026889d01e601442f08d0302e23e6a075c10305fe016c16a40bf82060602027c52d053a3fdc813831e801b052c08f802301d6013c41080b1008e08bc0468121001a004407c8055017e3d547978f4519ce35c47a78e53002610b429980ff161902fe05f80f71e9a35bc67280450247053c63840f7820603dc2968129026232a4674814f024504c600982a1038e10b472a41298a5a35cc25b8d751a6a22ac091c80b044d03de6bc8cef0092396a05fcf2d1ad633840248e4c801b076c12e80f704ae00346f38f4519ce35c47a7842f01b21f244ed400d8046048c05f81291ade33940068de48253040c04d852d1a4637a40ac8c92817f37847968c5b19c2304405f412380463cdc6f78d79001a33ba090c60b01fa1984339809f057e0f5438d8a2f05e60d84093411f81d6013c41080b1008e08bc7a18d6d1e763ce4671805d0026006c0e38e4f01f2378c795810305c2055479e84250c1619841ea809e81d7011c027812100462084058822f011a048c094811f002203e402a813102660bfc0ad823d17362af410d80ff052e1ef40228acf01d61794742415b9b36343c7408013154603fc3a641339ef23dbc730823d040d04c60118f7d1b3e3efc6898e87057603fc3e9411f811a011c05881230046208411781db017a095c098813305fe047c5cd82bb137620040f781d50c1208741e083af212610b4705411f9f4e047c70941339f5a047c70c4129811a011c058804f0242048c0118821045e04a4099801101f201540ad810305fe0a743a68b9b02f630d40a78d0918e2364a0bdcd3d002632ca0adc02302b60aec7fb8177114e35f43e98cf282ef14b47e8415b99ee36047b880491cc504ce011822f03b602f412b813102060bfc14e874d17360b4464e80131a5504c611780bd04ba008c62d8131047a0aec4008ff7075e0f041d0840322de45944ed8df31afa036467941319bee047c7b84129804604c400880f900aa04a4099815b17360aec17e84b70fa632e20adce8d186a3eca099cf8102660aea098c023017a04c4081815b1c3e38446978ca302920aea0adc023023e36640068d0c82633ddc08f8dfc824708bc30585e301fa1984339809f06fa0f5438d8707084a0bcc311823304a2087459a80bd20c1013e05880470c1a104c4dc804f074a283c8e391b3045217f40d283cd03ad011e837915b0bfe011a090c821016208bc04681db024604847cc8f891a023d946c58f930036004c17f823d050204ac4dd8e6d03de03e43048e0104ba04f412b88c70b89048604680b10246208411781210262040c17f8177002203e402a815b053a3fdc813849b09520e94201901302d619447c580450f7e3f520bbc2ff02060b446ff8c971a4e050c0bb8e02826335ec6788f671ec6017400d82bb0a5a2eb47fb8ac31cba03e46f84123904208bc30580fd0cc208b404f867308060df41ea871b0e0e109417986230466094410e80bd042e29843e18f63024637fa090c821016208bc6c78d051f223db408c805d0036004c61a874d1cea0aec07c8f9f1c12182c330823b013e04c421283d4801b040c02b800c809f04841d083a507ae1eda006c013060e0034027415d8bb21754128871f0c9902ee05d815d008905de009812a82d714b47fe41678bda0e443e3832e821f023420482f308b2157c0de8a2680f700bc08a902f00f6132c8378b2300d62bb404783d7083e0e6c087802f03b603e47f380511dea04d40b082dd0052083c58b8eca82c3068c30585e30cc2451422c812707aa0b0a087c07b00d63b7c75a81671dad01ee017902f021e058407c80f100a23bd4546807b00520dfc15b820302d501ee017902f021e058407c8051061e06ec77a80f10c1603f4330867300f603f41ef879917961ac480a407b81fe2a3403d8edb1d9e3b147568cc51a9e05dc0a4868122a501ee546816b004601ec75581ab038d01ee0bb90671aa6332403d8ed282ef2914582821d177505ae7648d4b198222ac00d8c7082c300bc75b8ebb1d4e06b475c804d1a9203e4028827f040601ec65f410f805e40bc76f8eb51d9a3b5c014804d1aae3b040b08203021e33320b3c02f205e3b3477384d118be058607c8e38829301743e941438046060a0a0c7d3154504ce79b8f77175a39a2094c103020239a2092c0f90069048e7c48d8919fe040c380409b80c6040c0434053963e474c04d8052823f08ec00f81e5209a1d440ef901f2055046608c902f1f310466081902f1ed9041e0a882e681eb159c8af409d98fa0272077c24f04dd039614882b281870bdc17840c1800a424205ec06106b902ce0168e9c815702ac002408381060012058c209056102be0e08004805b)))) (q (q (ReplayFast.packedGroup 6 0x178c01a40e982063bea068c79907be2f2c28880d081cf00b474a405780ae00fa027c0690206013a072c0f9194d036e00c8dd281ab035407f81031c85035671e81011df902e67fb902701710336032825e819701840318eec818f3c5456e8f2881832a148c18dda817f02fc6d380571a6502fe02c9196812f0dbc1e584c5012d02f62f0802e817701a40aa874f0e9a109440787c3028e100c50540a181421d0a05cc16b174e43c2054c5e3040a1324333873d0c0901ee305807a81430c0c3df880910f2032a042c2fd00ca021204ec2ff036a2b348b04099884a010a026c04d01322d340438c48813312f415580da810f1724086804c806f0a9401b408581fe06d2040c21d00f7198456a4077854e08ac0ec405d860614cc2a6404387aa02c40218408809b12f44e0404b8206126a021c229215a094a006c08d02cd001e006822f000d00e68af81d90fde4032003c00722be076c25d83a323421214025804309fe2d742ea8a850aae03e404683450072045a025c00709760e8c8af8485068a023408b80d500ed00ee550886105f1003600384bb011e010c003800d03b62d74046915f083617543388115150a13fc08b855701f200e625d80390346138409380f505f500e61c38fe703120b94089400d805e010c0038151001a12ec1d183c122be100c5ae86710826106c047808d150a00e408b84e1237a146c29f805101761784025803b010e0304083404b9e923dcc7da86451f5d010e06b8006807712ec1d284030d160f0454291831a5a0bac70d40398d160f5c046811716ba175425d83a5059205443309145237a2a248d54037826a0442011c4090b3a0bca00fc14b022d003600f8142800f001c817800c800f001c03d81db0046183420981150eae106404a89b9031a0e945918b1f0076061c02a83c10952053c0ac80370206041400b80fb046900de79b8de1013a00e47264023800e01ec0ed8037099641bc035831d064a1e641e0804300963d3c7a28d711e7610b402e802300f9012e0258103009a090c0118103013207c400a86cb21763d642168f4a809b35b479c8f4119c609c402e80cc80973cac79683591e6d010e2658799063a01ac0a5808d022e03f4330803b021e057422c824b09be16842c980851fce316411186e302c100de003807b0332001c0ed8037026201ec099802304f22f1c08185e11e9235d47ab852d085a031a01bc14b011a045c07e803b0ce6116438c84de800f001c2098b23031a04543ab8055012a106403d80b7163e0484021804b02060bfc0268023006e02b40ca404d84e21c0c08d404b9506008c2f0817d1bf222940b440438086008c2f08118800f001c03d80a1015240bc07880b909962c8c0358799080603bc0268081017a36447d38f891f560ad402540bd85fe02f411e830502e60ad42168f96817b3e4c7de8023182e0cca040c0811edd01367df823d009902e60af8b0702ae074411e830514ba0ad42f087bd1f8209a47ca40a98142001c03d80a901723dbc7d68e0b1f4e0bfc8c38af71f5640bc3de85e503a63e2205cc0b9017a132c8378b23064a1e641e0840301020bfc05f823d02e610b409e40bf9f260e1470940819ef208f404040bd82be40bc17f85e102423e547dd8b1f085a08f40a240b9a05e3efc7cc8d9f1c3208f407489ca8153076c0508257000e01ec5b0831d01e60f2c08e8051061e09740ab823d03a210b439b8ae705fa3df2050c14b011a045c003807b03b6178c07e86610076043c22c815d223608cc38487190b42164c33980b9063a0f7c026808500a22b4c29990d7067e3eaa042c071014102067b28d7f19ea272c0f88a070f7901367d68f7d02ea344c6cf82b50036088436f400780f6013481780850152132c591806b063a1e64201808101ca02f405f802301ce0bfc08182d5015a0b7c6c9823d000d039e0118f71047a03da05fcf8b047a02fa040c0810046039c0e38332810301a4817808102d6203c7fb875101d60bfc08181c881d735ec7b3823d139502a6026902f00f603c4054911100460de42f08d951ee6005c07540a980f6013404280f100d202a401185e10252046429680ed1a2a33e417f86e48233368c7c28fc9002e040c0b640a980f6013404280f1205e010c29685e11b1a047c7b48403020602a458f8254810b0134817814b011a045c03d860b0bc603f4330810f08b2192c11987090e3216842c9867301720c741e083df010a039405e80bf004603dc17f8103202e0b5415a82de81ef35f441c80f9114d02fe6c48f631f1e33fc110801b157d02f67bb8d991f223ee402d8023042102168178069010a14b43e28ad305de43fc028408580d202040118085020600dc41c8c8a810b361c7c389cb1692453a040cfa51a0a09c47b681190199013603d81db00760204265906f164601ac18e83250f320f0420180bd017e013407280f7010a37cc01b8c98810b04ac17f8103010904ae67981971af903de7b18dff230e3e3a05fc08702d6201c4078fe50ea202fc0a180f7070627bc70e40f79be201fc69340bf901e1d444038fd9003e08ec81581c503bd021e0438023071a0e0c70f40879f4a3e7c70481cd1ed902062f08081205e021c7b98e0f017e3652043c0870a5a030401180f7002e08840ad8df91c36040c095415b8a5a08ec04d8c6d0e8d03de6c1809b1a5903067cd8e050536) (ReplayFast.packedGroup 6 0x1ac12880f103423104069413581260202099c081000e03fc0a880931c7d020604080ff068a0142083c493000e041a040c007010202ac0894131800e3a52097c413031d04ae0788d44825303cc6b1412781e6356a05fc0bf0095048e8c1806a81b717840068a8508323582054c0f31ac1012e0828a85001a048c41081050152025c0a88f0f009601ac07c8cdf1c9604140a88f0f0152025c025806b01e235a477b8105150a003409181050152025c0a88f0f01b605245518f04820b04148178f0e820b041475280a9012e208466f8f1f0096007403580f101f20b2c0e38e4a820b3c7c8178f0f0152025c025806b01f2392c082813719bd04160548097205e3c3c025806b01f2009c04540db81fe3c12054c3e501820d0408a806b01523bdc32b80b71e4902a60c68f0e813302641dc406d871e02a200dc01b01b5018e003810480bf029c017404ba306018c217802100fa0f940258ad7001a1784752882100be0042025cf1f085e018c1f8880b204a0e34254804b1e09017e66f902f1e1e01b403880751dee35a40358097085e0174792804700f608740a5804308ba16d4011805f0459048e2f08ea4824300b474c411f8406025a08ec0071d2d03360e580cc823740bc7844119845e3582041c093015501968d08082806738fc775806506063be407f8aa322c63fdc08c829705562f8417c87d510f2046c37986f700660a24783403380662a8208dc5330a623c1c1a28f08823338fc08c853100723c2208cceeb1c7e0c0c03281d9043a08643e0887b1df203fc89b8bd9058e2a8c3c881c1029a1bcc0f98a911e120134340800c80673bac2018a0f22be0e9410e8f09095200ca04fc5e30cc2182c04f83a307aa09441ed91c90c99044e542808a8223022c74c41078166054474c40eb81d634ca040c0f9005d017600e8069085a0cf2002ca8502a23be47748f0500ba3bfc040800501f238f41ba91a11e0502060a88ef900ba3bfc2168ee900d2008411f82ad016a08bc6ad882101b2334202ecee9020e100c5428f050c16044407c8e3d01020172088ca8502a23be48c18004820f2a1409c4085810a08740628eee810b076414b80851ddd03460038ef8818f001c04b40c1800e271c04b408b8bc200360638ea1020e031c750808b1e423bcc79480b7012e00340888f1a801b022c790800d1e1a02dc04b80d11e0203fc0608e4681a3003478680c71d4208bc7948d6500263bcc02d801d013a3c02006c08b001a3c82063c08b1e42031c0068f0c818f3c04063810301fe3c6c7238345012e030607c80c0818f031c66d80151de603440a88f0d003a0d1404b80691e020c8c79440d181163c8478d80c719b60054779811300d6416404b81191e1a0074068411981162f747904113818e336c00a808b1e423bcc03080190226025c224803f1e19044e0458f211de6034605d8f28818f031c00b889d1ac9031e0638097068a022c79080c7012e11247868f1b022a106403580571ac9031e0638f1b01163c84064c60b01920342063cef300d20294794408b82263c3408e809701160c246b2408b82263c3408e80970236336c08c808b1e36040477980c71d420c6c225806a823b044c78681190116070c78d4113818e3a8408980150239044e089801d023b336c08dc08b1e3604641018117163d044e08c808b1e360404779806504e61afc39f8097204a3f940ce803f00e601aa045c1511e1a022c010806b02263ca2045c1511e1a0d1404b808b02330464723806b0022031c7508ef300ea01b404b8d650442472c20183a10782424c8178f0c823303e472341178826025a083c82119b5031e79480c700d6041c78d81139de60d1404b81511e1a03e4723837523423c9a083c107012e3ca47798111809e3c02083c0c7022a01aa063c0c7020e3c6c0818f00818f031c78d8107820e0d1404b410782a23c340108ef300c200c2063c0a71e523bcc4108cdb0032041c06381b1060602547234107802608bc6b24097820a3a6c88781051d36025c776410581d240bc78340e981ea08bc0748d5e81eb08bc0828eec81d33c447768efb02063c5c02d82ff22c6082c66a8bb50026027204bc1071e2203a418e8d5f1642088404b87c3043203d478b4097863a357c110811100d62c843ce8cd50fa6025c78341118eda0c746af879d19aa04bc1b9410f85322a8a086c02100d5041e542910e820b3bec164915f0d162a1408285fd0c25041678b82ff02a23c1c5908d5f10422b5466a8bb5043a004c0628219008a1f0c07c876d22be467c03540f781f201aa07ac2ff1df502f622f8f0a8133026478384331e15026621a842f1e2501ae002806b008e00ba035d02f017a324406d8dd3000a374407a8dd50132375c00a806b1bba084418e8ab080d701ac00240f58682001600285e1005e208406b8c90817b1e6405e84cb0009035e0088055205e036c04c8dd701ae025420c8ddf1b4e34840918dd081af37546e880991bae377c2f0802f009e373a05ec053017902fe216827a800b001c6ed8093000902666e880f501ae00bc04c89c5017e34846d380ff02a2374c0bc8c910282373a07ac4ef0131035e04c85e1065a376a04cca851bb602f411780d7192205446e9801d1baa2ac45428ddb0bc200bc25d8031074a0e8c6ec8403078202641f640ef803a0d22075c05b1c75036e00e80da806b)) (q (ReplayFast.packedGroup 6 0x10404b8069002e087c07b8e48803b002c00280070106359c02d809d0209006e002800b074e020c003811d1dfa3344781801d0692038c034805b00360194031401980020064003802f010632ec009812a803300142f180470031000e002800701060462000c005010600a40038021005a000466b8013023100060018001000e020c0158cdd19b200f4272402b800600040038083002600ac1178d668057002c003808301c613943a887db0cba00ac01ec03d0826018a016c007010608bc1664021800a001c04180211dfa3344781824301dd00860058007074e020c016803f0023149400e801100d603940398020807f002c01f810f000e020c016803b1c9100fe0058007010600b401d8f2304ea03da01dc00b01060d2402a8069018100b60058005000e020c013ca3b010a390c054805b0089008661a8096803319cc06f40178016019c551400f800a001c07c80d480170014007800b1d5a001c0498eee802b0074024400f800a020c0058015205e01b400380e700d620841178115199e3564063801d0026071c00740158016017c0038ee90206029c0298ccf003208bc6ac82db205e004c0368057043e03a2007c0f91c75002e00281c1005a001c004c0090bc20034005800f00d6032c8e182da801f015404080f10185002e004800b01f2003a005c00b0012012c00b8ee90206029c0108ccf002a009c04b91d5013601b2013c18d007e01b2010c0a5012a025a00bc005002d00260028009002f002c7774009800a03540e0804b002e00840288e3b0c1a1064209800901d634cc6298a6300fe01ac15e8ca680430c042f0800d00420c746ac805909960e942018413012e00ec3f48b0118e60a5c06e402180120a0c81390bd16ad005e774800ba05e00260048097022a002c004809700da009c007806102f2334400a8005012a035401f400b80da002401380970206106400580cd00e2003c00b80211a65005e081801700ad01c604b80730181002e005806c804f025c013807901b5009e00280971dfa002c6b0801704420314721802180ea0302005c021022a003a004c06d0012001477e83e50382002c01380f300a2072c0b74027800a002c1f281c11ac2005c11080c500a2012c03f875101f20794007400b800a0f940e08a3b001600846b0800f01f201443eb8027001900261f281c100da021c00480010042023c199800e8013021c004807100d201b4044807d0e9a01ec0e4407d80d2072c03e8d328113021c004807100da0224078800e8113022c044804a81170f940e081cb0629021e004807100da356c0438e3d0a5e03c40078a67002a227466840878012049a038c0050206049c06a4009800a01a403680710012035403ec0f9001e10bc03e808a80e301c4043808d0095023e0338282811b14b403f87c31fee409c0a98a7c810f01c4056807b85fe012a038c01700d201c4668801d009601a43a7880f02ee02ec77f40718022080c71e80710146003a036c005011a001c036802d010e012c7758f0916463be4081807b022d0236002806d005a001c088407b85fe01a405c81c880db01b404180d080db020c03d8007012e0014046800700da3c2200dc06b00362f3203dc07b0126034203dc07b011b001c0498eea80f70f9403d8007022a024c669808d012a38fa046c00500d6018400c8f091546427400989c51ab9021e002812081032e1c070812f1ea501ee0488b1f0826031a036c04f0095019688e8d5a809b1edc3b583a4808704540174037824a00ba018c005000e3bf40588047006204ec02582ff016e01ec1148097043a04b41ea4033800a04fc02d80d51dfa2a8c3e9811a806300140038eee805704a47224025800e3bfa007c0af00d5002e078810c800b001c00581130009002e0268005a34200140558a8503f617a461581d7054a003c8af400582a20014005800710423a62005c007000a20840028a85004a010c0144005800e0d145ae84bb012e012c2ea808f000a0bdc0058031005600bc098802922da32ec6a280f900260284028402b8976001c1a28097011a2a1401b918300d6027c0154031801612ec0478007068a025c17b804b150a00340a881071dd6334c6ae8033053a004c07c819f01ad00160028e968057001c01580290106044a015c821000e020c0158ccf1de200c4091834500c500c600e8007001603c408a80f91ab2025c71d8013017d00ae003808300560184034806b022a018a015c083000e002c025829d10021ddc018806b137a01943e9802b1ac60c9c25d838d012d00ae0108435047e00ac58c406585fe33640dc91a119b900c604180070096045407c91a1012e00c46538cdd06ea3362018c007022a025c078800b053a00743e98030809b070403240458e9a0a740254043801a17840648cba806300c46b14039822a014a007c61d05b1002e040800b01f2001c09a800f0072048c031400f8016020407c80870072001c0a880b1012601ac0218233017a1024011800f1806117423f80ce808705440408007001603cc0498d5d01f2014c669806b01b23bac01c80f50012012c52e87bd208e17342128043013100e6277800b8016457c1938287097600447f383a307ee145c8de84e10ed5002e07f8045010204cc07f800b001204d402680070162457c01c91a1097600c43458403054e1e6472283c100da0fb41c28311084a) (q (ReplayFast.packedGroup 4 0x3c041801100c6001c0018013002f013c08240138016003c041801100c6001c035902f00da014c292842f071a131c156806919a2356c00f805d01b2009405a82330045000e0078003205e01b40058005001e001c041882119ae00cc72180131e320044031805d01ed004e0418031001d00460c6800f0072005405b800b000a001c0418011022a01ac030806d07ca03043068413137204241d28657078203542548f191ac6336400980fa802b011c0074011800a003c03784150b5a1764801902d0a1e04540b1800101e601dc1fd8b33009a042c0eb82050bfe02c418882bf1689003e02180050002001c041802f205e01b405985e5012e03b465d803701e200546a24001800240bc0364001802e003c4108000801f0014005800f0022020c0038f1d008e012c77e867305fe03f407c8f19037201aa008c005000e020c06a400f800a001c04180d50206001c041800f00d63c0c0418011000a001c041918d0209003e041800e802f0014041802f002e001c059810101f2389a00bc001000e0014014802f022a03e401a8083023e02ca008c10900c500060038083002245b4000801900363a8c00e8017012d0076002800b016601a41084017a0b200ba008c0050016000400c801b0106001c013800b000e0e9c04180110016001c041803b003a) (ReplayFast.packedGroup 2 0x7010600240028013014e020c0038015001a005c082800b0006003c041801100c62eb443e87c30a5e0404034800700021a7c3298303111e1bd43798261051e19fc61e4017802e004c003808301f238f200bc00b000a020c00780070006004400b80628027003c117800b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34600 : (runProg 6 (evenMask 217) (s34600,get4 s34600 0) p34600).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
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
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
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
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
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
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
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
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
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
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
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
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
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
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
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
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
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
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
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
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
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
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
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
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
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
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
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
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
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
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h50 h67 h74 h75 h85 h89 h98 h116 h118 h125
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u73 := (R u75 (R u74 (R u65 Z434 65) 74) 75)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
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
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s34600 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3649,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u116 Z1025 116),Z4904,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z1923 u97 97),(R Z6398 u125 125),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u116 (R Z2675 u114 114) 116),Z7138,(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩⟩,⟨⟨Z263,Z3873,Z263,Z263⟩,⟨(R u96 Z1242 96),Z5185,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2064 112),Z6723,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u50 Z2964 50),Z7470,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨(R u1 Z424 1),Z4270,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1485,Z5586,Z1485,Z1485⟩,⟨(R u48 Z2259 48),Z6849,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3182 u54 54),(R Z7585 u89 89),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u74 Z704 74),Z4618,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1645 96),Z5976,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2405 48),(R Z6988 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3399,(R (R Z7729 u89 89) u125 125),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3704,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1101,Z4927,Z1101,Z1101⟩,⟨(R u118 (R u98 Z1969 98) 118),(R Z6461 u85 85),(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨(R u118 (R Z2781 u114 114) 118),Z7170,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨(R Z296 u66 66),Z3986,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R Z1330 u10 10),Z5261,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R (R Z2131 u73 73) u97 97),Z6746,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3005,Z7498,Z3005,Z3005⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4354,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u32 Z1532 32),Z5704,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2303,Z6888,Z2303,Z2303⟩,⟨(R Z3258 u125 125),Z7627,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u75 Z767 75),Z4694,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z6090,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2437 112),(R Z7033 u125 125),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3463,Z7794,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z167,Z3762,Z167,Z167⟩,⟨Z1167,Z5057,Z1167,Z1167⟩,⟨Z2009,(R Z6504 u89 89),Z2009,Z2009⟩,⟨Z2823,Z7415,Z2823,Z2823⟩⟩,⟨⟨Z335,Z4070,Z335,Z335⟩,⟨(R u75 Z1406 75),Z5312,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u98 (R u74 Z2177 74) 98),Z6797,(R u98 (R u74 Z2177 74) 98),(R u98 (R u74 Z2177 74) 98)⟩,⟨Z3044,(R (R Z7521 u89 89) u125 125),Z3044,Z3044⟩⟩,⟨⟨Z621,Z4430,Z621,Z621⟩,⟨(R u32 Z1574 32),Z5749,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2336,Z6944,Z2336,Z2336⟩,⟨Z3320,(R Z7658 u85 85),Z3320,Z3320⟩⟩,⟨⟨Z883,Z4751,Z883,Z883⟩,⟨Z1818,(R Z6168 u125 125),Z1818,Z1818⟩,⟨(R u112 Z2478 112),Z7086,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3522,Z7830,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3854,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u32 Z1203 32),Z5111,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2027,Z6624,Z2027,Z2027⟩,⟨(R u118 (R u116 Z2867 116) 118),(R Z7437 u89 89),(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩⟩,⟨⟨Z360,Z4178,Z360,Z360⟩,⟨(R u96 Z1446 96),Z5507,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u75 Z2228 75),(R (R Z6818 u85 85) u89 89),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R u116 Z3092 116),Z7562,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R Z665 u73 73),Z4514,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1606 96),Z5837,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2363 48),Z6964,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3352,(R (R Z7687 u85 85) u125 125),Z3352,Z3352⟩⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z4827,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u116 Z1863 116),Z6336,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R (R Z7107 u85 85) u89 89),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3665,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u116 Z1030 116),Z4911,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1948 u54 54),(R Z6404 u85 85),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u116 (R Z2680 u114 114) 116),(R Z7144 u125 125),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z270,Z3877,Z270,Z270⟩,⟨Z1250,Z5192,Z1250,Z1250⟩,⟨(R u112 Z2071 112),Z6729,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2978,Z7483,Z2978,Z2978⟩⟩,⟨⟨(R u74 Z501 74),Z4290,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),Z5624,(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,⟨(R u112 Z2273 112),Z6859,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3211,Z7598,Z3211,Z3211⟩⟩,⟨⟨Z721,Z4638,Z721,Z721⟩,⟨(R u96 Z1649 96),Z6000,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2409 48),Z7001,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3436,Z7769,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z153,Z3712,Z153,Z153⟩,⟨(R u118 Z1134 118),Z4933,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1981,(R Z6477 u85 85),Z1981,Z1981⟩,⟨(R u118 (R Z2786 u114 114) 118),(R Z7399 u85 85),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z308,Z4006,Z308,Z308⟩,⟨(R u74 Z1352 74),Z5266,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2136,(R Z6781 u85 85),Z2136,Z2136⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7503 u85 85),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z565,Z4378,Z565,Z565⟩,⟨(R u96 Z1546 96),Z5720,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2307,Z6893,Z2307,Z2307⟩,⟨Z3262,(R Z7631 u125 125),Z3262,Z3262⟩⟩,⟨⟨Z774,Z4710,Z774,Z774⟩,⟨Z1770,Z6110,Z1770,Z1770⟩,⟨(R u48 Z2460 48),(R Z7070 u85 85),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3495,Z7800,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z187,Z3821,Z187,Z187⟩,⟨Z1181,Z5064,Z1181,Z1181⟩,⟨Z2015,(R (R Z6530 u89 89) u125 125),Z2015,Z2015⟩,⟨Z2833,Z7421,Z2833,Z2833⟩⟩,⟨⟨Z342,Z4086,Z342,Z342⟩,⟨(R u32 Z1418 32),Z5414,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u74 Z2181 74),Z6803,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3049,Z7536,Z3049,Z3049⟩⟩,⟨⟨Z639,Z4450,Z639,Z639⟩,⟨(R u32 Z1578 32),Z5785,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2345 u125 125),(R Z6948 u89 89),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3324,(R Z7664 u85 85),Z3324,Z3324⟩⟩,⟨⟨(R u50 Z901 50),Z4763,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u98 Z1846 98),(R Z6301 u85 85),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u112 Z2482 112),Z7092,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3531,(R Z7850 u125 125),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3858,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u32 Z1212 32),Z5137,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2032 48),Z6640,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u118 (R u116 Z2878 116) 118),(R (R Z7443 u89 89) u125 125),(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩⟩,⟨⟨Z379,Z4202,Z379,Z379⟩,⟨(R u96 Z1456 96),Z5537,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u75 Z2233 75),(R Z6825 u85 85),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3108,(R (R Z7567 u85 85) u89 89),Z3108,Z3108⟩⟩,⟨⟨(R Z670 u73 73),Z4530,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1628 32),Z5859,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2377 112),(R Z6970 u125 125),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3372,(R Z7702 u89 89),Z3372,Z3372⟩⟩,⟨⟨(R Z985 u67 67),Z4852,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6346 u125 125),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z7114 u85 85),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),Z3672,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97)⟩,⟨Z1044,Z4916,Z1044,Z1044⟩,⟨(R u98 Z1955 98),Z6436,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u118 Z2763 118),(R Z7151 u125 125),(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨Z277,Z3882,Z277,Z277⟩,⟨(R (R Z1278 u17 17) u57 57),Z5224,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨Z2079,Z6735,Z2079,Z2079⟩,⟨Z2988,(R Z7487 u125 125),Z2988,Z2988⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4306,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),Z5652,(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,⟨(R u112 Z2280 112),Z6866,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3233,Z7605,Z3233,Z3233⟩⟩,⟨⟨Z748,Z4662,Z748,Z748⟩,⟨(R u96 Z1653 96),(R Z6026 u125 125),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2429 112),Z7009,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3447,(R Z7775 u125 125),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z159,Z3721,Z159,Z159⟩,⟨(R Z1142 u85 85),Z4968,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1992,(R Z6484 u85 85),Z1992,Z1992⟩,⟨Z2797,Z7404,Z2797,Z2797⟩⟩,⟨⟨Z321,Z4030,Z321,Z321⟩,⟨Z1362,Z5291,Z1362,Z1362⟩,⟨(R u98 Z2164 98),Z6786,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3028,(R Z7509 u85 85),Z3028,Z3028⟩⟩,⟨⟨(R Z591 u10 10),Z4398,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1556 96),Z5730,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2314,Z6932,Z2314,Z2314⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7639 u85 85) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4730,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1789 u33 33) u51 51),(R Z6121 u85 85),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u48 Z2469 48),Z7075,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3503,Z7813,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3826,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1194,Z5071,Z1194,Z1194⟩,⟨Z2019,Z6588,Z2019,Z2019⟩,⟨Z2837,(R Z7426 u85 85),Z2837,Z2837⟩⟩,⟨⟨(R Z349 u67 67),Z4102,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1425 32),Z5430,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2203,(R Z6807 u89 89),Z2203,Z2203⟩,⟨(R Z3074 u52 52),Z7542,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z646,Z4466,Z646,Z646⟩,⟨(R u32 Z1582 32),Z5810,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2349 48),Z6955,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3328,(R Z7670 u85 85),Z3328,Z3328⟩⟩,⟨⟨Z920,Z4777,Z920,Z920⟩,⟨Z1851,(R Z6308 u89 89),Z1851,Z1851⟩,⟨(R u112 Z2487 112),(R Z7096 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3862,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1219 32),Z5145,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2041 48),(R Z6700 u125 125),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2933 113),Z7458,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z391,Z4218,Z391,Z391⟩,⟨Z1471,Z5541,Z1471,Z1471⟩,⟨Z2242,(R Z6830 u89 89),Z2242,Z2242⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7574 u85 85),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z681,Z4546,Z681,Z681⟩,⟨(R u32 Z1634 32),Z5867,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2387 112),(R Z6975 u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3384,(R Z7708 u89 89),Z3384,Z3384⟩⟩,⟨⟨Z992,Z4858,Z992,Z992⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6356 u85 85),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u113 Z2615 113),(R Z7119 u89 89),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3684,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1067 u17 17) u53 53),Z4922,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨(R u118 Z1960 118),(R (R Z6452 u85 85) u89 89),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 Z2774 118),(R Z7157 u125 125),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z288,Z3886,Z288,Z288⟩,⟨Z1309,Z5239,Z1309,Z1309⟩,⟨(R (R Z2107 u33 33) u57 57),Z6740,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨(R Z2996 u114 114),Z7492,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u75 Z545 75),Z4326,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1522 32),Z5671,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2287 112),(R Z6880 u125 125),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3254,Z7614,Z3254,Z3254⟩⟩,⟨⟨(R u75 Z763 75),Z4678,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u96 Z1657 96),Z6067,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2433 112),(R Z7015 u125 125),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3455,(R Z7781 u125 125),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z163,Z3758,Z163,Z163⟩,⟨Z1159,Z5011,Z1159,Z1159⟩,⟨Z2002,(R (R Z6490 u85 85) u125 125),Z2002,Z2002⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7410 u125 125),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z328,Z4054,Z328,Z328⟩,⟨(R u75 Z1394 75),Z5305,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u98 Z2170 98),(R Z6792 u125 125),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3035,(R Z7514 u89 89),Z3035,Z3035⟩⟩,⟨⟨(R u75 Z600 75),Z4414,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1560 96),Z5744,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2326,Z6937,Z2326,Z2326⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7652 u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4737,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1813 u67 67) u97 97),Z6140,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2474 112),(R Z7081 u125 125),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3512,(R Z7817 u125 125),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3830,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1198 u85 85),Z5091,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2023,Z6613,Z2023,Z2023⟩,⟨(R (R Z2861 u52 52) u54 54),(R Z7432 u85 85),(R (R Z2861 u52 52) u54 54),(R (R Z2861 u52 52) u54 54)⟩⟩,⟨⟨Z354,Z4122,Z354,Z354⟩,⟨(R u32 Z1432 32),Z5484,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u75 Z2224 75),Z6814,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R u116 Z3080 116),Z7548,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z653,Z4490,Z653,Z653⟩,⟨(R u96 Z1602 96),Z5830,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2359 48),(R Z6959 u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3337,(R Z7683 u85 85),Z3337,Z3337⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4802,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R u98 Z1857 98),Z6320,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u113 Z2515 113),Z7103,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3560⟩⟩,⟨⟨⟨Z247,Z3869,Z247,Z247⟩,⟨(R u96 Z1235 96),Z5164,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2048 48),Z6716,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2958,Z7464,Z2958,Z2958⟩⟩,⟨⟨Z403,Z4242,Z403,Z403⟩,⟨Z1480,Z5565,Z1480,Z1480⟩,⟨(R u48 Z2249 48),(R Z6836 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3165,(R Z7579 u89 89),Z3165,Z3165⟩⟩,⟨⟨Z695,Z4582,Z695,Z695⟩,⟨(R u32 Z1639 32),Z5872,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2401,(R (R Z6981 u85 85) u125 125),Z2401,Z2401⟩,⟨Z3392,(R Z7714 u89 89),Z3392,Z3392⟩⟩,⟨⟨Z1018,Z4882,Z1018,Z1018⟩,⟨(R Z1918 u97 97),Z6370,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u116 Z2671 116),(R Z7125 u89 89),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3651,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1027,Z4906,Z1027,Z1027⟩,⟨Z1924,(R Z6400 u125 125),Z1924,Z1924⟩,⟨(R u116 (R Z2676 u114 114) 116),Z7141,(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩⟩,⟨⟨Z267,Z3874,Z267,Z267⟩,⟨(R u96 Z1244 96),Z5186,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2065 112),Z6724,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2965,Z7471,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z426 1),Z4274,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1486,Z5597,Z1486,Z1486⟩,⟨(R u48 Z2260 48),Z6853,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3184 u54 54),(R Z7586 u89 89),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z705,Z4626,Z705,Z705⟩,⟨(R u96 Z1646 96),Z5980,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2406 48),(R Z6989 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3432,(R Z7730 u89 89),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3706,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1119 u54 54),Z4928,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u118 Z1970 118),(R Z6462 u85 85),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 (R Z2782 u114 114) 118),(R Z7171 u125 125),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨(R Z298 u66 66),Z3994,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R Z1333 u10 10),Z5263,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6747 u125 125),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3006,Z7499,Z3006,Z3006⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4366,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u32 Z1533 32),Z5706,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2304,(R Z6889 u85 85),Z2304,Z2304⟩,⟨(R Z3259 u125 125),Z7628,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u75 Z768 75),Z4698,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z6092,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨Z2453,(R Z7035 u125 125),Z2453,Z2453⟩,⟨Z3464,(R Z7795 u125 125),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z184,Z3763,Z184,Z184⟩,⟨Z1172,Z5058,Z1172,Z1172⟩,⟨Z2010,(R Z6520 u89 89),Z2010,Z2010⟩,⟨Z2828,Z7416,Z2828,Z2828⟩⟩,⟨⟨Z336,Z4074,Z336,Z336⟩,⟨(R Z1408 u89 89),Z5362,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u74 Z2178 74),Z6798,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3046,Z7531,Z3046,Z3046⟩⟩,⟨⟨Z622,Z4438,Z622,Z622⟩,⟨(R u32 Z1575 32),Z5750,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2342 u125 125),(R Z6945 u125 125),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3321,(R (R Z7659 u85 85) u125 125),Z3321,Z3321⟩⟩,⟨⟨Z894,Z4757,Z894,Z894⟩,⟨Z1827,Z6293,Z1827,Z1827⟩,⟨(R u112 Z2479 112),Z7087,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3524,(R Z7831 u125 125),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3855,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1206 32),Z5114,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2028,(R Z6625 u125 125),Z2028,Z2028⟩,⟨(R u118 Z2870 118),(R Z7440 u89 89),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z375,Z4182,Z375,Z375⟩,⟨(R u96 Z1450 96),Z5508,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2229,(R Z6820 u85 85),Z2229,Z2229⟩,⟨(R u116 Z3093 116),(R Z7563 u125 125),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R Z666 u73 73),Z4518,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1607 96),Z5849,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2364 48),Z6967,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3353,(R Z7697 u89 89),Z3353,Z3353⟩⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z4848,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u116 Z1864 116),Z6338,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 (R u113 Z2602 113) 116),(R Z7109 u85 85),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3666,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u116 Z1031 116),Z4912,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R Z1950 u34 34) u54 54),Z6416,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z7145,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z273,Z3878,Z273,Z273⟩,⟨Z1255,Z5203,Z1255,Z1255⟩,⟨(R u112 Z2073 112),(R Z6730 u125 125),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2979,Z7484,Z2979,Z2979⟩⟩,⟨⟨(R u74 Z504 74),Z4294,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R (R Z1515 u89 89) u125 125),Z5631,(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨(R u112 Z2274 112),Z6860,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3222,Z7601,Z3222,Z3222⟩⟩,⟨⟨Z724,Z4642,Z724,Z724⟩,⟨(R u96 Z1650 96),Z6014,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2410 48),Z7002,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3437,Z7772,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z154,Z3716,Z154,Z154⟩,⟨Z1138,Z4934,Z1138,Z1138⟩,⟨Z1988,(R Z6480 u85 85),Z1988,Z1988⟩,⟨Z2787,(R Z7400 u89 89),Z2787,Z2787⟩⟩,⟨⟨Z309,Z4010,Z309,Z309⟩,⟨(R u74 Z1353 74),Z5267,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R (R Z2158 u10 10) u34 34),(R Z6782 u89 89),(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7504 u85 85),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z587 u10 10) u11 11),Z4382,(R (R Z587 u10 10) u11 11),(R (R Z587 u10 10) u11 11)⟩,⟨(R u96 Z1547 96),Z5723,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2311,Z6897,Z2311,Z2311⟩,⟨Z3264,(R (R Z7634 u85 85) u89 89),Z3264,Z3264⟩⟩,⟨⟨Z777,Z4718,Z777,Z777⟩,⟨Z1783,Z6111,Z1783,Z1783⟩,⟨(R u48 Z2464 48),(R Z7071 u89 89),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3498,Z7801,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3823,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1184,Z5068,Z1184,Z1184⟩,⟨Z2016,(R (R Z6532 u89 89) u125 125),Z2016,Z2016⟩,⟨Z2834,(R Z7422 u125 125),Z2834,Z2834⟩⟩,⟨⟨Z346,Z4090,Z346,Z346⟩,⟨(R u32 Z1419 32),Z5417,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u98 (R u74 Z2182 74) 98),Z6804,(R u98 (R u74 Z2182 74) 98),(R u98 (R u74 Z2182 74) 98)⟩,⟨Z3050,Z7537,Z3050,Z3050⟩⟩,⟨⟨Z640,Z4454,Z640,Z640⟩,⟨(R u32 Z1579 32),Z5788,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2346 u125 125),Z6950,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3325,(R Z7665 u85 85),Z3325,Z3325⟩⟩,⟨⟨(R u50 Z902 50),Z4769,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u116 (R u98 Z1847 98) 116),(R Z6302 u85 85),(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u112 Z2483 112),Z7093,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3536,(R Z7851 u125 125),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3859,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1215 32),Z5139,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2035 48),(R Z6650 u125 125),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u116 Z2885 116),Z7453,(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨Z380,Z4206,Z380,Z380⟩,⟨(R u96 Z1457 96),Z5538,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u75 Z2234 75),(R Z6826 u85 85),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3109,(R Z7569 u85 85),Z3109,Z3109⟩⟩,⟨⟨Z671,Z4534,Z671,Z671⟩,⟨(R u32 Z1629 32),Z5861,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2378 112),(R (R Z6971 u85 85) u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3375,(R Z7703 u89 89),Z3375,Z3375⟩⟩,⟨⟨(R Z986 u67 67),Z4854,(R Z986 u67 67),(R Z986 u67 67)⟩,⟨(R Z1893 u33 33),(R Z6347 u125 125),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u113 Z2612 113),(R Z7115 u85 85),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3675,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1056,Z4919,Z1056,Z1056⟩,⟨(R u118 (R u98 Z1956 98) 118),Z6440,(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,⟨(R u118 Z2764 118),Z7154,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z281,Z3883,Z281,Z281⟩,⟨(R (R Z1279 u17 17) u57 57),Z5227,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨Z2083,(R Z6736 u85 85),Z2083,Z2083⟩,⟨Z2991,(R Z7488 u125 125),Z2991,Z2991⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4310,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1519,Z5658,Z1519,Z1519⟩,⟨(R u112 Z2281 112),(R Z6868 u125 125),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3234,Z7608,Z3234,Z3234⟩⟩,⟨⟨(R Z749 u11 11),Z4666,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1654 96),Z6042,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2430 112),Z7012,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3451,Z7778,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z160,Z3724,Z160,Z160⟩,⟨Z1148,Z5001,Z1148,Z1148⟩,⟨Z1993,(R Z6485 u85 85),Z1993,Z1993⟩,⟨Z2807,Z7407,Z2807,Z2807⟩⟩,⟨⟨Z322,Z4038,Z322,Z322⟩,⟨Z1371,Z5298,Z1371,Z1371⟩,⟨(R u74 Z2166 74),Z6789,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3030,(R Z7510 u85 85),Z3030,Z3030⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z4402,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u96 Z1557 96),Z5731,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2315,Z6933,Z2315,Z2315⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7640 u85 85) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4733,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1791 u33 33) u51 51),(R Z6124 u85 85),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u48 Z2471 48),Z7078,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3505,(R Z7814 u125 125),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3827,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R Z1195 u85 85),Z5072,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2020,Z6592,Z2020,Z2020⟩,⟨Z2838,(R Z7427 u85 85),Z2838,Z2838⟩⟩,⟨⟨(R Z351 u67 67),Z4106,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1426 32),Z5453,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2212 u11 11),Z6809,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3075,Z7543,Z3075,Z3075⟩⟩,⟨⟨Z647,Z4470,Z647,Z647⟩,⟨(R u96 Z1599 96),Z5813,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2350 48),Z6956,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3331,(R Z7671 u85 85),Z3331,Z3331⟩⟩,⟨⟨(R Z931 u114 114),Z4778,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R u116 Z1852 116),Z6314,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2511 113),Z7098,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3863,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1221 32),Z5146,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2044 48),(R Z6706 u125 125),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2942 u89 89) u125 125),Z7459,(R (R Z2942 u89 89) u125 125),(R (R Z2942 u89 89) u125 125)⟩⟩,⟨⟨Z392,Z4222,Z392,Z392⟩,⟨Z1475,Z5558,Z1475,Z1475⟩,⟨(R u48 Z2243 48),(R Z6831 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7575 u85 85),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z692 u10 10),Z4550,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1636 32),Z5868,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2388 112),(R Z6978 u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3385,(R Z7709 u89 89),Z3385,Z3385⟩⟩,⟨⟨Z1010,Z4863,Z1010,Z1010⟩,⟨Z1899,(R Z6357 u89 89),Z1899,Z1899⟩,⟨(R u113 Z2616 113),(R Z7120 u89 89),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3699,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1068 u17 17) u53 53),Z4923,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R u118 (R u98 Z1962 98) 118),(R Z6457 u85 85),(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨(R u118 Z2775 118),Z7167,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z289,Z3974,Z289,Z289⟩,⟨Z1312,Z5242,Z1312,Z1312⟩,⟨(R (R Z2108 u33 33) u57 57),Z6741,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨(R Z2997 u114 114),Z7493,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R u75 Z548 75),Z4338,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1523 32),Z5679,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2295,(R Z6882 u125 125),Z2295,Z2295⟩,⟨Z3255,Z7615,Z3255,Z3255⟩⟩,⟨⟨Z764,Z4682,Z764,Z764⟩,⟨(R u96 Z1658 96),Z6068,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2434 112),Z7018,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3456,Z7791,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z164,Z3759,Z164,Z164⟩,⟨Z1160,Z5053,Z1160,Z1160⟩,⟨Z2004,(R (R Z6491 u85 85) u125 125),Z2004,Z2004⟩,⟨Z2815,(R Z7411 u85 85),Z2815,Z2815⟩⟩,⟨⟨Z329,Z4058,Z329,Z329⟩,⟨(R u75 Z1396 75),Z5306,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u98 (R u74 Z2171 74) 98),Z6793,(R u98 (R u74 Z2171 74) 98),(R u98 (R u74 Z2171 74) 98)⟩,⟨Z3037,(R Z7515 u89 89),Z3037,Z3037⟩⟩,⟨⟨(R u75 Z601 75),Z4418,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u96 Z1561 96),Z5745,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2330,Z6938,Z2330,Z2330⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7653 u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4740,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1814 u67 67) u97 97),Z6156,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u112 Z2475 112),Z7082,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3515,Z7827,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3831,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1199,Z5097,Z1199,Z1199⟩,⟨Z2024,Z6616,Z2024,Z2024⟩,⟨(R (R Z2862 u52 52) u54 54),(R (R Z7433 u85 85) u125 125),(R (R Z2862 u52 52) u54 54),(R (R Z2862 u52 52) u54 54)⟩⟩,⟨⟨Z356,Z4146,Z356,Z356⟩,⟨(R u96 Z1440 96),Z5487,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u75 Z2225 75),Z6815,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3081,Z7549,Z3081,Z3081⟩⟩,⟨⟨Z658,Z4494,Z658,Z658⟩,⟨(R u96 Z1603 96),Z5831,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2360 48),(R Z6960 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3339,(R (R Z7684 u85 85) u125 125),Z3339,Z3339⟩⟩,⟨⟨Z936,Z4818,Z936,Z936⟩,⟨(R u116 (R u98 Z1858 98) 116),Z6322,(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨(R u113 Z2517 113),Z7104,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3561⟩⟩,⟨⟨⟨Z259,Z3870,Z259,Z259⟩,⟨(R u96 Z1236 96),Z5173,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2050 48),(R Z6719 u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2959,Z7465,Z2959,Z2959⟩⟩,⟨⟨Z404,Z4258,Z404,Z404⟩,⟨Z1481,Z5577,Z1481,Z1481⟩,⟨(R u48 Z2253 48),(R Z6837 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3179 u54 54),(R Z7580 u89 89),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R Z697 u10 10),Z4586,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1642 32),Z5895,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2402 48),(R Z6983 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3394,(R Z7715 u89 89),Z3394,Z3394⟩⟩,⟨⟨(R u116 Z1019 116),Z4900,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1919 u97 97),Z6372,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u116 Z2672 116),(R Z7126 u89 89),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3656,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u116 Z1028 116),Z4907,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R Z1945 u34 34) u54 54),(R Z6401 u85 85),(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨(R u116 (R Z2677 u114 114) 116),Z7142,(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩⟩,⟨⟨Z268,Z3875,Z268,Z268⟩,⟨(R u96 Z1245 96),Z5189,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2067 112),Z6727,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u50 Z2966 50),Z7472,(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨(R u74 Z497 74),Z4278,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1489,Z5603,Z1489,Z1489⟩,⟨(R u48 Z2261 48),(R Z6855 u125 125),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u118 Z3202 118),(R (R Z7587 u89 89) u125 125),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R u74 Z714 74),Z4630,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1647 96),(R Z5981 u85 85),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2407 48),(R Z6990 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3433,(R (R Z7731 u89 89) u125 125),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z141,Z3708,Z141,Z141⟩,⟨(R Z1121 u54 54),Z4929,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1977,(R Z6464 u85 85),Z1977,Z1977⟩,⟨(R u118 (R Z2783 u114 114) 118),(R Z7172 u125 125),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨(R Z299 u66 66),Z3998,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u74 Z1347 74),Z5264,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R Z2134 u73 73) u97 97),Z6779,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3009,(R Z7500 u125 125),Z3009,Z3009⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4370,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1534 32),Z5707,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2305,(R Z6890 u89 89),Z2305,Z2305⟩,⟨(R Z3260 u125 125),(R Z7629 u125 125),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u75 Z769 75),Z4702,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R Z6098 u125 125),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2457 48),Z7068,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3465,(R Z7796 u125 125),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z185,Z3764,Z185,Z185⟩,⟨Z1173,Z5060,Z1173,Z1173⟩,⟨Z2013,(R Z6522 u89 89),Z2013,Z2013⟩,⟨Z2831,Z7419,Z2831,Z2831⟩⟩,⟨⟨Z340,Z4078,Z340,Z340⟩,⟨Z1413,Z5368,Z1413,Z1413⟩,⟨(R u98 Z2179 98),Z6799,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3047,Z7532,Z3047,Z3047⟩⟩,⟨⟨Z628,Z4442,Z628,Z628⟩,⟨(R u32 Z1576 32),Z5751,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2343,Z6946,Z2343,Z2343⟩,⟨Z3322,(R Z7660 u85 85),Z3322,Z3322⟩⟩,⟨⟨(R u50 Z896 50),Z4758,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R (R Z1839 u34 34) u52 52),Z6294,(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨(R u112 Z2480 112),Z7088,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3525,(R Z7832 u125 125),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3856,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u32 Z1209 32),Z5121,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2029,(R Z6626 u125 125),Z2029,Z2029⟩,⟨(R u116 Z2872 116),(R Z7441 u89 89),(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨Z377,Z4190,Z377,Z377⟩,⟨(R u96 Z1451 96),Z5531,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u75 Z2230 75),(R Z6821 u85 85),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R u116 Z3098 116),Z7564,(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨(R Z667 u73 73),Z4522,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1608 96),Z5852,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2375 112),Z6968,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3357,(R Z7698 u89 89),Z3357,Z3357⟩⟩,⟨⟨Z967,Z4850,Z967,Z967⟩,⟨Z1871,Z6342,Z1871,Z1871⟩,⟨(R u116 (R u113 Z2603 113) 116),(R Z7110 u85 85),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3668,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u116 Z1035 116),Z4913,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u98 Z1951 98),Z6417,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z7148,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z275,Z3880,Z275,Z275⟩,⟨Z1257,Z5211,Z1257,Z1257⟩,⟨(R u112 Z2074 112),Z6733,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2984,(R Z7485 u125 125),Z2984,Z2984⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4298,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R (R Z1516 u85 85) u125 125),Z5649,(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,⟨(R u112 Z2275 112),(R Z6862 u125 125),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3223,Z7602,Z3223,Z3223⟩⟩,⟨⟨(R Z746 u11 11),Z4646,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u96 Z1651 96),Z6020,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2411 48),Z7006,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3445,Z7773,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z157,Z3718,Z157,Z157⟩,⟨(R u118 Z1139 118),Z4935,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1989,(R Z6481 u85 85),Z1989,Z1989⟩,⟨Z2795,Z7402,Z2795,Z2795⟩⟩,⟨⟨Z310,Z4014,Z310,Z310⟩,⟨(R Z1355 u89 89),Z5280,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2159 u10 10),Z6784,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7505 u85 85),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4390,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1548 96),Z5724,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2312,Z6898,Z2312,Z2312⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7635 u85 85) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4722,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6112,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2465 48),Z7073,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3500,(R Z7802 u125 125),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3824,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1192,Z5069,Z1192,Z1192⟩,⟨Z2017,Z6569,Z2017,Z2017⟩,⟨Z2835,(R (R Z7423 u85 85) u89 89),Z2835,Z2835⟩⟩,⟨⟨(R Z347 u67 67),Z4094,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1420 32),Z5423,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2189,(R Z6805 u125 125),Z2189,Z2189⟩,⟨Z3051,(R Z7538 u125 125),Z3051,Z3051⟩⟩,⟨⟨Z643,Z4458,Z643,Z643⟩,⟨(R u32 Z1580 32),Z5795,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2347 u125 125),Z6951,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3326,(R (R Z7666 u85 85) u125 125),Z3326,Z3326⟩⟩,⟨⟨(R u50 Z903 50),Z4771,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u98 Z1848 98),(R Z6304 u85 85),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u112 Z2484 112),(R Z7094 u125 125),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3860,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1216 32),Z5143,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2038 48),Z6692,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2921 113),Z7454,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z385,Z4210,Z385,Z385⟩,⟨(R u96 Z1458 96),Z5539,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u75 Z2235 75),(R Z6827 u85 85),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3115,(R Z7570 u85 85),Z3115,Z3115⟩⟩,⟨⟨Z679,Z4538,Z679,Z679⟩,⟨(R u32 Z1630 32),Z5862,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2385 112),(R Z6973 u85 85),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3378,(R (R Z7704 u89 89) u125 125),Z3378,Z3378⟩⟩,⟨⟨(R Z988 u67 67),Z4855,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6348 u125 125),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u113 Z2613 113),(R Z7116 u85 85),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3677,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1064 u17 17) u53 53),Z4920,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u98 Z1957 98),(R Z6448 u125 125),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u118 Z2768 118),Z7155,(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z282,Z3884,Z282,Z282⟩,⟨(R (R Z1280 u17 17) u57 57),Z5231,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨Z2084,(R Z6737 u89 89),Z2084,Z2084⟩,⟨(R Z2993 u114 114),(R Z7489 u85 85),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4314,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1520 32),Z5661,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2285 112),Z6878,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3235,Z7609,Z3235,Z3235⟩⟩,⟨⟨(R u75 Z761 75),Z4670,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u96 Z1655 96),Z6052,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2431 112),Z7013,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3452,Z7779,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z161,Z3741,Z161,Z161⟩,⟨Z1149,Z5007,Z1149,Z1149⟩,⟨Z1996,(R Z6488 u85 85),Z1996,Z1996⟩,⟨(R (R Z2808 u51 51) u53 53),Z7408,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z323,Z4046,Z323,Z323⟩,⟨Z1375,Z5303,Z1375,Z1375⟩,⟨(R u98 Z2167 98),Z6790,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3031,(R (R Z7511 u85 85) u125 125),Z3031,Z3031⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z4406,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u96 Z1558 96),Z5733,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2318,(R Z6934 u85 85),Z2318,Z2318⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7641 u85 85) u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4734,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1796,Z6136,Z1796,Z1796⟩,⟨(R u112 Z2472 112),Z7079,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3506,Z7815,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z194,Z3828,Z194,Z194⟩,⟨(R Z1196 u85 85),Z5077,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2021,(R Z6600 u125 125),Z2021,Z2021⟩,⟨Z2839,(R Z7430 u85 85),Z2839,Z2839⟩⟩,⟨⟨(R Z352 u67 67),Z4114,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1430 32),Z5455,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2214 u11 11),Z6810,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨(R Z3077 u52 52),Z7544,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z648,Z4474,Z648,Z648⟩,⟨(R u96 Z1600 96),Z5815,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2351 48),Z6957,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3333,(R (R Z7672 u85 85) u125 125),Z3333,Z3333⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4779,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R u116 Z1854 116),Z6317,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2512 113),Z7099,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3866,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u96 Z1229 96),Z5147,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2045 48),(R Z6708 u125 125),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2946,(R Z7460 u125 125),Z2946,Z2946⟩⟩,⟨⟨Z400,Z4230,Z400,Z400⟩,⟨Z1476,Z5561,Z1476,Z1476⟩,⟨(R u48 Z2247 48),(R Z6832 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7576 u85 85),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z693 u10 10),Z4558,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u32 Z1637 32),Z5870,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2389 112),(R Z6979 u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3386,(R Z7710 u89 89),Z3386,Z3386⟩⟩,⟨⟨(R Z1014 u52 52),Z4875,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1901,(R Z6358 u89 89),Z1901,Z1901⟩,⟨(R u113 Z2617 113),(R Z7121 u89 89),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3701,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1095,Z4924,Z1095,Z1095⟩,⟨(R u118 Z1966 118),(R Z6459 u85 85),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2776 118),Z7168,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z293,Z3978,Z293,Z293⟩,⟨Z1314,Z5250,Z1314,Z1314⟩,⟨(R (R Z2109 u33 33) u57 57),Z6744,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨(R Z2998 u114 114),Z7494,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u75 Z557 75),Z4346,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1530 32),Z5692,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2300,Z6886,Z2300,Z2300⟩,⟨Z3256,Z7616,Z3256,Z3256⟩⟩,⟨⟨Z765,Z4686,Z765,Z765⟩,⟨(R u98 Z1749 98),Z6072,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2435 112),Z7019,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3460,Z7792,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z165,Z3760,Z165,Z165⟩,⟨Z1161,Z5055,Z1161,Z1161⟩,⟨Z2006,(R (R Z6492 u85 85) u125 125),Z2006,Z2006⟩,⟨Z2821,(R Z7412 u89 89),Z2821,Z2821⟩⟩,⟨⟨Z330,Z4062,Z330,Z330⟩,⟨(R u75 Z1403 75),Z5309,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u74 Z2172 74),(R Z6794 u85 85),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3038,(R Z7518 u89 89),Z3038,Z3038⟩⟩,⟨⟨(R u74 Z606 74),Z4422,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1572,Z5746,Z1572,Z1572⟩,⟨Z2332,Z6942,Z2332,Z2332⟩,⟨Z3317,(R Z7656 u85 85),Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4744,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1815 u67 67) u97 97),Z6160,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u112 Z2476 112),(R Z7083 u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3519,Z7828,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3832,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1200 u85 85),Z5100,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2025,Z6618,Z2025,Z2025⟩,⟨(R Z2865 u52 52),(R Z7435 u89 89),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z357,Z4158,Z357,Z357⟩,⟨(R u96 Z1444 96),Z5501,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2226,Z6816,Z2226,Z2226⟩,⟨(R u116 Z3086 116),Z7550,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z659,Z4502,Z659,Z659⟩,⟨(R u96 Z1604 96),Z5833,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2361 48),Z6962,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3341,(R Z7685 u85 85),Z3341,Z3341⟩⟩,⟨⟨Z941,Z4822,Z941,Z941⟩,⟨(R u98 Z1859 98),Z6324,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2519 113),Z7105,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3564⟩⟩,⟨⟨⟨Z261,Z3871,Z261,Z261⟩,⟨(R u96 Z1238 96),Z5183,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2058 112),(R Z6720 u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2962,Z7466,Z2962,Z2962⟩⟩,⟨⟨Z405,Z4262,Z405,Z405⟩,⟨Z1483,Z5580,Z1483,Z1483⟩,⟨(R u48 Z2254 48),(R (R Z6838 u89 89) u125 125),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3180 u54 54),(R Z7581 u89 89),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R u74 Z702 74),Z4602,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1643 96),Z5956,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2403 48),(R Z6984 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3395,(R (R Z7717 u89 89) u125 125),Z3395,Z3395⟩⟩,⟨⟨(R u116 Z1022 116),Z4902,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1920 u97 97),Z6388,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u116 Z2673 116),(R (R Z7127 u89 89) u125 125),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3663,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1029,Z4910,Z1029,Z1029⟩,⟨(R Z1946 u34 34),(R Z6402 u85 85),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u116 (R Z2678 u114 114) 116),Z7143,(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩⟩,⟨⟨Z269,Z3876,Z269,Z269⟩,⟨(R u96 Z1247 96),Z5191,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2070 112),Z6728,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2973,(R Z7473 u125 125),Z2973,Z2973⟩⟩,⟨⟨(R u74 Z498 74),Z4282,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5607,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2269 112),Z6856,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3207 u125 125),Z7597,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R u74 Z715 74),Z4634,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1648 96),Z5996,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2408 48),(R (R Z6991 u89 89) u125 125),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3434,(R (R Z7732 u89 89) u125 125),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z149,Z3710,Z149,Z149⟩,⟨Z1133,Z4932,Z1133,Z1133⟩,⟨Z1978,(R Z6465 u85 85),Z1978,Z1978⟩,⟨(R u118 (R Z2785 u114 114) 118),Z7398,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨Z300,Z4002,Z300,Z300⟩,⟨(R u74 Z1350 74),Z5265,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R Z2135 u73 73) u97 97),Z6780,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3018,(R (R Z7501 u85 85) u89 89),Z3018,Z3018⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4374,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1535 32),Z5712,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2306,Z6892,Z2306,Z2306⟩,⟨(R Z3261 u125 125),Z7630,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z770,Z4706,Z770,Z770⟩,⟨Z1765,(R Z6100 u125 125),Z1765,Z1765⟩,⟨(R u48 Z2458 48),Z7069,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3467,Z7799,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z186,Z3820,Z186,Z186⟩,⟨Z1180,Z5062,Z1180,Z1180⟩,⟨Z2014,(R Z6524 u89 89),Z2014,Z2014⟩,⟨Z2832,Z7420,Z2832,Z2832⟩⟩,⟨⟨Z341,Z4082,Z341,Z341⟩,⟨(R u32 Z1414 32),Z5372,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u98 (R u74 Z2180 74) 98),Z6802,(R u98 (R u74 Z2180 74) 98),(R u98 (R u74 Z2180 74) 98)⟩,⟨Z3048,Z7535,Z3048,Z3048⟩⟩,⟨⟨Z634,Z4446,Z634,Z634⟩,⟨(R u32 Z1577 32),Z5752,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2344 u125 125),(R Z6947 u85 85),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3323,(R Z7663 u85 85),Z3323,Z3323⟩⟩,⟨⟨(R u50 Z898 50),Z4760,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u98 Z1845 98),Z6298,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u112 Z2481 112),Z7091,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3528,Z7849,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3857,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1210 32),Z5122,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2030,(R Z6628 u125 125),Z2030,Z2030⟩,⟨(R u116 Z2873 116),(R Z7442 u89 89),(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨Z378,Z4198,Z378,Z378⟩,⟨(R u96 Z1452 96),Z5534,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u75 Z2231 75),(R Z6822 u85 85),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3101,(R Z7566 u125 125),Z3101,Z3101⟩⟩,⟨⟨(R Z669 u73 73),Z4526,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1627 32),Z5853,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2376 112),Z6969,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3359,(R Z7701 u89 89),Z3359,Z3359⟩⟩,⟨⟨Z984,Z4851,Z984,Z984⟩,⟨Z1873,(R Z6345 u125 125),Z1873,Z1873⟩,⟨(R u116 (R u113 Z2604 113) 116),(R Z7111 u85 85),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3670,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1036,Z4915,Z1036,Z1036⟩,⟨(R u118 Z1953 118),Z6420,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u113 Z2719 113),Z7149,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z276,Z3881,Z276,Z276⟩,⟨(R (R Z1276 u17 17) u57 57),Z5217,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R u112 Z2076 112),Z6734,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2985,Z7486,Z2985,Z2985⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4302,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),Z5651,(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,⟨(R u112 Z2279 112),Z6865,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3226,(R Z7604 u125 125),Z3226,Z3226⟩⟩,⟨⟨(R Z747 u11 11),Z4654,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1652 96),Z6022,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2428 112),(R Z7008 u125 125),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3446,Z7774,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z158,Z3719,Z158,Z158⟩,⟨(R u118 Z1140 118),Z4936,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1990,(R Z6482 u85 85),Z1990,Z1990⟩,⟨Z2796,Z7403,Z2796,Z2796⟩⟩,⟨⟨Z320,Z4018,Z320,Z320⟩,⟨Z1360,Z5288,Z1360,Z1360⟩,⟨(R (R Z2162 u10 10) u34 34),Z6785,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨Z3026,(R Z7508 u85 85),Z3026,Z3026⟩⟩,⟨⟨(R Z590 u11 11),Z4394,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1549 96),Z5727,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2313,(R Z6900 u125 125),Z2313,Z2313⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7636 u85 85) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4726,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1788 u33 33) u51 51),Z6120,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u48 Z2467 48),Z7074,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3501,Z7812,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3825,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1193,Z5070,Z1193,Z1193⟩,⟨Z2018,Z6572,Z2018,Z2018⟩,⟨Z2836,(R Z7425 u85 85),Z2836,Z2836⟩⟩,⟨⟨(R Z348 u67 67),Z4098,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1424 32),Z5427,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2200,(R Z6806 u85 85),Z2200,Z2200⟩,⟨Z3052,Z7539,Z3052,Z3052⟩⟩,⟨⟨Z644,Z4462,Z644,Z644⟩,⟨(R u32 Z1581 32),Z5801,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2348,Z6952,Z2348,Z2348⟩,⟨Z3327,(R Z7669 u85 85),Z3327,Z3327⟩⟩,⟨⟨(R Z904 u17 17),Z4773,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u116 Z1850 116),(R Z6306 u89 89),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2485 112),(R Z7095 u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3861,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1218 32),Z5144,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2039 48),Z6696,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2927 113),Z7457,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z386,Z4214,Z386,Z386⟩,⟨Z1466,Z5540,Z1466,Z1466⟩,⟨Z2236,(R (R Z6828 u85 85) u125 125),Z2236,Z2236⟩,⟨Z3121,(R Z7571 u85 85),Z3121,Z3121⟩⟩,⟨⟨Z680,Z4542,Z680,Z680⟩,⟨(R u32 Z1632 32),Z5865,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2386 112),(R Z6974 u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3382,(R Z7705 u89 89),Z3382,Z3382⟩⟩,⟨⟨Z989,Z4857,Z989,Z989⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6353 u85 85),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2614 113),(R (R Z7117 u85 85) u125 125),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3680,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1065 u17 17) u53 53),Z4921,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R u118 Z1958 118),(R (R Z6449 u85 85) u89 89),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 Z2770 118),Z7156,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z287,Z3885,Z287,Z287⟩,⟨Z1307,Z5234,Z1307,Z1307⟩,⟨(R (R Z2104 u33 33) u57 57),Z6739,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R Z2994 u114 114),(R Z7490 u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R u75 Z544 75),Z4322,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1521 32),Z5662,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2286 112),Z6879,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3236,(R Z7611 u125 125),Z3236,Z3236⟩⟩,⟨⟨(R u75 Z762 75),Z4674,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u96 Z1656 96),(R Z6053 u85 85),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2432 112),Z7014,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3454,Z7780,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z162,Z3756,Z162,Z162⟩,⟨Z1155,Z5010,Z1155,Z1155⟩,⟨Z2001,(R (R Z6489 u85 85) u125 125),Z2001,Z2001⟩,⟨(R (R Z2810 u51 51) u53 53),Z7409,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z326,Z4050,Z326,Z326⟩,⟨(R Z1385 u11 11),Z5304,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u74 Z2169 74),Z6791,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3032,(R Z7513 u89 89),Z3032,Z3032⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4410,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u96 Z1559 96),Z5743,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2319,(R Z6935 u89 89),Z2319,Z2319⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7642 u85 85) u89 89) u125 125),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4736,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1812 u97 97),Z6137,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2473 112),Z7080,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3510,(R Z7816 u125 125),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3829,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1197 u85 85),Z5083,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2022,Z6604,Z2022,Z2022⟩,⟨Z2840,(R Z7431 u85 85),Z2840,Z2840⟩⟩,⟨⟨Z353,Z4118,Z353,Z353⟩,⟨(R u32 Z1431 32),Z5459,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u75 Z2219 75),Z6811,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R Z3078 u52 52),(R Z7545 u125 125),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z652,Z4482,Z652,Z652⟩,⟨(R u96 Z1601 96),Z5816,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2352 48),(R Z6958 u125 125),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3335,(R Z7682 u85 85),Z3335,Z3335⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4782,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R u116 (R u98 Z1856 98) 116),Z6318,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u113 Z2514 113),Z7100,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3559⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3868,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u96 Z1232 96),Z5160,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2047 48),Z6713,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u50 Z2957 50),Z7461,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z401,Z4234,Z401,Z401⟩,⟨Z1477,Z5564,Z1477,Z1477⟩,⟨(R u48 Z2248 48),(R Z6835 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3158,(R (R Z7577 u85 85) u125 125),Z3158,Z3158⟩⟩,⟨⟨(R Z694 u10 10),Z4570,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1638 32),Z5871,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2390 112),(R Z6980 u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3388,(R (R Z7711 u89 89) u125 125),Z3388,Z3388⟩⟩,⟨⟨(R Z1015 u52 52),Z4877,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1906,Z6368,Z1906,Z1906⟩,⟨(R u116 Z2664 116),(R Z7124 u89 89),(R u116 Z2664 116),(R u116 Z2664 116)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3703,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1100,Z4926,Z1100,Z1100⟩,⟨(R u118 (R u98 Z1967 98) 118),(R Z6460 u85 85),(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨(R u118 Z2780 118),(R Z7169 u125 125),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R Z295 u66 66),Z3982,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1316,Z5259,Z1316,Z1316⟩,⟨Z2110,Z6745,Z2110,Z2110⟩,⟨Z2999,Z7497,Z2999,Z2999⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4350,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u32 Z1531 32),Z5701,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2301,Z6887,Z2301,Z2301⟩,⟨Z3257,(R Z7617 u125 125),Z3257,Z3257⟩⟩,⟨⟨Z766,Z4690,Z766,Z766⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z6088,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2436 112),(R Z7021 u125 125),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3462,(R Z7793 u125 125),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z166,Z3761,Z166,Z166⟩,⟨Z1164,Z5056,Z1164,Z1164⟩,⟨Z2007,(R Z6501 u89 89),Z2007,Z2007⟩,⟨Z2822,Z7414,Z2822,Z2822⟩⟩,⟨⟨Z334,Z4066,Z334,Z334⟩,⟨(R u75 Z1405 75),Z5311,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u98 Z2176 98),(R Z6795 u89 89),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3041,(R Z7520 u89 89),Z3041,Z3041⟩⟩,⟨⟨Z618,Z4426,Z618,Z618⟩,⟨(R u32 Z1573 32),Z5748,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2334,Z6943,Z2334,Z2334⟩,⟨Z3319,(R Z7657 u85 85),Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4746,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1817 u67 67) u97 97),Z6164,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u112 Z2477 112),(R Z7084 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3521,(R Z7829 u125 125),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3852,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1201,Z5104,Z1201,Z1201⟩,⟨Z2026,Z6620,Z2026,Z2026⟩,⟨(R (R Z2866 u52 52) u54 54),(R Z7436 u89 89),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨Z359,Z4170,Z359,Z359⟩,⟨(R u96 Z1445 96),Z5505,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2227,(R Z6817 u125 125),Z2227,Z2227⟩,⟨(R u116 Z3087 116),(R Z7551 u125 125),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z664,Z4510,Z664,Z664⟩,⟨(R u96 Z1605 96),Z5836,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2362 48),Z6963,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3351,(R (R Z7686 u85 85) u125 125),Z3351,Z3351⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z4825,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u116 (R u98 Z1860 98) 116),Z6334,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u114 114),(R Z7106 u125 125),(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R u113 (R Z2521 u97 97) 113) u114 114)⟩,Z3566⟩⟩,⟨⟨⟨Z262,Z3872,Z262,Z262⟩,⟨(R u96 Z1241 96),Z5184,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2061 112),Z6722,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u50 Z2963 50),(R Z7467 u125 125),(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨(R u1 Z423 1),Z4266,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1484,Z5585,Z1484,Z1484⟩,⟨(R u48 Z2255 48),Z6848,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3181,(R Z7584 u89 89),Z3181,Z3181⟩⟩,⟨⟨(R u74 Z703 74),Z4606,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1644 96),Z5970,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2404 48),(R Z6985 u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3397,(R Z7727 u89 89),Z3397,Z3397⟩⟩,⟨⟨(R u116 Z1024 116),Z4903,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R Z1922 u97 97),Z6392,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u116 Z2674 116),Z7137,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3647⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34600 ok34600)
