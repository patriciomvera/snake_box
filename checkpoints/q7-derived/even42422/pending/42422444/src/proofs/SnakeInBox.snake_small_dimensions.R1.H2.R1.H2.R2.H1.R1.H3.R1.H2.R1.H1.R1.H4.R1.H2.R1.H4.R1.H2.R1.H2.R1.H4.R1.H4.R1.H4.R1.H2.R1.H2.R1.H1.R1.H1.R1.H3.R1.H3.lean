import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s16798 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 7453376399873705295892) (lf 1106053) (lf 1106053)) (lf 1491124) (lf 8120901657) (lf 3260741)) (node (node (lf 7527046286980976582788) (lf 882796790993436698) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 8523341883) (lf 1925315) (lf 963880284506996808)) (node (node (lf 85837127663781805736230924) (lf 129753513033766) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 128106595131529) (lf 1153054011328954544) (lf 7895963155152276619294)) (node (lf 8560081976655523119240) (lf 5436465225) (lf 9445872513900345131196) (lf 747674506507796492))) (node (node (node (lf 13221798021) (lf 765702099425329174) (lf 13221798021) (lf 13221798021)) (lf 9002857885867424645268) (lf 138003542139091) (lf 3473761)) (node (node (lf 7600842271574514024582) (lf 1044943972181000218) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 1564857) (lf 974919) (lf 7600743184681767469072)) (node (node (lf 1319071) (lf 135253084520516) (lf 1319071) (lf 1319071)) (lf 8634058124478226456770) (lf 1135041811574325428) (lf 7896107283534492270646)) (node (lf 59926403964941) (lf 50033618231379) (lf 2105597) (lf 8707745985290935238668))) (node (node (node (lf 6198790635083801870468) (lf 882798990016725014) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12416622761) (lf 16980353243) (lf 3252619)) (node (node (lf 221207) (lf 1108015258624950298) (lf 221207) (lf 221207)) (lf 8412670172896167502018) (lf 1117024664621220008) (lf 7822239221555506102288)) (node (node (lf 1026919682362613892) (lf 135254024044626) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 130306960629963) (lf 136905775456441) (lf 14094180434)) (node (lf 8707709974640019669132) (lf 119311307530389) (lf 3440913) (lf 81373390077966))) (node (node (node (lf 42334217707533) (lf 1108000964973576214) (lf 42334217707533) (lf 42334217707533)) (lf 4094124077) (lf 14967038159) (lf 963877532842246168)) (node (node (lf 30238650343447) (lf 7748542328248197529636) (lf 30238650343447) (lf 30238650343447)) (lf 44535120453701) (lf 9298240007368016167116) (lf 6346391615862070296604)) (node (lf 57727112241161) (lf 1695823) (lf 140204578660539) (lf 8560027915313891016712)) (node (lf 3288719377) (lf 119311441748167) (lf 3162411) (lf 1107966880112623636)))) (node (node (node (node (lf 1597575) (lf 127553281785876) (lf 1597575) (lf 1597575)) (lf 64325524299813) (lf 14564384921) (lf 3211591)) (node (node (lf 43433863553039) (lf 1107976775717404698) (lf 43433863553039) (lf 43433863553039)) (lf 12819325111) (lf 15638241477) (lf 963882483530252364)) (node (node (lf 846764701413179532) (lf 137450094542886) (lf 846764701413179532) (lf 846764701413179532)) (lf 7969930299079227113608) (lf 1675407239156768820) (lf 7379517371482252951582)) (node (lf 1400875) (lf 7583965201) (lf 14093889002893577273406) (lf 1107962482066145292))) (node (node (node (lf 13355786375) (lf 1107975676205760534) (lf 13355786375) (lf 13355786375)) (lf 16577405111) (lf 9224371956933029675210) (lf 3309933)) (node (node (lf 82209907429036952849072136) (lf 945866977925742618) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1515697) (lf 66528037642313) (lf 7379400270195359711248)) (node (node (lf 1351717) (lf 127556637229126) (lf 1351717) (lf 1351717)) (lf 8634058124478159274122) (lf 140204444672215) (lf 1318934)) (node (lf 95119232770189) (lf 119860996235458) (lf 3350935) (lf 108861046964236))) (node (node (node (lf 7379454317793767399558) (lf 891820483057057814) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 16711622825) (lf 14832803997) (lf 3219847)) (node (node (lf 1946361877) (lf 1108019656671526938) (lf 1946361877) (lf 1946361877)) (lf 8412670172895966150788) (lf 16846250187) (lf 7822347307946563190800)) (node (node (lf 1324087980348211239) (lf 135256305746036) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 114912724033677) (lf 9445854497302006923448) (lf 630578716099051528)) (node (lf 11142112670088899641358) (lf 134704470319301) (lf 3473693) (lf 91268994875406))) (node (node (node (lf 1207006484530167821) (lf 1108013059601661974) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 12685107381) (lf 14966972575) (lf 878301993364799516)) (node (node (lf 84628054252200188107210760) (lf 129753378816036) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 57729259970569) (lf 9298226494919463764140) (lf 6862963500321660567580)) (node (lf 101716168335525) (lf 114912858267791) (lf 1144052860663316666) (lf 91268592222216)) (node (lf 11879702701) (lf 135804653068499) (lf 3359023) (lf 1044916484389945364)))) (node (node (node (node (lf 10000343173) (lf 107756703137814) (lf 10000343173) (lf 10000343173)) (lf 16443187381) (lf 16711885001) (lf 3342667)) (node (node (lf 113809185431691) (lf 1044928579017981978) (lf 113809185431691) (lf 113809185431691)) (lf 12819292335) (lf 15906676901) (lf 1135023667417153620)) (node (node (lf 86441664369572614550798358) (lf 8707809052178392956970) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8560262142083443753096) (lf 136905641074869) (lf 9298086841542593069086)) (node (lf 102816082665643) (lf 14027448465) (lf 1153061709118619838) (lf 7305658327697637818380))) (node (node (node (lf 891803995215036551) (lf 891803990382395414) (lf 891803995215036551) (lf 891803995215036551)) (lf 1107989974287311014) (lf 1126020867820241098) (lf 3441009)) (node (node (lf 114908697043081) (lf 14093533210) (lf 114908697043081) (lf 114908697043081)) (lf 1663171) (lf 128108474212521) (lf 9371648630159615164432)) (node (node (lf 160532187676709) (lf 8707809069770579001418) (lf 160532187676709) (lf 160532187676709)) (lf 59928551710733) (lf 139654621749462) (lf 1056794)) (node (lf 103915460010125) (lf 46734814781461) (lf 3547567) (lf 8560235083095773691916))) (node (node (node (lf 13624254603) (lf 945864778902454294) (lf 13624254603) (lf 13624254603)) (lf 11585104751533025091610) (lf 6376087631) (lf 3383707)) (node (node (lf 5704687637) (lf 91270471270436) (lf 5704687637) (lf 5704687637)) (lf 1468220762757857351) (lf 1941613) (lf 6715317487938654404632)) (node (lf 819750800968704134) (lf 130305886822541) (lf 140204713140459) (lf 945830694041600008)) (node (lf 105015105904807) (lf 121510330671253) (lf 3522847) (lf 115458251046926))) (node (node (node (lf 95117487743109) (lf 16509747222) (lf 95117487743109) (lf 95117487743109)) (lf 12685058221) (lf 1827033) (lf 1080971123422527516)) (node (node (lf 7969822190145161560200) (lf 8560181054193896308774) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 110514274869385) (lf 13577380161131920359472) (lf 9150359765465805717532)) (node (lf 128104984289447) (lf 122609439662223) (lf 68727732084845) (lf 135249057988616)) (node (lf 11879686313) (lf 1108007568621101266) (lf 3359035) (lf 7305658332095684329492)))) (node (node (node (node (lf 11074117765) (lf 129749620047894) (lf 11074117765) (lf 11074117765)) (lf 12148056213) (lf 50033349713947) (lf 3359067)) (node (node (lf 7600770206283894702214) (lf 1062957271447273498) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 17114325167) (lf 9003074085041038983332) (lf 5756068777307456864272)) (node (node (lf 270367) (lf 108864805060676) (lf 270367) (lf 270367)) (lf 181425459019851) (lf 1135043461982748884) (lf 9371756731943835041836)) (node (lf 1053944579064422538) (lf 16174948553) (lf 1056893) (lf 7748398199865981878284))) (node (node (node (lf 92918464454791) (lf 1062940778772611094) (lf 92918464454791) (lf 92918464454791)) (lf 12416639157) (lf 6241820701) (lf 3539313)) (node (node (lf 7674638256168252833928) (lf 1099005860212703258) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 178125984563269) (lf 1117024664621449416) (lf 6862963493724590800912)) (node (node (lf 99517413499013) (lf 135253487173706) (lf 99517413499013) (lf 99517413499013)) (lf 114912724082829) (lf 2039929) (lf 13154656324)) (node (lf 6936768500368374268044) (lf 102762974726248130400632852) (lf 3260685) (lf 127552744914956))) (node (node (node (lf 909820592747806859) (lf 13556596758) (lf 909820592747806859) (lf 909820592747806859)) (lf 16845889723) (lf 14967070935) (lf 900827137522073616)) (node (node (lf 954848893111279748) (lf 8560172045895129923620) (lf 954848893111279748) (lf 954848893111279748)) (lf 927851487757353094) (lf 1639371844329504812) (lf 7600770210677578252312)) (node (lf 100067236438150) (lf 8707800064226900869260) (lf 139105067163835) (lf 9127018504)) (node (lf 855780697969082534) (lf 9003002018649834291348) (lf 3309861) (lf 909808493555531796))) (node (node (node (lf 6346382602072256233604) (lf 891802890870751258) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 16980091053) (lf 1777873) (lf 963877534318641198)) (node (node (lf 6107389979) (lf 8560235097389424853030) (lf 6107389979) (lf 6107389979)) (lf 119310502125705) (lf 132507057660081) (lf 8855355975473992138780)) (node (lf 97318121808009) (lf 999913480378728590) (lf 139105067245789) (lf 1044912086343401484)) (node (lf 16174686377) (lf 5973401685) (lf 3547567) (lf 9002776801278559600660))))) (node (node (node (node (node (lf 1138821) (lf 108861583835156) (lf 1138821) (lf 1138821)) (lf 1523892) (lf 14564384981) (lf 3293509)) (node (node (lf 1171471) (lf 891803990382395418) (lf 1171471) (lf 1171471)) (lf 4228243487) (lf 15705342146) (lf 981894683016511560)) (node (node (lf 103914386137229) (lf 9224434977634488516646) (lf 103914386137229) (lf 103914386137229)) (lf 128107132035209) (lf 2007157) (lf 7527046288075924013086)) (node (lf 8560118005452542083208) (lf 7583965263) (lf 9445872513900345000124) (lf 1044912086343434252))) (node (node (node (lf 7231862348606289805445) (lf 945846087204503574) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1499191) (lf 122610245066955) (lf 3514795)) (node (node (lf 1187857) (lf 1062958370958917658) (lf 1187857) (lf 1187857)) (lf 1564849) (lf 974887) (lf 7822104113566684741648)) (node (node (lf 1319069) (lf 111063962566726) (lf 1319069) (lf 1319069)) (lf 8043708269824413548682) (lf 2023543) (lf 8855355991966666555450)) (node (lf 59926403915789) (lf 120410953392339) (lf 2105593) (lf 7453376395475658784780))) (node (node (node (lf 7379382255801213173892) (lf 945849385739436054) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12416622745) (lf 14832853149) (lf 3424633)) (node (node (lf 679959) (lf 16375513114) (lf 679959) (lf 679959)) (lf 7822338331541218279556) (lf 16846266603) (lf 7527109330774125920272)) (node (node (lf 1026919682631049348) (lf 129757942218856) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 121509793849485) (lf 136905641238745) (lf 17248698450)) (node (lf 8707709976289488437388) (lf 121510330785989) (lf 3490065) (lf 9529638926))) (node (node (node (lf 42334217805837) (lf 1062977062656868374) (lf 42334217805837) (lf 42334217805837)) (lf 4094124061) (lf 17114587351) (lf 981891931351760920)) (node (node (lf 47830836387863) (lf 8707809048879858073636) (lf 47830836387863) (lf 47830836387863)) (lf 48933166964805) (lf 9298240007368016167084) (lf 6715326497336932417564)) (node (lf 57727112224777) (lf 43435743043599) (lf 138004481663163) (lf 7231871349203642138632)) (node (lf 7583703087) (lf 135804250415315) (lf 3244331) (lf 882786895388688404)))) (node (node (node (node (lf 1597579) (lf 9076843000750429503508) (lf 1597579) (lf 1597579)) (lf 64324987297813) (lf 14564368585) (lf 3162443)) (node (node (lf 43433863667727) (lf 882798990016725018) (lf 43433863667727) (lf 43433863667727)) (lf 12819325103) (lf 15638241445) (lf 954876383787122766)) (node (node (lf 990879889489035404) (lf 7748515309948968140842) (lf 990879889489035404) (lf 990879889489035404)) (lf 8560226109437932765320) (lf 1675405039931916340) (lf 7896107270340352737310)) (node (lf 163830319906859) (lf 14027448525) (lf 14093889002893308837950) (lf 7305649320498383061004))) (node (node (node (lf 11208351879) (lf 1125990074983677974) (lf 11208351879) (lf 11208351879)) (lf 12819292327) (lf 999920078253867210) (lf 3342701)) (node (node (lf 79724190736521) (lf 13556596762) (lf 79724190736521) (lf 79724190736521)) (lf 9445588753034933305504) (lf 62129453998121) (lf 7526974222785304559632)) (node (node (lf 1315079681447624741) (lf 129755660517446) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 1679437) (lf 140204444672183) (lf 2105366)) (node (lf 97318390243469) (lf 119861130453186) (lf 3449251) (lf 9002902897670079692812))) (node (node (node (lf 7379454317793767399556) (lf 945863679390810134) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 16711622809) (lf 14832738461) (lf 3244411)) (node (node (lf 5704458261) (lf 7231871364596804927524) (lf 5704458261) (lf 5704458261)) (lf 1630279) (lf 16846250155) (lf 9371900831738748370960)) (node (lf 100617059377319) (lf 130306155323533) (lf 9445854496202495295672) (lf 630578716367486984)) (node (lf 97318524510375) (lf 117112149942421) (lf 3490077) (lf 8560181040999756775438))) (node (node (node (lf 95117487743115) (lf 15838576662) (lf 95117487743115) (lf 95117487743115)) (lf 12685107373) (lf 17114587295) (lf 900827138327379996)) (node (node (lf 828750302635262088) (lf 93469628776486) (lf 828750302635262088) (lf 828750302635262088)) (lf 114912455614661) (lf 9298240007367613317292) (lf 7379472334386467536924)) (node (lf 92919941079177) (lf 122609439695047) (lf 1135045110511911098) (lf 8560172030501967134728)) (node (lf 11879702697) (lf 135804116164807) (lf 3359031) (lf 1062930883167862804)))) (node (node (node (node (lf 11074084997) (lf 108856348983318) (lf 11074084997) (lf 11074084997)) (lf 12685058213) (lf 14564270233) (lf 3391829)) (node (node (lf 113809185431687) (lf 11408850970) (lf 113809185431687) (lf 113809185431687)) (lf 12819292319) (lf 16443547845) (lf 1135024766928781398)) (node (node (lf 86441664369572614550765582) (lf 115460130095146) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 1663051) (lf 139104664461525) (lf 7896161313535881281566)) (node (lf 837765199746654346) (lf 14027432137) (lf 1153061709118423230) (lf 91268860657676))) (node (node (node (lf 40133852274697) (lf 909818389160312854) (lf 40133852274697) (lf 40133852274697)) (lf 3825639465) (lf 6241869909) (lf 3457393)) (node (node (lf 7674566190327676371080) (lf 1108000964973576218) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1728707) (lf 136905372803273) (lf 6346391609265000529936)) (node (node (lf 99517413531813) (lf 115462277578826) (lf 99517413531813) (lf 99517413531813)) (lf 59928551661581) (lf 139654621749430) (lf 2105370)) (node (lf 130304812884133) (lf 64327403610181) (lf 3178765) (lf 8707809035685718540300))) (node (node (node (lf 11476787339) (lf 1044943972181000214) (lf 11476787339) (lf 11476787339)) (lf 12685107371) (lf 6376054863) (lf 3473791)) (node (node (lf 46731190542357) (lf 7305676355290286866468) (lf 46731190542357) (lf 46731190542357)) (lf 118211393167559) (lf 68727060930605) (lf 7895909108658213191704)) (node (lf 100067236446375) (lf 130306960629901) (lf 140204713140443) (lf 738665108095582216)) (node (lf 96218744414351) (lf 134704470204565) (lf 3178789) (lf 9076842997451894620174))) (node (node (node (lf 112709673787525) (lf 16778215446) (lf 112709673787525) (lf 112709673787525)) (lf 12685058205) (lf 1827025) (lf 963877533244899358)) (node (node (lf 2080612379) (lf 8707755006783841157158) (lf 2080612379) (lf 2080612379)) (lf 128107132035271) (lf 111225898279994892218925104) (lf 9371720694350722990108)) (node (lf 101716168335497) (lf 999913480378728646) (lf 68727329366077) (lf 8707529812508821061644)) (node (lf 11879686289) (lf 1108004270019068102) (lf 3350935) (lf 91269397528596)))) (node (node (node (node (lf 13221601413) (lf 213014) (lf 13221601413) (lf 13221601413)) (lf 16443154597) (lf 67626072629275) (lf 3318163)) (node (node (lf 7600842263877932630150) (lf 13153894426) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 17114325151) (lf 974953) (lf 5829855753602429288464)) (node (node (lf 270365) (lf 8707809066472044118084) (lf 270365) (lf 270365)) (lf 120410416455883) (lf 1135043461982748852) (lf 7527109346167288709164)) (node (lf 1417261) (lf 14027399313) (lf 1056889) (lf 7305793435686459179020))) (node (node (node (lf 92918464454789) (lf 11140382742) (lf 92918464454789) (lf 92918464454789)) (lf 12416639145) (lf 8389369885) (lf 3195253)) (node (node (lf 188437) (lf 1108013059601661978) (lf 188437) (lf 188437)) (lf 178126521434181) (lf 1117024664621449384) (lf 7379472327789397770256)) (node (node (lf 810742502202318980) (lf 127557442535506) (lf 810742502202318980) (lf 810742502202318980)) (lf 121509793849541) (lf 113643749955258445950943320) (lf 17248583748)) (node (lf 8707709976289488486564) (lf 102762974726248130400518164) (lf 3293453) (lf 129751768203276))) (node (node (node (lf 1155085) (lf 1107996566926999574) (lf 1155085) (lf 1155085)) (lf 138001528610987) (lf 14967070927) (lf 1135014318145765392)) (node (node (lf 954862087519273109) (lf 107763145932836) (lf 954862087519273109) (lf 954862087519273109)) (lf 963880284776317062) (lf 1639378441399271468) (lf 6715371531134182948888)) (node (lf 1384489) (lf 8707854109071898132620) (lf 139105067032763) (lf 1098953083653931016)) (node (lf 855780697969082510) (lf 1761367) (lf 3326245) (lf 1044916484389912596))) (node (node (node (lf 7526974222789667537028) (lf 11006148634) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 16980091037) (lf 9445732885817342951584) (lf 963877534855512118)) (node (node (lf 15944730714125) (lf 115459861659686) (lf 15944730714125) (lf 15944730714125)) (lf 128106595147913) (lf 132506789224625) (lf 9371864809538799108124)) (node (lf 128104984289445) (lf 999913480378695822) (lf 139104664527037) (lf 1062926485121318924)) (node (lf 16174686353) (lf 8120901719) (lf 3178821) (lf 7748515297854340235284))))) (node (node (node (node (node (lf 1597573) (lf 8707809040083765051412) (lf 1597573) (lf 1597573)) (lf 1523894) (lf 14564384969) (lf 3342661)) (node (node (lf 25840603766799) (lf 1044926379994693658) (lf 25840603766799) (lf 25840603766799)) (lf 8523341871) (lf 15906709733) (lf 1080973874818842696)) (node (node (lf 121506572181645) (lf 134151559610406) (lf 121506572181645) (lf 121506572181645)) (lf 128107668906121) (lf 68727329169461) (lf 6862972508620426952734)) (node (lf 8560118009301034123400) (lf 5436448841) (lf 9445872513899808129212) (lf 1062926485121351692))) (node (node (node (lf 9597689991) (lf 1044925280483049494) (lf 9597689991) (lf 9597689991)) (lf 11437512784544503480342) (lf 138003676356819) (lf 3178861)) (node (node (lf 9346855575561) (lf 13288128538) (lf 9346855575561) (lf 9346855575561)) (lf 1548473) (lf 581671) (lf 6346382602065745772560)) (node (node (lf 1319065) (lf 8560235114981610897478) (lf 1319065) (lf 1319065)) (lf 8634004080183119200394) (lf 8523817079) (lf 9298077849736501100602)) (node (lf 97318390292645) (lf 981902380739748034) (lf 2105585) (lf 7748524300655548481548))) (node (node (node (lf 7379454313395251101828) (lf 11408850966) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16711622837) (lf 14832804045) (lf 3449251)) (node (node (lf 679963) (lf 16509747226) (lf 679963) (lf 679963)) (lf 8412634141899923931268) (lf 15906726091) (lf 7896125277042280857616)) (node (node (lf 1368103) (lf 134155988795496) (lf 1368103) (lf 1368103)) (lf 130305886871693) (lf 9445854497302812360920) (lf 15570575464)) (node (lf 1433647) (lf 134705007206611) (lf 3424537) (lf 738668406630465550))) (node (node (node (lf 1206988891270283277) (lf 15570108438) (lf 1206988891270283277) (lf 1206988891270283277)) (lf 8389107771) (lf 14967038111) (lf 878288799225069596)) (node (node (lf 47832447000599) (lf 115459727441956) (lf 47832447000599) (lf 47832447000599)) (lf 57729259987013) (lf 8855504637150434525356) (lf 7526983236581629083676)) (node (lf 89464347790445215167578120) (lf 114912858300615) (lf 1144052860663447770) (lf 7305658325498614562824)) (node (lf 7583703081) (lf 135804250415303) (lf 3309867) (lf 891794094777647124)))) (node (node (node (node (lf 106661890015364) (lf 135249863294996) (lf 106661890015364) (lf 106661890015364)) (lf 12416622757) (lf 16711885013) (lf 3195211)) (node (node (lf 1216014782356914191) (lf 891806189405683738) (lf 1216014782356914191) (lf 1216014782356914191)) (lf 12819325087) (lf 16443613413) (lf 981897981551394894)) (node (node (lf 990895282853224596) (lf 8707755008982864412714) (lf 990895282853224596) (lf 990895282853224596)) (lf 8560262138234951729288) (lf 1675407238955171892) (lf 9298077834343338311710)) (node (lf 163831125213227) (lf 14027448521) (lf 140204578889951) (lf 7748371178268217606156))) (node (node (node (lf 13355835527) (lf 765703198936973334) (lf 13355835527) (lf 13355835527)) (lf 16577454263) (lf 1126021967399051474) (lf 3285391)) (node (node (lf 114908697059469) (lf 1044950569250865178) (lf 114908697059469) (lf 114908697059469)) (lf 1614019) (lf 132506789388489) (lf 8855139796094808195088)) (node (node (lf 160531650773029) (lf 135253218738246) (lf 160531650773029) (lf 160531650773029)) (lf 59928551710789) (lf 136905775308983) (lf 270362)) (node (lf 130304007577765) (lf 1744981) (lf 3482023) (lf 9076689873965052117004))) (node (node (node (lf 9597722763) (lf 13153894422) (lf 9597722763) (lf 9597722763)) (lf 1531963) (lf 16980353181) (lf 3416479)) (node (node (lf 3557007381) (lf 7305658340891777351716) (lf 3557007381) (lf 3557007381)) (lf 47834058006599) (lf 15772246187) (lf 5829873772398985314328)) (node (lf 100616656707719) (lf 130306960629957) (lf 2056315) (lf 7305541231908302716936)) (node (lf 97318524510351) (lf 134704470319253) (lf 3522845) (lf 108861181181966))) (node (node (node (lf 112709673787531) (lf 1099008059235991574) (lf 112709673787531) (lf 112709673787531)) (lf 12685107357) (lf 106390194915959185433296928) (lf 927848736091652124)) (node (node (lf 972878685320454292) (lf 8560172046994641551398) (lf 972878685320454292) (lf 972878685320454292)) (lf 119310502125765) (lf 1974385) (lf 7527046286976412385308)) (node (lf 128104447402149) (lf 113813078204559) (lf 1144052309766652090) (lf 115457848393736)) (node (lf 11879702673) (lf 9076798002144061571270) (lf 3277113) (lf 9932324884)))) (node (node (node (node (lf 13221568645) (lf 115454224056342) (lf 13221568645) (lf 13221568645)) (lf 12685058197) (lf 16711884953) (lf 3490133)) (node (node (lf 113811198713999) (lf 1098971775351734298) (lf 113811198713999) (lf 113811198713999)) (lf 17114325175) (lf 16443547813) (lf 1144031966183538774)) (node (node (lf 122058542678175) (lf 134151828045866) (lf 122058542678175) (lf 122058542678175)) (lf 181424653697099) (lf 139104664461493) (lf 7896026211044618059816)) (node (lf 1053937981860438154) (lf 16174948557) (lf 1153061708849987774) (lf 9224119711366920847372))) (node (node (node (lf 40134926016521) (lf 945847186716147734) (lf 40134926016521) (lf 40134926016521)) (lf 8120639513) (lf 6241820749) (lf 3482023)) (node (node (lf 7674638256168252850316) (lf 1062977062656868378) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1613893) (lf 132506789159081) (lf 7526983229984559317008)) (node (node (lf 125905692598437) (lf 127556905664586) (lf 125905692598437) (lf 125905692598437)) (lf 114912724082885) (lf 136356019486902) (lf 135247849332762)) (node (lf 130303739076749) (lf 64327672045637) (lf 3195149) (lf 115458116829196))) (node (node (node (lf 13624270987) (lf 13288128534) (lf 13624270987) (lf 13624270987)) (lf 16845873339) (lf 6376054815) (lf 3539327)) (node (node (lf 117110136316053) (lf 7748398213060121411620) (lf 117110136316053) (lf 117110136316053)) (lf 963883583378350274) (lf 62129722466349) (lf 6198817661073102192664)) (node (lf 95668787273862) (lf 8707854109071898132676) (lf 140204713140411) (lf 891787497707880456)) (node (lf 105015105904783) (lf 8117540287063797563540) (lf 3227941) (lf 81365605466132))) (node (node (node (lf 112711552868493) (lf 1126035154961088534) (lf 112711552868493) (lf 112711552868493)) (lf 16980091061) (lf 1810649) (lf 963877533915988008)) (node (node (lf 32437673631771) (lf 108862791794726) (lf 32437673631771) (lf 32437673631771)) (lf 114912455614601) (lf 132507057856721) (lf 7896026204447548293148)) (node (lf 128105521160359) (lf 8191291231262545068174) (lf 114852675792886373586534460) (lf 81373255860236)) (node (lf 16174686381) (lf 1108007568621101254) (lf 3375425) (lf 9224119715764967358484)))) (node (node (node (node (lf 11074183301) (lf 135247849275414) (lf 11074183301) (lf 11074183301)) (lf 16443154581) (lf 104576584825608357357961242) (lf 3375457)) (node (node (lf 7600842271574581174410) (lf 1107993268392067098) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 96718788214909369626001440) (lf 860231) (lf 6420151563962208682000)) (node (node (lf 270361) (lf 115461874925636) (lf 270361) (lf 270361)) (lf 129207314784459) (lf 1135043461982617780) (lf 9371864818334892130348)) (node (lf 24741897609229) (lf 16174948497) (lf 1056881) (lf 7748515293456293724172))) (node (node (node (lf 110510650499205) (lf 1107976775717404694) (lf 110510650499205) (lf 110510650499205)) (lf 12416639129) (lf 14832853205) (lf 3228021)) (node (node (lf 221205) (lf 15838576666) (lf 221205) (lf 221205)) (lf 178126521466949) (lf 1080992018976014504) (lf 9371720687753653223440)) (node (node (lf 1026919682631073957) (lf 9076843034835289964626) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 130305886871749) (lf 136905775554793) (lf 13288874054)) (node (lf 8707655931444491223180) (lf 119311307530437) (lf 3326221) (lf 9003074034455920082956))) (node (node (node (lf 24740957921293) (lf 1062964968028782614) (lf 24740957921293) (lf 24740957921293)) (lf 16845856939) (lf 17114587355) (lf 878288798956634136)) (node (node (lf 954862087250813060) (lf 8560181053094384680996) (lf 954862087250813060) (lf 954862087250813060)) (lf 963883583311200390) (lf 132507057873069) (lf 7895963151853741735960)) (node (lf 22542605918217) (lf 8707854107422429315212) (lf 140204578791643) (lf 7231862342004387381256)) (node (lf 1450033) (lf 65426781003847) (lf 3211559) (lf 1062930883167830036))) (node (node (node (lf 7527046280383705464964) (lf 1107975676205760538) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 4228341807) (lf 1925349) (lf 927851487487967304)) (node (node (lf 51129237069837) (lf 127554489745446) (lf 51129237069837) (lf 51129237069837)) (lf 128107132035269) (lf 1153054011597586640) (lf 7896161312436369653788)) (node (lf 128104447385737) (lf 999912930287337614) (lf 139104664395965) (lf 9395421196)) (node (lf 12550856885) (lf 5973385289) (lf 3195205) (lf 107762072190996))))) (node (node (node (node (node (lf 1138823) (lf 115458653700116) (lf 1138823) (lf 1138823)) (lf 1482805) (lf 16711885015) (lf 3162439)) (node (node (lf 43432789811215) (lf 11140382746) (lf 43432789811215) (lf 43432789811215)) (lf 8523341855) (lf 16443580645) (lf 1135017070347386952)) (node (node (lf 121508719730837) (lf 135251071254566) (lf 121508719730837) (lf 121508719730837)) (lf 8560262142083443769540) (lf 1675407239156768852) (lf 7822203200455068467230)) (node (lf 8560118009301034107016) (lf 7583965257) (lf 9445872510601273245884) (lf 9395453964))) (node (node (node (lf 11208302727) (lf 11006148630) (lf 11208302727) (lf 11208302727)) (lf 12416639143) (lf 138003407855819) (lf 3244397)) (node (node (lf 26939175837705) (lf 1107994367903711258) (lf 26939175837705) (lf 26939175837705)) (lf 1548465) (lf 1908841) (lf 6862891436130552741904)) (node (node (lf 1319057) (lf 115462009143366) (lf 1319057) (lf 1319057)) (lf 8634058123378647646346) (lf 8121147479) (lf 7896161328929044070458)) (node (lf 130304007577771) (lf 117661972979906) (lf 3252619) (lf 8707754992490189996044))) (node (node (node (lf 7379454317793297612932) (lf 1107978974740693014) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12416524441) (lf 16980353237) (lf 3187075)) (node (node (lf 1220629) (lf 16778215450) (lf 1220629) (lf 1220629)) (lf 8412670170696942895236) (lf 15906726059) (lf 9371864802941729341456)) (node (node (lf 30239724216359) (lf 135255500439656) (lf 30239724216359) (lf 30239724216359)) (lf 130306155323589) (lf 9445854497302812229816) (lf 17248878696)) (node (lf 25841409253391) (lf 121510330785941) (lf 3375389) (lf 9529671694))) (node (node (node (lf 1207006484530069517) (lf 1099005860212703254) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 8389107741) (lf 17114587343) (lf 878297595318222876)) (node (node (lf 47832447049751) (lf 9076743930354720194596) (lf 47832447049751) (lf 47832447049751)) (lf 40136939708425) (lf 9298240007368015970476) (lf 7895918118056491204636)) (node (lf 97318121824421) (lf 114912858300559) (lf 1144052860663447738) (lf 8560036922513145774088)) (node (lf 7583703057) (lf 122609976631495) (lf 3326251) (lf 945837291111399444)))) (node (node (node (node (lf 9463472261) (lf 91262015455254) (lf 9463472261) (lf 9463472261)) (lf 12416622741) (lf 14564368537) (lf 3293515)) (node (node (lf 96216999387275) (lf 945849385739436058) (lf 96216999387275) (lf 96216999387275)) (lf 17114325179) (lf 15906676933) (lf 963886881576763476)) (node (node (lf 990895282853224588) (lf 108863060230186) (lf 990895282853224588) (lf 990895282853224588)) (lf 8560262142083443769480) (lf 139104933028053) (lf 7822347315643144585246)) (node (lf 163831125229611) (lf 16174948559) (lf 140204578693311) (lf 90169349013516))) (node (node (node (lf 13356032135) (lf 882796790993436694) (lf 13356032135) (lf 13356032135)) (lf 16577388711) (lf 1126021967399051466) (lf 3375473)) (node (node (lf 114908697059465) (lf 1062964968028782618) (lf 114908697059465) (lf 114908697059465)) (lf 1630403) (lf 136904835899561) (lf 9150287701274697891856)) (node (node (lf 160532187643941) (lf 137452242026566) (lf 160532187643941) (lf 160532187643941)) (lf 42336231399437) (lf 140204310192311) (lf 1318938)) (node (lf 130304007577741) (lf 64327135158341) (lf 3514795) (lf 111060070252556))) (node (node (node (lf 11476770955) (lf 1107993268392067094) (lf 11476770955) (lf 11476770955)) (lf 67623924883483) (lf 1826911) (lf 3506557)) (node (node (lf 5704491029) (lf 8560036937906308562980) (lf 5704491029) (lf 5704491029)) (lf 5302198343) (lf 1126029664986939562) (lf 6346382606463792283672)) (node (lf 100617059360903) (lf 121509793800333) (lf 1702428837122097210) (lf 891787497707847688)) (node (lf 97318524477583) (lf 119311307415701) (lf 3359007) (lf 9076689875064563744782))) (node (node (node (lf 112710479093899) (lf 1108015258624950294) (lf 112710479093899) (lf 112710479093899)) (lf 16980091067) (lf 1827037) (lf 963877533110681628)) (node (node (lf 972878685320454280) (lf 107763280150566) (lf 972878685320454280) (lf 972878685320454280)) (lf 128106595147973) (lf 13577380161132188794928) (lf 7895981168451274506268)) (node (lf 97318121824393) (lf 122609439694991) (lf 2072701) (lf 127552476479496)) (node (lf 16174686383) (lf 999917878962176198) (lf 3309881) (lf 1107966880112656404)))) (node (node (node (node (lf 10000375941) (lf 127550328356886) (lf 10000375941) (lf 10000375941)) (lf 16443220149) (lf 1794139) (lf 3539285)) (node (node (lf 6420178585566483398790) (lf 1107978974740693018) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 12819226783) (lf 15369543845) (lf 1135039060579942512)) (node (node (lf 999903581619609742) (lf 135251339690026) (lf 999903581619609742) (lf 999903581619609742)) (lf 181425459003467) (lf 139104664330421) (lf 7896017206044386557996)) (node (lf 1053944578930204810) (lf 14027432081) (lf 1056895) (lf 7305676342096147333132))) (node (node (node (lf 40134926082057) (lf 1044926379994693654) (lf 40134926082057) (lf 40134926082057)) (lf 94300641405253634983526424) (lf 8389369941) (lf 3506545)) (node (node (lf 7674638256168252850312) (lf 15570108442) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 46734412161093) (lf 136904835670185) (lf 7822131135164449013776)) (node (node (lf 99517145063557) (lf 9076861044835752968266) (lf 99517145063557) (lf 99517145063557)) (lf 130306155323595) (lf 139654554370230) (lf 135248588226586)) (node (lf 130304812884109) (lf 64327135043605) (lf 3244301) (lf 8707908114877520871436))) (node (node (node (lf 13624500363) (lf 945866977925742614) (lf 13624500363) (lf 13624500363)) (lf 12819325099) (lf 8523603999) (lf 878285499884830736)) (node (node (lf 810733705035423876) (lf 7748515306650433257508) (lf 810733705035423876) (lf 810733705035423876)) (lf 7896134315035445444742) (lf 1639378441600868396) (lf 6420178589958019465240)) (node (lf 100066833784966) (lf 8117504253868195217548) (lf 139105067163867) (lf 1044909887320178696)) (node (lf 105015105872015) (lf 9003002018649834406036) (lf 3260709) (lf 891794094777614356))) (node (node (node (lf 112711552966797) (lf 765702099425329178) (lf 112711552966797) (lf 112711552966797)) (lf 12684992669) (lf 1810641) (lf 1135014319756378152)) (node (node (lf 50029859676187) (lf 111061815083046) (lf 50029859676187) (lf 50029859676187)) (lf 128107668906183) (lf 132507057856689) (lf 7896125283639350624284)) (node (lf 128104447402121) (lf 936862535504150670) (lf 139105067245805) (lf 747674506507763724)) (node (lf 11879653521) (lf 1108007568553951430) (lf 3473729) (lf 93468420816916)))) (node (node (node (node (lf 13221666949) (lf 747687700647411734) (lf 13221666949) (lf 13221666949)) (lf 134702322458773) (lf 121510733439179) (lf 3408225)) (node (node (lf 7600842271574581174406) (lf 945864778902454298) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 1564861) (lf 860199) (lf 7526956208386795044880)) (node (node (lf 270353) (lf 127556503011396) (lf 270353) (lf 270353)) (lf 129207314800843) (lf 1117027413064843444) (lf 7822347324439237607470)) (node (lf 59926403964965) (lf 1728595) (lf 2105599) (lf 8560172032700990390284))) (node (node (node (lf 110512261111941) (lf 1125991174495322134) (lf 110512261111941) (lf 110512261111941)) (lf 16711622839) (lf 14832853197) (lf 3277173)) (node (node (lf 679957) (lf 1099008059235991578) (lf 679957) (lf 679957)) (lf 117111747289221) (lf 1117020815994978472) (lf 7822203192758487072784)) (node (node (lf 1026915284316102788) (lf 129756465823826) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 112713566560397) (lf 136905775456473) (lf 17248600134)) (node (lf 8707709976289488486540) (lf 134704738771155) (lf 3211535) (lf 135249326424076))) (node (node (node (lf 42333143965709) (lf 14093533206) (lf 42333143965709) (lf 42333143965709)) (lf 1126004373065261226) (lf 14967070879) (lf 900827138058944536)) (node (node (lf 954862087519248516) (lf 8707755005684329529380) (lf 954862087519248516) (lf 954862087519248516)) (lf 1646665) (lf 139104127590605) (lf 7600842268271616311320)) (node (lf 57727112241189) (lf 8707854109071898083468) (lf 140204578791611) (lf 7305649318299359805448)) (node (lf 3288719401) (lf 47834326425623) (lf 3522857) (lf 9932292116))) (node (node (node (lf 7527046286980976582794) (lf 765703198936973338) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 4228341791) (lf 1876163) (lf 954873085252239432)) (node (node (lf 85837127663781805736280084) (lf 9076843010646034153510) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 128107668906181) (lf 1153054011597390000) (lf 6715371534432717832222)) (node (lf 6789194545579406164104) (lf 1712209) (lf 9445872513900345131228) (lf 1107962482066112524)) (node (lf 12483739828) (lf 8120901705) (lf 3227973) (lf 9076680871163843870740))))))
set_option maxRecDepth 524288 in
private def p16798 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d524fec16b027527ee14882aa93f309541014621892e18824fbc41501b92586196896093eb030c40b49f3849a06324f8c16702a90296052806693db067c4f646278c4e0b624f7c32d07620af24f6c163025927ae24d89e493d317fc30284ab0db3176c36c49e5818627924f3c18d026217ce12685f293cb031440b49e388060fc24e6c15902ae07140ad89cc93c30b7c4efc36105b127360c589c992c604b22bcc5790ad5262e2ec85e50db125e636f8318901f067c19683150dbf182c30885d30b521b66096818b02b607140aa46d7855a0032328c2ad0d79190606280c3101d18fe10c82008c5b125c01082c88c4f0d8418a46218042050a30dc2f10052010a30cc331062917e611c82308be7081c101446d89d611b2163c2ad058d040608d81008b371b5c36c4597848225e229dc59b0a7503fe08d80fe8b13165c2c440e9823a03a2277c59d09dd17362fc85cc8b7b17cc2de45bb8c3616ea2fbc6510c3108de31682368bdf18b431f45ed8c82189a2dbc6410b6d11b6310846c853b17dc14e42378bda08da2f3c5ef046d168615685e68223046408840a9823e02a2089c1190225167e22d86de87db167c1f645178b42145a2d1c5a31315271609389cc937b049c4e44989824a26f2322c0210c89064613581908c270ab44e244f38b3a13ca091c1230c25169615689888173049c05c40b3824e02ca05bc127016d0436091810c858b0ab416240b5824e02d2085c123021504260918108821f048c087432585620c9208ac121022914062d2850089ff169427f44fd8b4a13f2161c2ad05850b2615682c8874f0acc1d343a585660e920f2c59d03c90b0615682c085b70abc16d42d7855e0b5a16cc2af05b10ea615983a886430ac4190432985620ca2078c12501e103b609280ec86470ac4191432785620c9a2c3c5a10b0d152e2d1854a8b2b167c2ca45498b4615222a3c5a30a8d15162d18544822f048408b45938b3e164a2c8c59f0b2116162d085848b0716842c145818b4216022bfc5a10afd26b615689ac938f04944e3407784ee01da4b7c05712dd17d614e82510be217d21bec02d05b90dde1be847306ed277619682b893b70eb415d49d98c5e17a632885e893af007c00649d580a6074c01580a09377014c4dd43ab85660eaa4e9c1d3005605624e8c0530141141e2b88506939f009c00646e9833e063235cc41b0631012e38d86e900be1ae2024c04b00020122289c513090527360f980b487db11742ca430d88c60fb2185c30b08f20c3236fc38b0dbd272e1c9843f08f513c62ce84f093930e6c05a45178a2e111c2c14191832226424d6c015091226b24e3c23d1379271624782c8938711bc239835a93831014230838d08f5264e00e8992937f0acc1e683a8937b102407642c785860b1c247835a9377074c0cc45c585de1712027c017009e0032311c01701b9170e31b86230b85193e008800c8aeb121c24141018876040432785748de70abc00a82f10589193e32785cb8c46172a2e8c5a50b4612ea2d8c5b10ba11af624984828d631bcc35880630d791bce02f80610de5191624b82c68c2b015400645c5891212e22e0c5c50c8a17022d7c5af0c2917ae32885ea8c670154319410184ce04024dcc62f0b9f19442e749b7855a123c00f82c880d701ac00649b5892a146a4d9c051001926c624a8140935f26ac15c49ad86020b124d5c99f025d252e029894a9353122c2d285a302da12ea319c02b001916b615c899f025913ae2d6863289cf13ac23e84e6807300e400645df8b62177a4d3c17d027d269600b800c8c0f0aec2fd860689e7079c1c484f293470af44d0c6050bb604c24cfc5d90c07186c301499d844208024cdc46d0c4216b431984ee9333082c098499784ba159a309c443021d0b7615782dc877711b430983ba932b048c13682890555264e24581408daf022404386d6932307a40df4643855a0e3422d89910c8611ec18d840b0591264621e843f05911b7e18d83748db31b6404286de8c870e34321847a931f0c6c1ad498d82b205fa326c2ad058d190e17683748c3f133c24145ab8b56190a03bc123089601dc08746138c3e1934309498b882215224c4c489058d261e26184e8930b096411582049307130c272498183e209c409981b892ff12dc28c497d8996120a4bdc485090525e613881f1055503ae09280ea92ef130c2414647855a191a4bac40f12e125ce11582aa81df049420980ee92e304940774031806200324b7c2b1099a0ca2325c4cb0c9517c632885f08c9709740cc42d5855e0b522c5c5970b1518d62ce84f1053a18cc31a85f689af16642ce84d68c8f0f2c1d446258c82192a30ec46d0c32194430e45dd8c8e18922d3c5a70bb925760e3818e8bcf01344ae45a98b52179a4b6c5e7057216a4302495b863219264ad818e8b7f19242df496b803a00324b4c0151295176e2d485da92cf0ac400d833f0591259609889638ba617824b0c3af0579257e17784b892bb006c00645d38c8e174a2d9c6470b652546196831712a20ae24adc5e50c1f186c3074959809a00b400649578bc618324aac32d12a70c5c15e89518c1617ee32385fa929f068c19880fb00d12536026894b804a0032399c04d00191cae19682bc8c131cac06087328bc7192430445dd8bc60632255c6410bc50e1e32485dc83cb0e1c0f284ab09e1) (ReplayFast.packedGroup 6 0x62c0e28960831f143448f832d0e8a1d1c07c84d10a4628cc293892512c2071451c818e924b1d143a3824d12e6278c1018205130a0834492897913d60aaa4b9c24d08fa12541028203130a29ac3ba8a6708de1652286c4190e8a1d1c4b989e90bca183c2938865017620241e5850c93d707a409f49e981f2125c3a287470316063c0cd824d027e050c1208205124a28ca4b9c1c512e525e6492815492e71d143a380f9146625860aa815902d224960b389e312e51d0e060882e8c830cb452c45d1822a028220cc0f90832174424d893b0c82290a3a0c27103d20aaa320c48b02da25843a1874109a20c4c0c484a1124e2494320891c92c3066c0d0813f00321ed2492c73302da055c148848b0042258409f81e903b51dd62b685670882299a320c32d1472062a2e8c4190946128407c89eb0ba2006400e8775034219023bac0bf0ee9190607c89eb0ba20074492818b0bca180c4bc89e91401174639e85d102da19022e8c9250916174409f81410336062c39c89e9865a28e239cc2710e7223bc399815703d227a2492c4d100422494250873c8e7f02ec41d473d89161cf439f88f502da1ccc09f814102ae07a413889e9847227ea4f2c417062d278e10989f88c3b07d427f441d8c3a10724efc0bd100d26661b1831492f324644f788028eaf0b9c3ab496189160abc0108a1d141e0bbc1b483710c8a0b14506844506b525161c782d8924b122c15783130042287450782ef08c21914162844511f30e2c1ad85a106f11cce0b681548e33086c1004419838a03e4250849b08321c640aa816d13ca249238cc419149d1bce30585fb0e55156600c87328833126c0e280f9083205540b689e5127510660e286f3094603e447c88fb0e3210642ac83ad0c1617ec39588ee8e330cb447745598ab21c6420cc3170832221a2acc48b0c1617ec2ac48818342019a2acc2af090623bc2ac89611209156610d82030ab21482407c48b02fa0bec25e4719865a2202379c0f909361bcc0aa816d13d624ea379c0f9055e148c47c8a1d141e0bbc23089e30c8914361d484ed082e0bac4ef831881f303e4040c827018221ea03fc081000601fa276c3a9074e0f8452340f98de603e428684a109da1b7e01786d990aa030445244ed8942067c29184ed0db2246419686df062e105c1d483ad13d20af236cc4a10db20f2c38bc8030176215236cc73f0e7a1b7c2448a5d14b513b62768717075a1b6438c477d8176213236cc19f065a0af451c86d90c091c6642680c111351c5e0cf86df074e0ea41f08417062e0c6419683610e721cec16c82f3148d13b60cf848914460bbc1f082d906c213b4195833105820b141e5801b0c4f1df405d87748a1b03e4286802f0a4d143628685278942149624d89288a1b03e40cf86f30936143448f832d101d143624d87450e8e148c4bc83ad07960f2440489450416266436f89cd0baa175c25585ef031a062c285850d049a071429385250ade055411d8a6b08fa189c0c382a3054e07c411087190e2e118c2ca4a6b8ad6159c14a83ec92f30e9c1d483e1082e291c17582d906c225e2534c56d0aca09bc2c34a6784ea161a532c23f0a8d06ee0dd807a94c7105c1d44a61878a0ea2379c0f914561bcc4724a5f8182208a379c19f0de6247419684a1124e00bc407ca39101e062c1b081c505b2055416f815b0b591bce0cf85230942126c493893b005e288c177848905b20d8423086df062a0cac1f884030581189e01386f305e20cac31345a78b4e175252ec3a9074e101417e8a4681f3128c07c4a5b87520b0420b832b062d06ee13b81ba94b30c5c20b83a9075a0af252ac2f305ee291c1d583a907ce0f1423d4a5194562392509c4890bef0bbc16240f981f22342282c3c7075110ce24983c9059107961e583a707520b0c1f082eb148d03e65158a13093615340cf832d03ca17642ea86030c1e12ac2f682b9057a0c5418b818d031613641c084510866078c278862f0bee03e420e41e5833e0cb4098812d140617942f086030c1e177415c82bd062e136c26c83fd01a210cc28281e5077216bc31b4a398bca2786301860f0572278418a4a13894628e45288a551425295e41880bb0fe1295600084a3146623bc17785a50796294e41d80bb0fe529465158a42949f128c5094a39894628e2526c2490a8d28e651c8a1294970a541024a4988c60eaa523c421084a11ea522c405074d28e651c819f145628cc52183e1146e148c24482ef05b20d8427684a3142113b624483150c16174c2ee84db09b215bc27684bd0972056c124812b0a8e081c1e485209487128c47d4a4180360b1251fc56b0b0e0a7c2ca48f9945623e251ec447075123b6251849b11d928ee1e183a891f3128c24d88f8947328cc5078a37894623ba51ac3c9074d28ce2518a31893623f2517c38f09fd28b623c83f094570314514c0c31035289e0b88154944b286c2784a23805e283a510c5bd0c09287e17582d8943b0bbc16c4a1b8c5e17c41284a198186215250bc38b058928561ad82c093b327640e44a13894223d2508c32b06620b1400d8792941f0bbc16d4a0d8912006c2d282c50806111423d4a0b897a12e41248a09880e151a440c0c51101258e4b1818a940f0ab42448482940b00440234a03833e279a500c0c310992776196831506c20b6416f89dc93ff02fc3f6475585d2)) (q (ReplayFast.packedGroup 6 0x1545794af780a22bda568c05115a12c9611e80ec94eb07a453a4a8189922a02558c48b15612a2e0298a8a963706840c54a8980a62a22546c48b15192b3e2488b1a89e70a3c2794511881a1442090c05502410fde23383f6932712444c941178536045a53ec125159d29de2038a7c9483123c520424b849629da26ac4cd09a91cf624b873c96470e4405a4b21888e161258fc2af09052c765778200963700640da813e9633078c27844f38ac211742c9446d871211b42794b1787d60eaa277c1e709dd266e0f3838913352c562628051068a0c9a589c3c907512c46243853d09712c3e243853d097517262e480fe8a5714ac2ca4579887e15e213bc44304ed2c3618883990726139a494c19d02590fbe252849f1251046e22c83ee80cb046c08f80649617074c0aa4aab899a2aaa288c2450a22152a584c1f301712c1e16d838d05b9181e30382d0960b0c9c1c583289607130c2bb856a9603084c1014aff802a0b0a4f7c2f113dd2bf610d852095f7004c4a54af9840608e41024af7867e0c8a54bc4c914d126c61448143152e26c2542c38b148e0eac54283a88c8b0ab43224af584b208b4102494d801e2532093c2ef091212f2090c12702422bce016836d0131173e29e851a822303fc08885cf0b8d2bc611e8156958b0e445624aef848208e40ab4993803206d40a1409f8432264a04ec09d000e027a576c2fb00520b62575c041008e0e6c4e245c1840207061348204837b06f415381c0837f0aa41528239028204ec24881be8803079c1c484f087ef0abc158838f06e503a611a840101d2170405443f387ee11c41f9411788d6045a574c15902ae0804102828b03d6090410b82aa95cf102c20182da95cb00bc218c431085e116c571c3e705b92b86237847706f106ce0d981ad055506c60d581b105552b7e14a84630a5e1652375c6eb05b9145e13a851695bb13144924adb80aa0db41924ad9957225142804ad7805e2aec16e840506212b560f78a8715722aea569c39108b60dea568c019068a06d403e4acf82d6004c013848b0e6605045068acd82ae0a4411c8608959716042c3846f088216542b64ac988821612563c2950b2504de000813702a906560ca800702a92abe0b6848b048a08fc5578140958b07b404a80b495871334148828909a92a9614c8aa495831334555896f05b20b744d5c45913552afe1cb80b8957b0eac1d4840307e92aee01782d895730e642804ab7802605ac5594ab5888a11ea559c13f04e20502558c16d027e2abe0008156955b00bc16e4aab80ae0c921aec38b06f10d661ae847706b127f600989fc9553101c2a54aa788ce164a552c4670b292a8e22d846107552a8621383aa953f05dc4b049ab880a26aa54dc02f15352a7611f8a010a952a6e0aa8199153306541448a9784762a4254ac19915220652549c29308ca045a392c4cd0e492a460f8826b05552a3e1db82ba951b05b425f4a8980562a22092c127024a009c009816b00812a2e09381211513074c04b4a87871e07bc2804a8588062a0e230847a9503109c1934315865a0c5253fc28d08be045213bc2770219297605c80b303da297253ec52d14c929ee203854894f30fc41e680ec8ffb09c413582028dd7027c35dc4650526045220ac33d0ff903c620a824b01e11aa6354805f00c61aea354c6eb00c21aa253bc41501d912c6258848294eb137427f4a738206005c06b4a71891604f252ac427075129061a88a40948f10fc22283a8820b11d408283c701be036412189708e83130c4bd46098c121d020f2c60903c9272e3048a5489db182427649c18c12291a4d5c6091395265630489c08c87182432145978c12165a391c609132911ee304847a8557182415546e793560aea371c36d06511b4e37380e10da51b4637180e30da1134e269872294df1c6c37680f50e0529b6055804294cf008409f4a63821a01fa4adc41b049e256a52ec0530329296e017815694b317b426c472580ae065a26ac0570331134e26a84d30e49290e1e583a6946700bc16d4a0d80262832324c6490629284624789fa941b05ac09f420b841604ba500c48d090527ee26384829343268415c49ef80520b6a4f5c0290c9d27264e4818c827304e410145c989d61722214c31b085127a608a809e935300ac2d0465389d6194a4bcc16b12c125ce2628051068a0c924b0c02702a9249624884828ffb13141924273847e1522085c10b021e09cc06e477d84da043a3a3c43d085d1cf601082c48e7711f417b82db080e12e239cc1ef09fd189e01781588bef102c20182d48a4f07b405c419b8b7a18420c7c0f90336008400e8019031e128425185270e2e0cb451c86270342062c0e2873314a5149e3be87fc88330eb4531419b89461d1c0c7841901f21cf426883130bee149c39c819b0e76086447c47478e8e03e412689248f831f0c05d87c0924b143447cc0bd01821f7a3a3c0f9031e128c39dc887091605b44d4873302ae04fc39d81408e8b02f4401473d8942128c39e419b8916050c0cd8a3903191cee148827103d208e439782aa8e73122c39d88ef02da04fc39c81408bef122c1598a1d141e0bbc2308645058a0f0c47c452789160cac196852702da26a409f81410bee1ce2293c32d11de0bbc508450d8432080a0c7c49b01f2063c00c87b906620684010891f0e8a1d1c51985271472) (ReplayFast.packedGroup 6 0x2aa653d8b330a22086c55483a694f7152453d8b2a9797055c0f58158979305bc0e78960978f16045648a610b092f16137825e949316541f68a489763090c100440f8812103c1d340d5881e03525aac5331762101c5aa413583ee02e2099c133026a14824d3c48b134d2f0e201844708f52f062618a2e8ca709d42c145898ca616225dfc27104051206158848108fe0ab427184e908960e541ab4bbd83e206e25adc29116b52ebe0f981b897570e745d74b5184362eaa5a4c23d16a12c6611e8970868708e41a149f780122ba24f8c1cf13e1192e11c8b191692192a224c229041e080206ec487079a0ea41d38b0b08b227dc1fa40d781ae0374224810e977706cc0c84bb9887a117423d40d581aa03b227ec22b0229131e1c783731516131c57e84ff02e213f20ccc4cd00ae095c0e88198976f08ac0a84ba5965a2e9239cc38f0e710c6e21f831b085d2ed621f842e97671244271413d8436125409e4137839604da5d8c22f0a6d17e610285f904050a4e1498204826f059c09b4469812e11a404d41c38386131c0cc446b873a14020d2c46b02290656226810e826f06940ca847d026d2ebe0fd80b4832b06940e58194975b000410d8201175726c41014ba9874e000424989aa974f0a440f782aa94eb05b42458141027a000453a8732974b100c54149ab935619324fbc9f70a3d2e8e197831697430e642704b9f847208fc28d49ab859226ac1d44b8f88b611ea55ac46106f1266e32682c508062ad24a2c2f3128a12e2216c38d08590c9e028832688db047c236459d8b3a266a5b8c2b116e1049601381249503132454041018b320402560c48b1581173e24385ce971b12945c64b65890e2e3a4bec2b312f923d624e88f4969712745b24b1989962d2a1c1c383163129b60128a6c8c37005430d40ab801e02ac012804496c70ac4016861492b30abc4ac4a9b80762d8a545c02f1516014c54d4b9d88e210aa5cdc5770ac92e661af8322972f0e6430e4137827a04dc09f49bb80562a2c4dd4acd89162b3259dc177167527ae15789ea930f00bc4c34b9592e211d40874ac5802605020cbc053032d26ee02989ba958300140048acc824301541b6802d0241261e57682fb02ee00445624633856218ca1bec36d06f91c9e0168ac08e2715dc4c346fd8e4e1bf407a8712969b081c5a64b91872a2e425c9c4bf172307e427f4b8f8a7a14625c6c4a312592dde26284fe958b05545628044816f0e440fb80b685f315dc5bb8b0285af0be416b4b8b8aee14825c4c49b10e12e1e0b6813e970b09cc28f4b83893624ea4aec24f12b92e06231859296ff23dc2518938956f23ac251891693bb181430889dc8cab231425188868b630bdc2a184b882430b6409082dc86630cc4298442d88ee11cc1c9842d064504960928ab68b17162c08985b10ca92c2e29e851e824304841b68b0b15b515be2b7852096fb14f42984b7b899606625bcc2f309fd2ade55b897902d628340ab814103d20a4457782aa959b1ccc0b68141159a04fa5bbc56516eb0a3c2ca4a9b83a62a6a5b9c5210a32091453d4b718992120a43ec87d091622ea4edc2df13b50d4e1a5835296df2dac4c54b6d833e062a379c6f306292dae19689e08c2f0fac16e45cd8b9a185a1b8c37106d211ea5b4c9e10bb1145628a856696cf22dc24f888696af296415e47d38fa62c9a193c32916ae0c9a1f2c3e505f20b6a560c36d02422b0247ac49f11e9041e08380da866314d414a8aa683370cc44a7819b062d21b611f854a90cf0a3408a486390c61234242886690c7218c243886c944316ec2ec48bf8342063245cca2100d111a62348114916b22d42428487117d22d645c848d11691fe619981a300d10ec61d883af0ff12d9625288fc9317067c4c54a9982b208ec0aa49bb88fa074c4e98afd153226ea3b0c2e50ec12d8e0aa81590476061a5b0c49d123d2a3e1738a8e96bf052c5aec0eb0081296652c85fe96b707b41554acb845e14d214bc2970229104e5658a6a81d703ac0768413008901e603c807d089604321a9c35308f52d6622d87468fa700bc576817712c2055c53b87d296af0dac19c4b55848a152a5a9c24316a310244b846e785d2058c3734b4f845e054a5a6c15b025d2d2e12e81968a9f15c42a74b49852218225a3c5950ac90d0e14482aa86730ce41a14ae386d62b8a5a2c2890516189a582c55b16092d0e1f08ae7074d2c16137858295070ca45828a8296830a2c0ac4b3f88de11c41ec4b3d88ee11e41ec4b3b804e055a59cc58309cd1f4e16987d305a628bc2604b37874e0eac21e83d8966b0f8417b8a328fa707bc260457f888215fa3e7c1db02a91f2e3e987cf09361f2a3e9c4a1093a1f4a0dbc1b7035e0aaa599c22f04012cc606087c688cf0ca4582846706f52b1e5638534965f0b9c15d4b2d887a11141934a8584ba080a540c42715022a141944a9d953a2cae20683a6965310f423d4b2780520bec16d49f387d60e9a4b2c9f304051ba60cf89650dd10d0e1a1847a961726ac19440ef92e203bc20482d492eb035c4ba80de961308a4100446d8b3a11b24cdc11f133529e62048a788dd700b437549b1892a26c254dca9b0c4d041600b810483cb007c0f2410184ce04020dfc23b037d29765848a5c94db003c53644ef871213ba57ec02b1615060e24a8afc8303060c154818095e7))) (q (q (ReplayFast.packedGroup 6 0xc921efc48905b60b645f384890c850ec616d8bd305b10afe24983c905820afc326432992ce0cfc028826d88fa0c920ffc21d040106ae10c850d001a080423f80b4830b06145d28219040608044ba8289016a09b43918491029e04dc09d8155035626420c2c219166505ee22c842e82af0d145f0414d8362053209fc2ab036205ec09f414f8462059c1554139854608ac0c2411782720a645d281170b262e042c88471045e2b2c55887190a95045e08b84f302720a645ec855f0aaa07ac0e7814f03fe161c0ab8aa513e60ca4001813a83ff001c0178466829f053c36f814f022e0a645ec81390abe15540f5858702ae16545528a4913e6118c09d8aad003a07fa0a7c11704ba0a645ec81ef0272157c2aa8bb303d60c040e7824d038a053c5248b33043212740c7c865017620220a7c14f031e1f1c45588bd0762224a0c7c18f018a244c499893f07630d8c1968648831f03143e8414f8dea2d8208bc299174a04e410182190426086c15581eb026e073c37a8205045e053c2ca8591154a2924209811708c62cfc5b88aad031e0ec43f180bb10210ec606080c51095063e209813f003207fc084818f11260ec40608842831f104c09f80050c2a0f7c06080c510c2215c0c7885c87bf27fc1eec8b3115e063c45441ff83fe0304062885087630ec437e83dd07bd09e606289de83ff204c05d87e482730a645d281e9055609e40d981b10322182409c81ff045e052c1f68591156611f42b54bd984aa097415581d9174b089c5ec441388fa1244209406d82ee01b2371c0550dc52de60008b3787d6234a16ec2dd160e116c21e8ae708f52b061f58b36868709a41a145538aa614c2548c45b071611ea4d6c4110a8d266e25f8b790975190e230899a8b4b0bbc24483eb05b60b5400085a50c860eaa180c48b1582120a0a0c051150102d61448143028208ec548406d92c2009c1568301002a26b40228397139e023c03680b496530ccc0d084da9587097426ac20309aa08121e7ca0f143a0bbc23083ce95730ea41d3841f07c611ea525c4930a42007c1018195832a037a392c19d0315135611c84d50e4a2b0c30449f383fa29aa1e7c01f058a19341c583ce8eaf015419247558eaa0b943ab47558eaa22824d7c057150125561d583a7082e0eb44aa49a1893a2192320c6030c81254e1d3841712a5257e173815d135d243619981a31341237e1e589f291a72ca41d546418c1e1902085c10b01b1145623e81fd0a29162e1d3841f13290e0e1d58ba507510a6e14d81a4832b09bc0ca411184c603d407181108507115c045858a82270e0c0458283022515b612c8a4b0ad91e5e14f82a703b502d60f680b48e53116c1bc471586420c8c23e80030591092624485a512be049c00082491412283a380c40508f51bfe1448a908b8708041448202815310042e180a88dbb1ca438c45a3879a0e9a1ddc1f90db90ade1fe82b7077512ce25985a28dbb12d455c46db88fa146236ac6d50dfe1b7407386da8dff038407187148dab1c0436a80e50dfd02a61c480a88f171e2c5f8890d03461e5a3c5c8df0f1606844694bf1833e06743d3498f8716263a5f7c3e907552fb6134828b05552ea651488b096a72d4c06c49b9877a11ea429c47d141521261e48ba8908f0e4409a4765871a11ea3b1c2a90a01044e4dc811282c723f40b188d087470e8c290476182be1d8c17287648ebf1d7c3b0875c8e9f212442982e90e9d0f7e1ef8846948b102c52240a983ce02a25f5c01f079626aa50bcaad160e116c23d464388b610f41de837108f6190c50b4be9833a04c2232c45f08ca0eaa226c4cb0b2505ce0b7817305550436226827b02192f9e1c582fd05892d661d38b5907552f961e489aa934f0acc3a0406b80520abc00789a702fa01ac4d8c2fb0052011238dc01d1361134e19684d30e352f8e2648120935726ac1d34b45840a08045a28b5184d20aaa394c72916a12eb63948bac93ef1ca44fb49ab8e5226aa5adc72916b5266e394899a879f1ca41e74bc38e522f0a5d3c729174d2e963948ba495071ca45414ba98e522ea2325c7290c952ee63948bb897771ca45dd43438e520d0a560c72915810d4e3948352959b1ca456643718e520dc2193c729064d2a063948a8086731ca419c41b78e5206da0d8c729036106ce39481b293631ca44d84ae98e522ba254ac72915292a463948a908c131ca430441e58e5207924e5c729139513b639484ec93831ca44e049958e522652321c7290c85165e394859688f71ca423d42ab8e520aaa594c72905ba116c58383a716862ca25c7c0030649299e1758335064a001c16c43d58e5210f41ea83eb160e2e3c16e46f5892e299a369c6d30de9269e00989a68e5f0f3410e85208e27123438943d180220f42394c72901821cba4a9c3ad12a52f8626284e897bf06740254b87890a27ea0e3c25d040905260e381488e43122c5c342bf857e0ea2385c4c31401169617785a48e131c2c39080e30e111c2e07280e10e15054e0b681528c2b130c49243d1856218521e7c3cf07a211ea30ac0250c292f76147825e97b7091c4c44bd9841a08025ebc477061d2f5624484be97a711841f84293851a0a4a5e8c40f01d9070611781c1166528f61d583a9080611841fa4587845e2f2a2c0c5810b0e108451e4bcf87ea2cda0a6c001029a04ea5e6c0550141) (ReplayFast.packedGroup 6 0x9f42fa40e7880e11ea059c39b016503960c381810476189a070c39706b60d54039864c81a72e4c25c4079880a0e6c23d4077854e076203ac9c1075500de2318b74806b0a2c3044005891a130c241886100f209c424685770a32081c26184d10562002c00282af055a0024159807500ee034c01b83db01c20a8c0fa81af035a07a40f881f309c2055402281fd043a0cac08980f110860a6c2348377006a057c3a880f703f5038612282ab06860a3c42185370a9211d45ce40d3898615ac2b3845d085611dc21f84e103ea140203bc0e507262e8201bc57710c2123428c824500f20acc1588271098600dc14682ab03ea13840d28182806f01d42bb8861091a1464122807904e2130c3af8101006e042427081f505560a3c125848d0aee1464281811b01ce1a3c33780d30cc100de2bb8245001603840808981056600241568005056209c403b8113108609a41478155036607f45d7804501e2046c0a38036822710fc215847306ad040612c81b680eb15dc430848d0a32091403c827100ea07d415582590201039e33986890d261a3c34086950232115c07341018aee2d942618a6b0409039e2cc828280eb15dc430848d0a32091403c800b01c20ab415884c309c201d409981b3159e12f41c98357087e15e4147884281c309c426181a70556096c2b3826916f501d62bb84c3091a138428c854316ca0ab4158807910c209141428299097a0c0c03a81b706ae11bc21f82f880eb12342bb85190986138415982af10c2091403c8543050a0a6425e830302c601dc2538009000a09c42688503054606e402d807506a6010422780e10b1e116c22f856706860a2c12580e7018e040434886970d26196c1fc8112853301e42bb84c3091a138403b85190a86129c1598009055e0014430824509a2140c25b859703e2260402d834b00ea0d4c0b18043089e03842c7845b0eba117c1258567018e0a2c21a80e702021a4434b865b07fa044e21c846c81cf199433886670cda19bc33480e702250a1626184e1050a12f42cb81f1130205fc1a983850b1e159a142c2ad055e0e4c1844269853218220fdc6810cfe19f432c868508a60fe421b859c82bf00240aa868702be19da0c1c843087e117c215407980f2130c2bb81830ace29fc4214183853601e624685770a32130c430807903fa15ac2b3845d052a14aa0b1c40702c2210c294830c82c310fc22c847a80f3218424685770a32091438984c309c61c2c0b0811b00f1058615782b1072a130c2bb816102c6159c0c181ef88b60dca0c1c0090016028404c81ed17d9058e158843f0566117421541618012002c4218b0307ee09a414780a1013207b4155411b85660abc1f98407023614a442140798e160abc1588713098612342bb84e3072a0ba41ba807881cb104418340798e160acc00482ad055e001400582b10e26130c246857709c60e541958861040e146410b821d0306081412c89f70496195c27b81f903de07ec03c804109020d5c185843f006e00d43a880e5028e03de14280f70d19051e33c867b028e19d207bc2ad055e0a141d0868a81cb1a0433f83a10d0500d615782ad000a0024020830b0daa00d4384865e806b0abc0b18034806f0abc156800500120104185883b0daa039401b865f0cba198c01a80f70ea900de15782ad06161c2401b81610ec21d9a174c713098612342bb84e3072a1464430824505d213dc070845d0ace096432b42e988e20ba429b85488d3720ec2cdc0c1110d03864218b030b1e2d42043c0e1010e1c3c042871e810f021c044870681c31b2407086be8117166c350869b01161a72072c6d30da2039c07286cc85d311c41744751904620d4428884b12be1d423b7c85f0ed703044584763817a20523afc21d10c11d7626185770eba11740fe85668ebb07f4581474f87d60b52382c6110b52182c2e98a028d972ccc360c22f0fc91ade22c83f50d4711d4217464b838e192c542466b96a60e9a32bc211042e0aaa311c00f12b1185e10e8203079a26fc06d862308861df22d8c02d0c2d1546264842706410dae2a88a0683630dac1b2847b081a2ae206ac24301a900e60288019159e00e45684179855606c40bc813a8b1b0844584420b951e267c105446b805e0552124c2ef091212e42d8853f081a09221efc2ef07bd0a5e04c8297013510a600182cd89262f92143c47108ea10a2142c2cd0e9d0a061408287050a1c1221ac66b02021a1a1c2c00905122d0201ac2ad055e058401a87610ed500d601a80370cad0ba62c687630a910ade0fd846a82bf0ab4157815f02c305843af82e905ce23720b0c75d11b205844654283870a10d415b40e18d961adc35186c1050a0384141416381821d520afc15f02c61da20afc15d02be1dba4b3c81b127f02f43ef455b8ab62b22454c33508f521862468b8a84ef09dc28648578002000c22d845f0141214e29e847d162212fc0fc817e9087130c5cd481184021f960ac82048fc7108c239846f07060eac262846117311f461b28a668e47121423f847d14ee2a7237ec5350a660a3c5c04159979605645778bec8dbf12245f54649842a27e2321c2a9141211f442981f9097d165602a8a808b230eac1d4858787ce15561e1847a84ef086405ac0b5040101ee03d827700f90e8e2ad83a288cf0f2400d84931355104e599822f040a13cc5aa43ed86ce)) (q (ReplayFast.packedGroup 6 0xea203bc28b00ee097a2c8c26f16410cc62428a8684db124c1e48a35132a0b0203dc05107961644198807b07360e4413682c48b230ef41e183ab15062bdc4ca82c388fa0b120e6c2c305920e340e6434b85fa0b02176c3670695036600f83cb14860b0c178801f05da0f2c1f382c305d60b4c2c8847b08860362313c00105b1186e1b6840506f9184e20f8a3a8beb0f0c146847b0ace0eaa2e8c58700ea2d6416a42ed877a0bb4161800116850a4e149811486630ef414641b183620cc22c7c0150dad155620185548a2b25fc5b9432187c20f9c19d8515064211f42c7451587c20d942c385148b1f0f9c1f0833b0ba20bac2c78a1e8ba30f9c1f0833b0b0e0a3438a43218fa20a3419045cd8b9a1ecc0ce88e28b9b068428d878c8b3b07e41dd8a2f05b116661798055051a11ec2cbca4706450d5600c835489df11ec5968ab8864f11bc239847108b2118419384ee880b0154016829700f20b62163c015080a100c163458f80020b121bbc49316e61104589430787c20f9c178830708f60ddc05883cb17b6186a183c01b07860c1a2c5c2a703e2298a1ebc47708f20f5c1c5c2eb0c9a0b04000838a8b130bac0148aff07170e2c50f403794d200dc51f458185de1224069457986760f0c2a88765058915de17782be8adb0a5c05c85270546174219dc33b115113d624284f5141515a61f580368acf1164230832087db01541f6455b947611ea29ac2c105920e345c7452b8b9a03fa21fcadb087e1b8a002c3c9000909d613a89f28a3b0fac4a98b16834f0e9c0d383aa853f2c1c14f82da81df2c5c1f581a7074d036606f80ef01b1090e19982428a2f0ccc28b451b8346067c3cc451794b20ae228ac3a9051b108c146434186820cdc23d450181761d8a277c47b06be116419044e391720ae217bc7ff017a227213cc0bf04f2030c3ea424392da2c6a077c24301dd0a7e17b847a83870a4414482a3053e070c0c9416782ce05a415544e1844e2d7a240c2af137627ea236c32d09b5117e15e89a30bfe081c255896488b70874101440b8262268c2ec83ad0c1e27941d442e9800e1b0214ac47908e60ba20eac47d04b2081410182950a2a1dd20e6c47d15460dcc0e6858b07510736596840b08f5065e0e681d50c122fb40cb445788ca219a229c0c513fd113e3c984a30f7d10d60a7813a8257067c0954409833e272217cc027102208bc24083f309a2126c25087b905f21ea20e5c1cb04a60aaa1fec19f12c604c2075c0271022089c227897902d6004c21a83fd0432084c5ad80ea87fb27f40c8c1910405061600e818487e7023c1fe41a7805e069a047c47f08fa24943c7808f08b60fcc1428409093e1dda204c08f08b60fcc24f828508d9011601482f505b20e44024804506b610221abc38b06ad1026008898887e71efc24d845a8473080c10285f904720a7c11043af8846107c4dc83a6820f08541e38106811f10241d783f3011e121422b43af893a126c204845f0f4e1eb43d2848d091e08bc3d5879b102208041d78027040e1b9c3a644098812114c240c77f01821e22229c4a10f51102620484530f4e123c3cd44538812114c3d08489093a1eda229c485091e12743cf440988be1024209c0270d951026204845f1666081c3dd8485082603043bc86e70e91104e3c186e70e95102620482b508be04a41d683a90826114c24c83b7045e1b2c0e08b3b0ee6000409182988827117c24283a90812104a22fc45f0f2511b6060878088bf12943d4445b8f7612143dc445781861de2229c4090f79113e23f8013139d10d64bc816b008110ae0038b36881b0ea42468487040606941c24409891a0ff63bd80c10f0907b632b834e811f030c3bd4041800e000c0238041011e07b44de43f9840a2b7c2b44255853e0954524856887ef160413a89f88467087411943f38f6212143d943e5838a1c921e7c19d13cd0e961978b6912510e8645a80c110c505660158158870b0e9c100851d047e14b453d437780360d24161403d807a0e6c05c437584760904100421f8476087a186c2a306190dbe0b9896086b708f45d84355856226ca1a9c02f17962c745a2434f93f2080411382aa86970dbc23d4343877e0f8c1d2431b85da0f8416d430d83ee11a2163c475081229b41634247848e2bc2183c34f05850be624387d285d30d4c273429b897e2e4425c42998cd6037a146c41f08f50a1e28d8521081a09ca142c02f0d950a0e2058bb884ff10fc4e1842e84e31624277421f83d6052c0bf41a7887a2b9c10f414382da296a05ac0b50405027e00e848b0432143404f8201034e050a134c53d090e2c3c25f83990611044613f8110829f08ec0a7425b845e2d520d5c01d0355092e246872282730a8409c423387a6292a10fc02f142d08265d28aa883fb0a2c5dd4113892e044a01cc2b1007107ee143818283eb12241e741f3887e263a0efc48917cd076610f871a837700ac4f841b588b60c6a0d6c253160104960098124834f08ec37f41a584de156a0c1c43f152106062208b0482c700a41f2415f8a7a121c28c82751615051e29a84630a6504ce20583eb05e62df45dc83aa822729041a881b5159e264c1dd8983022504b60de81f10375046e56a846a82271bd401086130e7a145c1dd84e682130ab44eb41018ada2d1a07bc19f0bb217940968131031a062c11981df0412) (ReplayFast.packedGroup 6 0xbc40881a706360ab400a816105e200345928abb0086011c0fb8091060e2c8a037c02f034e05c423680bb097e007c1e581e5021219240b0806f053112fe3f7849b0fd111b640e849b102d05c601782ef140e28740f681270c862f0207bc02b039e289a038ca2901ed00f601782af1516074c0298afd13a62a6400681710b3a08ac32e873b08d2094c1d8819300e200f222ec49b13e903de07b88b087a708bc36581c1040a009c25f825e81ef226c07b83d308da0b7422e44bf85420a8c1458187169d11b61e980f708da0d0c257c22f0382081414182570a820aac0e58171169d11b61e980f7068611b425f8343056608bc59986cb0382054c1028b3b040e00045ee83e904be14cc150828b0a7214f45a7822102b612bc09784830bb2175c2b186030bde0eb4597850b0eb512fe07788a488db0d0c077887906860acc455822f16661b2c0e08153040a2cec000802b17ba0f6c1f4825f0ea61f1429982a105160b9c1b1853d169e088425784830c0e0eb42b143d381ee226c1e9834301de1176452849d116d0f4e1a1887b07a6071e11781c688a32a240e9805315fa07dc54d800c81ef03dc462444d88421412206c21d079a103207bc0f70817126c45b40f781ee0ece46284a1114903de07b88b084d300bc5b740f791360d0c07b887b1156102c13483b31186206c45e88c70ae200bc1578b6b017618a43f6846d009e068c3c343b3890e0eca20ec07104a6064a205c2af170e21ec1a180f7083a22ac2428b35005e069c40883e714ee251423d8893103606343c3844d06f22bb40828132831b0cbc0ce8a39031a17cc205444d855e01344d28132883b12141d9c81b026626fc397844115c903de458841d0a9a21ec45589a707661cd439b889d1182232407b8387112d0ece43d89a7083a22ac1d9838708990ece4d383b31155107643d88b11136121c4be83d3934e09a613488aa87670e1c4d3826984d222f21c3c4cb07ee2a144f981c687031974155866508f507b659a8487130a069c4e5866107ce2aec23d838f097a05c40f6435188f60bcc16d43438062221a13cc39f04f20c5e24983d3043a116c2e18bc50a4108ce1e9823306a226da018c03116cd0c5642484290b1d0aee23a8471085e0d0a111c66907d62c5c1d383bd0e8e1174175415d84461f9a018ca2902ba00c2141c6fd0409088e05d881482bb12240ae88b082fb12240aecbeb0cf905262448beb040208142e0817c826702ec3f640319452226c018867b044600c64588149006219540bf83eb07560e9c5ac8747075a1d3c23982df02660a0c15d85390c0217bc45e88c30a0e231a0a4c14902ba19ec111c0310caa0b7418a415d8cfe22c20a4c0310caa05240bf82dd1161052632a803110f605fc45883eb164e054c1d38b5904460eb42d8874f05be0aec2fe88930eb21f1c1c3815d02910b761f583ab074e2d643a382dd0e9e17dc239802906210c56252849f114100c6514803082ff1294452403196ce00c445840f7865a03dc301860f0e560ae418a831707660ed41c08451083900c601886551156269c43d84bf117a162c44d88ab08fa071c0bf852f12a9162e455889b0a9a162a25fc54d12fa12fc44d858b9126230c39687310c8112fe4d388bc82ff0fdc4cb4031806222c206ec4bf073213fa018c8ab0caa0acc4d3848712fa171443d848315ea19842c6803101ba05fc44d82698cce224a0bfc6710fd500c61598853148a09a4184817f08e60e341c9839b03d619ac1e681150b16027401180590061171624382b309060fac5be855d075515de15f85768b131fbc05d881c8ab70a8c4c6416181b20f2c4f780290b122d0c1f381610ab515de1e586810c8d0afe06c83cb0c8e291c1d383e7085d09261e482bf146a0b0422c8bb4836b0bbc2448849079215dc50e81b50581049e09385c504922932345c2ad142105ee1e48a3516260ddc0bd46898cf222ca1c5c38b09d919a63348a348d0f0ab424789768d0b0a2412f82a504611a0e1d486818d6e0e9a33fc2b3170d19f63f680bb103519ee24f88ac8cf3030c40e46778186204a33ac04d1349199e196819f0e0a117c20c831685b700b433382da8bf31d0445e425d92fa09740ea85f88ce7126c456467181762062320c64101ed173e15787408b2722f407c8892889b226407c888a827b2e940d9813c86d726140f64241802e25620a3c2ad0a7a15d44298bd5054208ec12081470a66173c1b5859282fb281c226853d02f911360a3844c82fb1504110406b802605f4576806b101e26c40488baa8cdf122c24141fd82da2e9410d86dd175a04f4101801903fa1cca13bc01d04ed054e1d5820509e614da01ac153006a2ac2336c84915d1158e1d482990ac6110c217455f80a6192a226c533051e157c2268bdc8cd72d941d484410aae10ba06ec21d00220372334c3eb07ce0f8424983c906ee0e2c23d466786e20b62332c2f309f61302331cb3f0e8d04e610d84950e320a1c09c814f04de080a11ec20104060a24118823b047a2812330c42114c1197e241855d05d5112e1ed8a3480df112c037810e8cbb0aac0b8823081cf1164073465b88ba14da2cfc4590e0107ee2cf83e103f5189e230847906d20fd21b8c3e106e113a617a847a85d714c44368536850714c414183aa85870bac1b287d10c4e0b0a198c4e90662139a32ccab90846)))) (q (q (q (ReplayFast.packedGroup 6 0xbc0c482b300b212140598a65096612dc1e283fd0a410396060882a80b3016446d40b3816612d427b87ce8167121427384bb0ffa06dc5de4059849e00bc0c48313099e2c7c25884ad02aa1e5c0ed81e904be134c47440158626001c059802f102208ac11381a707ce0f84077818902362aec1bc8ae106ba0e441c78ae507520054281845314f201240ad816f02e6195c101824d04de0a1c20483a0802b2b941d4802f102208ac11381a707c2039400a844507b206e44f584e700b2160c13d807e81cb00bc408822b01de03941b7844481cb03943cb81db03d22ce2072c46b01ca0a9c0f88b388237069c1f0802f102203bc1898007016609cc1f3811b0a0605ec22982f508f60fcc1e285190742199c48f411b823600bc408822b044e069c1f383e103120c4c18882f105ea111423d83bb8372291c1f984e6862300bc408822b034e0f84077818906260c441b7c577031d0c46188844482370eec08d41b98ffa06dc0dc81e906dd0fce2208bc307510c46188847708be11ac07281f1054e0fca22fc31108ee1e5c0ed81e907e7160c58640b3805e20441158227034e0f9c1f080ef03120c4c159841901660b4c1bc8ae106ba0e3c57283a908ba13d41f987d3163111762438575128a12f4267850f0cba1ff427343f3805e20441158227034e0f84077819307b22514260815b0cba08545398203049a27240cf819d07e502ce18980ef005e20441158227034e0f9c1f0818905660b6457682f3163211ec52380b3090e15d453083c5099e110429086db0a2a12cc1fec1550c12139a059c1930166041606088728167291c408822b044e062412788f9020a0f1c28281070166110c32e825f01b6055410381c5174e18241fe84bb17be0fca229cb190c2e063a223c0bb1015111624c84cf163d10ae46d86f311d11066017841882eb151c532817514b510665118a1d07ce2b841ae8379071e09b4093436986d2287a208c0c1000d0fde05e87da86a30f9c1a843df88a6140440343dd91f2001a1cac66113960b6a01ec03d08320e521ebc327000d0f560168a0e87a70ab44b443a38182216a1cacba30c1618442e985a9079d094e062800680e301c41298006869326fc2d1840d08b608741d141e5879607941a484ec8717123c5f54253894a030447c825300e20e2c1c9c49f10c90e2e06086df064e051442a89a710d60974426866710890976325842b04b90dc64d384890b4a0bbc1c583c9077a049c2e884fb072a28bc509800114390d0e1f58b1715820e9c23c87290bed058e3eb87e102c60fac4f74327818221620b1c029162e0fac0b183d5074d0c6e05e80c10fb10c5e4a180f9128d0c1e24482c083bf0ccc2d6407183be01c443d42bf818220920efc0710182209a01bc4c9056215d44d3803680e3077c0a0830700e222c20efc30700e20c5c45884270992127c1d583a91502100c001889b057e15442fa81df116d0c5e0388307062e22c43c3849f033a109c15883a9075a117c45b83330bf10c5e0388307062e26bc44943179586223a187c0c310890c1e514839f00e2031452f42c9884e2c4a15fc335088a0cf42138b131542155413cc463152d01c6252807084a70304062885e80e3031403842338946127c4a34025804a193a0dac42707560ea420184c90706000c19e85670af100de52a8aa1084e132458b83e7006d05c65b88aa107ce109c58b8a5509920ac4080851307ee2f0c26f83650aa101c603880c110bd01c615884c900e215d421389a7140e2a8452a8171064e2c5c01bc037088e15ac2b4856482e329541d689af02821e2c49589190f52243c199845e821303044224071893e010e0608864807b0674197845e800f0d0c0388043007a05240b88109045e001c0138810800f08bc3658201040a0a0c0038001048a144412b81cb169e2a5423e864d05920e4c208830e82e30d0c142803c82930d0c01e8109095e010a01ec03d029201c4084857702e100f61a180710086042401e817d036a128446241b58cee227a0bec17d00e1064e2a38a65048a08020aec2ab04a62efc0c9406f95fa274c1b481350d762a2201ec02f143a288c230803d00de0de40238a2c807b00bc50e8a2308c21204263803d008e049a084c0430686071c03880430212132c5038149829227d424d8678829319cc459410989961944345838680df00bc0938a23143a0e3c55a4043945204240218071068601bc4584109945222c40388043068608bc3658b3315ea07040a482050cda00ac12d85610c8e0884154837503b62d3a037c22f02920f4a021ca2900de010c03888b10d060f2c33e406f808601c40378689057e1622037c34300e201bc084839f02ba11740178a2309120bbc0fa83df143a0f5c00d846107e211d45738a1482bb010c0388279021301bc02180710686102c084802f024e287439c859d08d50426023831702b901be038834300de117401781f513fd01be0218071068601bc084840a82e311b405d84be8213123c0178a2305de287427a846106f20424160834d06e222c2084c02f05de288c5738587076101be119815d008f06d4334404380e2010c45580470cf1010e03888ab00861a1c037888f116603e4457406f8d0e01bc2c9849d117501be36f8589008f1a1c2c94043808601c445588a7111a1a1c07c88a280870d0c0388687005e01bc1ee888e802b) (ReplayFast.packedGroup 6 0xb0c183812105b505c600a802d00860db41be82d907ce1662085c01f03ca042a099c3250dc625cc19b8423051a15b41f082d6806f00540168036824f107c2cb4121869a049a01bc03711a503be2628120808b00b41b4403787ce0f8400a84e905b500be04a8048802b06c401b8171008a206c00a80ef026500560d8803702e20054022802f06aa053c09941b1808a05c401b81b101de23e20d8c03702e20054022802f06aa053c47c403782e200540a2804507d62de401b8b17074e1b7420f842303620cd42fb8ac082e305c400a4247848e25c2119c0bd1155088618d88aa802b005419388aa83ab126c49a414584de0c841d783aa808b0884119803703aa01140a280c10ca909d6060889283ab0884119829f1076069c59a827507ce11ec146850512cd00de01b83eb162e0e9c20f81b10e9e17dc0ea429f8b36069c59a80c107ce09d423d828d0a0a04ca13ac36505e62aea119c29f04660bac1c9423384660a7c13a822106220fac58b8423066a294a175c69b0182127c45b42338a4608cc14f883b0946166a14fc02f0d960a7c46280c110e10a7e01786cb053e2e24432429f8182102a13ac1710441088e0608832844300541eb41d585e60a320dfc9ad0975053e13b80ef005e03ac0c2413b93c609dc10c844d092207541008a85021e04ec0df814f12ea26444b0823083db08c44ce417d8d0a05d610085c104420a8412f41498756198c1d3410b889a0f2c32383a70532042c1f08123054a25c209dc219003a10d410040318e32086c24a8203051208c41528bc7173d0056189803102ea00545bc83eb055e0eac1d386dd02760dc424b83bd0cbd04ee5bc86dd055e18540a482ea802b04ec0188015103605f449f41b98182231209dc015006204ec0bec277091604a4251817d035b030403a417d893e21f20bac031062605f40f681748353126c432417d802a00c4022814501de04ee05d80c10fd903be10c850d003a08041448231054a0dd41ad813b04be007410c81a901ad00c600a803100e203ba018c313006205d40d6817d0f8506b6018831302ea00c42d28015035a213415783eb06261474196800716b2088c2ff84ab03722574439417d862605f20d7c22910e105f6060817c82a7030441441438182054a077c1ad104d02ce24c861e80630054022801506260514060803080eb128c24f8868808b128c438404388ea11c41f0829e802b01d40178811044e08ac00a804313c6059c0aa8b5b0166004c02284e08167010c03a802f01de02cc0c28275028606bc236414380ea010c017818501de02cc0a1427580ea010c017818501de02cc0a183f708d905ce113822b050e09d41554045805e204411581a707ce0f84324844d02e6011423d404380ea03bc0218b89035b0c4c20840438626001c0598042802b01d40178811044e08ac07780b3002a04dc0d6818f171202cc03a80ef005e20441158227002a04dc0a181ad830a086428689fd04d6097a09bc137035a0aaa00ac31300ea03bc00a800701822e22114c0bb101906be05e849b0fc1054e05e87e0828702ec06084be80eb0d3c1a48313069e050c1f5815304520e9c58b8af5055e0dbc26186870c2a120c1a18007049619241e087430aa60aac03a84f90a3a0cac19784e7035e023a1b7c31301660d3c0a182eb11be294a175c3eb074e2c5c157834307820bac2ae84f30906143424c43498692294a1aeca3106210d4641b80c111090d3e059831302ea050a19ac3a70892168c1e0854b158e0baa16ac3cd0b460f8416a414384ba050a188c889018220f216ec49104ee294a16ac40d03fe08745c2425d8936241a111c3a713b60b520bac22305b9050e47e80b38166050c39f848b04ee1fca0a1c48b055e05b459a802f028605545668b7903fa2e942418175128a12ec53a8213174d07b62d2814996f2122c13b86dd068501ae00c86dc801b0abc014801300d60032059c4a7002a269c05980ef04ba052419a8311105207b41c380f910410cd64d3831306e2213c0f6838701f22102188c14904ba03bc4d3826903da0e1c422425d834e0f9c07789a7005e2cd4189814903da064c4088985000e089c05e87dd0c9211341c04149862603040a440b3894e00544d3831306e20c440608839103e0974059810486230c4c0a4413982da04e2186c3bd0af109262498248847708ec32e407b803601ea17ac1890b990b1e1e4837683d707ac186411188aa04420fdc46f07e505d60ba8544836b123c0da418383f6060a0e8c3350a69072e0e881ca81d7124407542c3877a161a15fc479058d0a1e4c2834e84f70acc006408f89a2023a139c40d0e5d09be19a82c280e304a403841e987c20d42093c1270b0228bc154854683b7076c41f4015802a0c4c0218006820b03044164015802a041408dc3130235076e05d87f4820b0c4c07784190626001c18982b30182076c55d836115c22b941d483ad020a1ae430585fb109a1cac0dc41db81820acc16f8105083621344a881b9908a2e1c435416f81761fda00ac313002a046e00380e5818220ea059c6670e8501660608838802b0c4c0038015057e039402c81a705a60d8401788110456089c1f380ef03120c4c159841906f22b841ae838f15ca0ea41d6845d09ea10aa02cc02f102208ac11380ef034e0f9c1f082d9143a0bcc23d8a4707e60f9c1f082f308f6)) (q (ReplayFast.packedGroup 6 0x94c01586cb099204cc01586cb01ee05cc4084101833e169c09540ef8942248204dc525125901fe250891680a7128449c4029821a0adc03f401f80560f7c515812f0482007c528809b00a600a44e9810715f9026e48986cb12661ed4017801503ea247200fc12f07be0904515802b16c61c9c02a80ef06da0df400f80111576040416f842d01ee02e4579809b0d76071452d814502b6050c3cc89111216146c0ef41078386041a097ca2b124e00ac365812e820f014c0e9802b08d2211c09a810713a9054e061885a829f1284438414591aa235c3c6824311c5050e17a89cc8277014c0e9802b13a62bf454c822b03d60572099c4a1093a251a097c4a11281049e0df84bc815f11e418180af164a0122085c489008a0bbc1ea80d3080e0ec2083c4730229040655d842d15ad013e266804e81f700ac36540db856213144bd40018006000442b8293014103662498bea8167124c23c82ff0a86034a03dc20100f60a0a055c53d0df901ce19e84290c2601ca037c05100dd02460ba820480f7081c29c850880eb0f0432c407384da1052037c33f003601ec0e68328809f0f2424981d10cb1011e262805505da0d04192404389962a2a01fc00d0f3a09a43d94037801a1fec1348804806300c44c5402f865e00ba016c2f1001a28cc55d8461057e0fc2014c02d005100c6307861880530abc4a5802915fa274c228803f0d7628ca017c3a513c2056c2f283e508d500b617d817701562c9c17d802f15d9009624f893a802b2e0c4a0400d802a00b459b800d028a011c0188025035d00c60c78025802a00b400685a1028a2fac0b080d90c8e123c085827e801b005401682af006e010c46983e703d211dc03980530abe2e1c00680250ab201bc24580310201009601b8171000e03ec0128142801b00dc0b880fb001a001c1d1803702e2003403980150c46001c1578b8701f6009401682cb05ee030441481630efe09544374025855e00dc0398b87002a014c01688d303d211dc0fd83e70086013c13983c70a0a00940c984430ada08ec06d82d304020814069820f04ae11f40cb8a5d08d101ce07d887101f608a401b8015005a234c0f48043089a01cc11888110456091c08381a880e700dc00a802d11a607a4282841702e204ec00380fb055e2bb417d81e5004a00441b08091047a26c4103815b12720c6430585d3025e054a01bc0fb035e03ec00a803700e600b402982af12d604cc0d381ba806f03ec01b813b035d00de07d80b3006e01d424f8446806f00dc00a802d029e0db457181270c35053e0d680b3806e03ec059818d029d02ce07d800701822e244344037816600541578037044601542ca802502f9088e07d80370377053c0d6c1ad000d053e12e88fe816703ec16a81ae806f00dc059413b802a00b415785590276053a07dc4a301f50406111856c80df0f9c00a82af15f600b42ac81d306a601bc27e89d081f703ec0808015005a0abc245827711a6010c24181e908ee06ec5294101820203ec00a802d055e15640a7818f8936063a080c015005a0abc07d8559020204ec529422385a6064c069413b803a04ea0ddc48b174a05b439981bb03fa151c25d81d70556084c53a4121974a08ac09b410193c62e944c281bb055503ee2518239020201cc0998121002a07a4003847707ce03ec137823b044509be0f28b7e81f701cc00380150abe0abc5c3805301f608ec07240fb802a00b41578623004a2bb40f2836111a209bc35c860b089e16cc3f9890101f61fe2137c7950fea240c12ac94f0b7a277211cc4a3047204040398133002a04840f4847707ce001c3a1823b802a00b4029827b03a60d4c57e84fd012e08ac11d841d026908e60808073026604840f28a3682670054016855f07560e9c21e84308243128c08081a706b901ce00a802d00a609ec1b68aab12de04cc26a842308ae0a5c5e68073072e048429341a7802a00b415783530d761142080c4a30201049e23b8015005a09041e385050ada110c0018298820308e40d381270202005401688d303d2294c118c477002a00b412083c70a0a110c14c800301b61704102845700ee097c04b82a30171036e5a486bb01b6083c11882a3052202e404b4239824e069c00a802d11a607a40b880431022091c11581a9020e0f720f6c487078a085c2904101802a00b446981e908ee07ec1f38043134e0e54210844d03260fe412a8259035207b41548375020211f44cd41a9805a2044113823b0556073c23541a7824e069c0d4417d82fa08e20d4c4110351069e1ae818d802a00b4571836d034e2b5c23b8404826704cc00a412789460054311812702e207943c988ef11ee2adc0c688d083cb0bec5768b27002a188c017c02d102205dc54f8987138e00ba093c015024e0794099c055098a04ca0f2c127006e23dc093803703ca23b4137829f031b0054016818c853f126c467426f824e00dc47541e5802a049c01b86230f2500de00a802d034e20445e48ad9006e0f9c113822b08ee0eea093c35d01670054059803700aa0db409340b3802a00b415781a710222f2401b8227045611dc0fd82ab03ca02cc210825483cb195c1e28384824300540298121005a0db42668adb0dc610fc211835f015e0a5a023c371008d04ce00a802d06da04ca0d8c847012d04861e98014808f011c00a802d008601141778a0f143a) (ReplayFast.packedGroup 6 0xb04000839b004901e600f83c907520e9c22c8315000a1534006817b049210bc15d8bd6804b045c04580cb010d00861e483a9074e124c290851f04060804080840701ce069411f852d01da152200fc02507920ea41d380050a9a212400686cb003e1ada00dc0d9001a200c1e483a9074e116401080050a9a124c424800d003600943658057006203dc1fa8479148a101c1248b77097100961e483a9074e11640068079004a0fd203cc021062a124c0a3853d028500961e483a9003e0e9c22c80050a9a1a8a00fc0730166007a00dc0d9093a2022002c3c9001a001400d802516260e9c01081710d6d009607c8613003610a424983c910922c4c1d38021063a108c18f805700f20b0200fc4930792007c07c401b804a03640ed8005804a0f2406c80e1000a0b7c322805714a5001607082c9024a038408180e1012a001419580d9001a04b452b400581c202541648005079203640068433146a2c4c316801b07b6105c003805711ee03ac1b182d112ae0c62096c99906c618342f1844b05a1049647b81038042015a070c467079210a44248b13074e198421280e1132a01e603c829681d723cc3c887f103362332070c493085216541e482c10cc200140708849162607cc2128296804b00940a9800d094a24ba072cabf0131029e5c68102814b0fbc096404782b2015a005c1a116ae0af42ff85b709562204052818b117e029c200827d13b100264a680e5001600240d582b301d60394012804681cb0314158800705660394075c47f024a0052022c2130436011412d80eb040904f623c8547151901ae10d816d0e6629c4035819082731c6409c822b0279059e11681b6808b05b4022414d94fa015a0a1c3c9146a2c4c17e85190202167a090ca091656151a08bc00d02861f2402b8121029a080410285c1022e1f2a0a6c1430f92003411787ca8243015c0a681210e31050e0068142829b025406180c50f91030e02b81fd092a1c6410d82090456080c4da851f04be15ec2c840b7974a05ac01380c3141a086405b411784b603ae08b828f02ce2d3a04ac14d00ae00743e04045974a1b2c1178b33169e2eb41028117006a096a00ec9e3174a261400e8277043202540bc80ea800712240018044829b01c43e440c382d62b1205fc8310182220a04bcbeb14a5011e02387f2812b2e940c2801d0c7e08640a680c2808f02fc47d403b802a015c02a8383083e108c023840f148a00ac13d881109fa025c01d809502a9025e01580970296012205bcb5d15d602dc4e2417d89222e940d98a0c82eb015c0138811179205ca0b8c0fb00ad04ee09d805682df109c00683ab14aa100c1fa846f04f101d632c8075078e11ec1468bee825b23d45a588f080fb04b403e4103949e241a06fc3e309dd031608180df001a0312081c0df001a1dba06fc4a50db1005e144801701be040c12f41618a560ee2008c1ff02c2185c2d180111691058e2f285d9079d058622d821d04e60f340ca40ed868e0d2a038c071004a0202049c205040614b410b8bc70a3100e601c8092816f11e407640938032024c5688acf12e6256405b40d785622b72012c0d7004a19f206bc0c1017a035a0afcb77097904fe0068744816b006424580b5041a04fa0a4c15d001a1adc0a4415d87522cfc09b4145801a2f3a022c1b5008a295206bc0250fbd008601082cc8007000c54040c381ae2e544ba409382ba0d544b9809315a10096012827709160512012c2770916009413b848b018505764b98ad115a62c520a9c0710101051600683ee8187030c1c94143894a1f3209cc16b027103be077891880df00340374137801a2af2097c57d03d904365d281368217003451e4107829e215204dc1330135040623b81fa807f04a401f4015802a015a07cc2b30d79015e040803f80ae00fc59840578f8600fe02b810d01f20404117810b10361274083886510d6036c4d38859007e21ca085c10100ae04340858845095e2682080c057029e043202bc0f9025e015c208822f040a093459982e9040e104c0e0818915020a0c12f824505460a2c5a7815b030e040406d80c11179015e20880f9025e2ccc1748a8100ae09d2097c1b90942043608680f90257003442a410d81f2030400688a4807f0d8c117803f12b6182c0e285d3169e2d34100410b838e2112083c205020e080202bc22f00ae066426682830402081412281cb152a2d3a083c207049a1ba207cc76f018b03145d4405385662802022c3c3084e2a8413c830c808714f428c815f178d00fe1b186b8806f05bc4224031856615d2017c4a1129100b60298922803f0c741a5828c802b007c083802d00620a142e78014805b00b400f810717c6010c157802b0062011407c89111262246c017803f009a269442e80bb006d03e6018801f020e010c4898045006200b400f810717c624cc134891c808b2394018c107003e2f8c129402d820e0a140868107003e010c4898107021a042c097812b005a1dac42e402d803e041c5f1802d0eda007c0838be3005a26a4015819f139a011407c89ed0baa12ac5b681c508d604d4375836100621ed207cc0f9127904be086801f020e2f8c499412b821a007c083804317c6235447088e3050a03e4473410d820e0a1400f810717c6010c085810d061e0c5c0618b88821b07540a9410b8056042a083c1070ed6217c083ca19003e))) (q (q (ReplayFast.packedGroup 6 0x18c427585e90bd616bc2ef85ab07721284062853b03920b3c06880950176032c0b28225046e0a7408c811f0119005e005833300220e7c00b8b290c5218ac30185a9057222fc17182630031005e13381a1066600a44408017003a145a014c267066616dc2ff82b9003b0b8c00cc0cf0872058200bc2670872127420086370b96033c07f400b83420ccc00882bd16ae17f42ff86050c06178c2db84ab0bda176c440806500d22c6c45f8b2903ce0e24133843b04fa1284062849d0802002c31a862f0c6e18e431880a90bd6172c2ef85ab011203fc05d80cd019208945f481650bce14ec1fd83ff05a1004625080190022005c02280c110e9005e00c80450032005c02d82b5002601dc06080bd10de1f844c281a106660054226801d0c9202dc0b7810f037a0d6404940198182038200bc0770211004600b801100ee12940824011849e031402d8019117e17842ee8b290ae224140088a52803303140098058802f0304022814e802700e401f8019002e023c02281390102017403081630b7600b402e8019002e023c0228139010206740028029006601dc061802b091a131402a87e30076004c195806701460a5a030c039005200643d784c50062018c3dc403f802e0064002808f008a04e4014803300ee030c011863307b900a600b8039044200640198077002e023c0618009008a04e406b802900c208ac0db4039802e023c022801902720c4c1ee40178032005c0084019818a00cc03b8019008a00fc03988f7098a014458a834512e600e406b8423083e026c03a8091045a06dc0ab84e704960e3c55380df0a6101d600c8045018a01cc47b803f162a107c04d80770066035c4b980db00ea11e41c7854b052a059c1414073818a006402280730252046a039c019018a011416e8080807f01cc0528019008a0174062803f11ee020401e88ef0716294a039c019008a01ca070c0c5107500fe00c8045018a036c01f849d06a1029600c8045018a0b7200cc00d0032029407740d785420a9412f8af8814b0e2c01f80a5018f128440640a58176053a047c0c514a5018e24e803e80271314009805700761d5a00cc03f001a0acc250808f0266029c242814f014a2e9400c8062814b015c00f86750451023e01f84a100ba0acc09987bf090a120c0a784c5005a00f405d808104ee2032039c0c50f25009e03b88ea802705f4009816b004e075c5db406382da0c0439084dd024d017603b8109112500de03b8036807f031401f4017806601dc22d821d03fe0f3400b403f80c601cc01f805b0566023c02b801f001219d402e8061044e08ac0db802904660382014c48d098a0d140ab80310052139202ec057003e0acc33a89a9009a0114019807700ba02440ae84c5068a25cc113822b083e06dc04d815709ce0cc424282b708d1026e01986530302080a047c03f00e601142488277027200e4047406380e600fc022831300c6124413b8139011f044c02e406380e600fc02b800d003e0acc33a871680c3007c02b803300ee08042e082050422039c12f855b02a100fe0398045007e0c4c0308063000e04fc1c58077001a243c00687a90102003401e80ee80c7080c0198077040208ac12f826b008a124413b81390c420172030c073007e0c4c02282b300c212142418063174a09dc09c816d00ba049c26e86f480c70184039800d00ae007c07b8aef102208ac15582150e2d0186039805f808a003404d405d80660522029c46514fe04da022c6cb045e2ccc022801e807f003401f88ab01ae015c07d83b2805b0034016403f807e0034040849104ee1c5a01fc00d007e03ec060810680671a1c26182b3124a00cc00682b30e820292025c00702821e02019c05701f62614524801f00ae130c4088033039e05ca019c2b30986007c40882270906092c029898500ae16540038083134e1534268800d02aa05d40b9830b03ba0a9c0f581f103f207dc02680f1011e045409b80ed013a1084091837306ae0dfc23c80790c4e139c4b880c703020a0402e86a900c2012c019805f01ea1aca019c6ef0dc21bc436786a501c600cc074406180c6018434c86a70d5a1abc08e823504c212a431a405d850229bc02e86e50d561be437b845504e1017607e805d0d3e1b1435a81110d8503c62328aa3013903b62ca8115026e0274210812306ae1ac438e86fb00ba1b1a075c1b10141039e0e781d70555038600682b30f4619d440040d9818203144178667107102fe04e80b788ca0452059c00d0db101de0598077094a04aa059c0c100ee00340bf409583460344067813114421fe2049c70301e61bb2045c4f3051e2e041d5408797de0fa432d407988e611e40a2407780ee1a6c086822b04ae081203bc13b0d35006e00d848b02da049c5cb813d0c39006e245801b155e2e5c5464073801a02fa035c3bf0a3e101c1d3401b82d2006a009c013016d013e23e815e804b2eb403540218012053200ac45b03fe076400a82b3003e004433a8056803f00ac02b401b955e12ea002c01b000a013c03c4005803e008410b83c9074e00142a6849316e60b1c2c2807302f5006e00f8849001a006c365809a8037006c0398078803700142a68493055a120c26783c9003e0e9c2498021042e00142a68bc716e60ea40498a7f055a146424185230a5a14a420380d9062a03c400d82cd08b20c7c32c833b00ee) (ReplayFast.packedGroup 5 0x18cc02a82ed004602645e680ad02960c2402740018032011400b820300a608ac113801b00ae03dc143801f0166020400682b302420004012800702b605dc10f802d00662a8c1b9805501d619d4250802b01dd001e23e801900ae03dc00f80450566001c00e847708e601e409b842f0cea00d2003c01900ae03dc0598045001a00840178007002203ba017c47d0032004c02a83d1070601e401c828c802f08ac1138019008a006c02b80f7055602cc03b82170002005c03f4001808a089c09080190036015c07b801f0456004c006848900da000200bc045044e08ac00c801b00ae03dc155821702420854040800d004a005c077402180420be200bc0130032011403c84ff02ba02cc017801d0982008418282f9051a005a017c15b02ee1284015c02f018e082c3b84025808a089c09080190036015c07b801f0456004c0128177005500e627f8a45098100de00c8177153e01b4010822b044e03dc155801300ee121c01880150cae04bc1b58bd1015e01ac26780410fc611ea000c5a1004a087c00080b9016e11a4019805503de042a000c0190912004c23982fd026e0a6c25c82c5145e000201ac05506ce03941f6401d8032004c00684ff003a1302019c09d0142013409a402d88ee11cc09b842f016e0d9c5e6402b824200640098025043e00ac06984b9071e0e7405f402b801a2914184838d073611cc4f4402581ba049a00dc019002600342458a7d02da0094093812100362a3437a8399003900a6023820d006900765228308803302cc062849d00be0d4200bc00b002600f425089368017005c06281a100160ccc0088013093a00641d683b5076e0ea41d3801d163622fc126827d040a00a42db85bb0bfe18a415c8b2909b20b842b8857303c62892014c27d0342140c440806903c2098c07f85c70bd217c40e4825101060214044854d0ae22a4c2bf871103061c3200ec1a1066617942f085bb0bba22040348b2909b210042b985c88033127400b81a100160ccc00882bd16ae17fc2db84ab0bda22040348b1b117e2ca4200826704fa15c450d4017802201dc252887f008a128444b400b80ee002c48a801700160f3401b40178016004400c849d002d0066199801d0572002c2ff8019094a17b40088029090e068c48684db040e15ba014c07710fe07f443b401d8016006400e82e500160ea400880130566005c24380290086155c2ba402980ee01fa00ec2e50016004403b8019002e2d9403f4019802201dc44a401780ee2242005c333073e0684005801709c601a417382e305c20b942da85b90b7616fc2f28629163622fc59484d909ae099413e843703c613c431786370c72)) (q (ReplayFast.packedGroup 3 0x23dc48088eb0cce23ba001c0b3094a0004009800d1202001448280030a9a15c4053807b0166000410280030a9a022c0098901000a241400680a70a6e0f6c00c85330a7e021c03b88eb049a080431d863d0bc612ac31288bf0a9e1e4c20b806f00a20ce41d488ef064603541b082d105be0b9c3b48009001e0dec59e80b1013e002a001c005003224240a08003000d00160008205003200340028007028202ac0534001818a0002005c07d00910006000869a800f02cc009890111de002c3c940018032004c03b800d008a08ac113801b00ae007c07b82ab002e080c1438053000200142438031002a00dc097806b099e) (ReplayFast.packedGroup 2 0x515876f003200041028201005200640018489000a01c404b400380260014038800311ee000410282590b820064013800700b602d402580d90101001e0028071000d001600980770006133c00c8a07002601dc00184cf01660064159866f094a0204009800300ee)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16798 : (runProg 6 (evenMask 217) (s16798,get4 s16798 0) p16798).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h9 h50 h51 h55 h75 h77 h89 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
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
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u57 := (R u51 (R u49 Z2496 49) 51)
  have u115 := (R u51 Z2575 51)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s16798 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z7257,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R u48 Z2261 48),Z3637⟩,⟨⟨Z299,(R Z7413 u77 77),Z299,Z299⟩,(R u32 Z1576 32),(R u113 Z2516 113),Z4568⟩,⟨⟨Z697,(R (R Z7623 u55 55) u119 119),Z697,Z697⟩,Z1860,(R Z2891 u119 119),Z5202⟩,⟨Z1038,(R u48 Z2035 48),Z3206,(R Z6933 u77 77)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7308 u75 75),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1359,Z2327,Z3761⟩,⟨⟨Z352,(R Z7455 u77 77),Z352,Z352⟩,(R u96 Z1644 96),(R u51 (R u49 Z2589 49) 51),Z4743⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z7764 u55 55) u119 119),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z1918,(R Z2997 u121 121),Z5666⟩,⟨Z1105,Z2084,(R u112 (R u96 Z3306 96) 112),Z6996⟩⟩,⟨⟨⟨Z188,(R Z7333 u75 75),Z188,Z188⟩,(R u96 Z1450 96),(R u112 Z2377 112),Z3854⟩,⟨⟨(R u9 (R u1 Z417 1) 9),(R Z7481 u77 77),(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,Z1759,(R Z2679 u115 115),Z4842⟩,⟨⟨(R Z933 u81 81),(R (R Z7828 u55 55) u119 119),(R Z933 u81 81),(R Z933 u81 81)⟩,Z1958,Z3087,(R (R Z6638 u55 55) u119 119)⟩,⟨Z1146,Z2166,Z3394,(R (R Z7049 u55 55) u119 119)⟩⟩,⟨⟨⟨Z263,(R Z7381 u75 75),Z263,Z263⟩,(R u32 Z1521 32),(R u112 Z2432 112),Z4100⟩,⟨⟨Z518,Z7539,Z518,Z518⟩,Z1819,Z2781,Z5058⟩,⟨Z999,Z1977,Z3147,Z6800⟩,⟨(R u32 Z1209 32),Z2217,Z3517,(R Z7186 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7279 u55 55) u119 119),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1325,(R u112 Z2275 112),Z3644⟩,⟨⟨Z310,(R Z7421 u77 77),Z310,Z310⟩,(R u96 Z1599 96),(R u113 Z2551 113),Z4600⟩,⟨⟨(R Z718 u77 77),(R (R Z7629 u55 55) u119 119),(R Z718 u77 77),(R Z718 u77 77)⟩,Z1866,(R (R Z2968 u50 50) u57 57),Z5248⟩,⟨Z1042,(R u48 Z2050 48),(R Z3235 u55 55),(R Z6944 u77 77)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z7318 u75 75),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u89 Z1390 89),Z2342,Z3816⟩,⟨⟨Z378,(R Z7461 u77 77),Z378,Z378⟩,(R u96 Z1652 96),Z2645,Z4758⟩,⟨⟨Z883,(R (R Z7783 u55 55) u119 119),Z883,Z883⟩,Z1923,Z3031,(R (R (R Z6278 u55 55) u75 75) u119 119)⟩,⟨Z1127,(R (R Z2134 u73 73) u121 121),Z3328,(R (R Z7005 u55 55) u119 119)⟩⟩,⟨⟨⟨Z192,(R Z7353 u75 75),Z192,Z192⟩,(R u96 Z1457 96),(R u112 Z2387 112),Z3868⟩,⟨⟨(R u9 Z460 9),(R Z7486 u77 77),(R u9 Z460 9),(R u9 Z460 9)⟩,Z1763,(R u113 Z2724 113),Z4876⟩,⟨⟨(R (R Z957 u3 3) u17 17),(R (R Z7849 u55 55) u119 119),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,Z1963,Z3103,(R Z6715 u75 75)⟩,⟨(R Z1173 u55 55),Z2170,Z3455,(R (R Z7103 u55 55) u119 119)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z7386 u75 75),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R u96 Z1546 96),(R u112 Z2436 112),Z4144⟩,⟨⟨Z590,(R (R Z7557 u55 55) u119 119),Z590,Z590⟩,Z1834,Z2785,Z5091⟩,⟨Z1017,Z2010,(R Z3154 u121 121),(R (R Z6814 u55 55) u119 119)⟩,⟨(R u96 Z1229 96),Z2227,Z3536,(R Z7196 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z7297 u75 75) u77 77),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u89 Z1337 89),(R u112 Z2285 112),Z3670⟩,⟨⟨Z330,(R Z7428 u77 77),Z330,Z330⟩,(R u96 Z1603 96),(R u113 Z2555 113),Z4668⟩,⟨⟨Z747,Z7668,Z747,Z747⟩,Z1870,Z2988,Z5290⟩,⟨Z1070,(R u112 Z2065 112),(R Z3259 u119 119),Z6962⟩⟩,⟨⟨⟨(R Z139 u75 75),(R Z7323 u75 75),(R Z139 u75 75),(R Z139 u75 75)⟩,(R Z1411 u75 75),(R Z2346 u77 77),Z3828⟩,⟨⟨Z392,(R (R (R Z7470 u55 55) u77 77) u119 119),Z392,Z392⟩,(R u113 (R u65 Z1704 65) 113),Z2670,Z4767⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z7798,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z1934,(R (R Z3046 u115 115) u121 121),(R (R (R Z6335 u55 55) u77 77) u119 119)⟩,⟨Z1138,Z2145,Z3339,Z7016⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z7363 u75 75),(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1489 u25 25),(R u48 Z2403 48),Z3881⟩,⟨⟨(R u9 Z469 9),(R (R Z7497 u55 55) u119 119),(R u9 Z469 9),(R u9 Z469 9)⟩,(R (R Z1787 u3 3) u33 33),Z2734,Z4909⟩,⟨(R Z983 u81 81),Z1969,Z3133,(R Z6772 u75 75)⟩,⟨Z1185,Z2180,Z3467,(R (R Z7154 u55 55) u119 119)⟩⟩,⟨⟨⟨Z285,(R (R (R Z7393 u55 55) u75 75) u119 119),Z285,Z285⟩,(R u96 Z1556 96),(R u112 Z2473 112),Z4176⟩,⟨⟨Z617,Z7599,Z617,Z617⟩,Z1848,(R Z2865 u55 55),Z5099⟩,⟨Z1022,Z2021,Z3163,(R (R Z6879 u55 55) u119 119)⟩,⟨(R u96 Z1238 96),(R Z2238 u75 75),Z3589,Z7218⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R (R Z7302 u75 75) u77 77),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u89 Z1341 89),Z2313,Z3733⟩,⟨⟨Z348,(R Z7448 u77 77),Z348,Z348⟩,(R u96 Z1607 96),Z2574,Z4733⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z7737 u55 55) u119 119),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z2993 u121 121),Z5442⟩,⟨(R Z1094 u81 81),(R u112 Z2073 112),(R u48 (R u32 Z3280 32) 48),Z6975⟩⟩,⟨⟨⟨Z173,(R Z7327 u75 75),Z173,Z173⟩,(R u96 Z1440 96),(R u48 Z2361 48),Z3832⟩,⟨⟨Z405,(R Z7476 u77 77),Z405,Z405⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z2675 u115 115),Z4802⟩,⟨⟨Z926,(R (R Z7813 u55 55) u119 119),Z926,Z926⟩,Z1954,Z3052,(R (R Z6554 u55 55) u119 119)⟩,⟨Z1142,Z2159,Z3376,(R (R Z7023 u55 55) u119 119)⟩⟩,⟨⟨⟨(R Z244 u77 77),(R (R (R Z7373 u55 55) u75 75) u119 119),(R Z244 u77 77),(R Z244 u77 77)⟩,(R u89 Z1505 89),(R u112 Z2428 112),Z4012⟩,⟨⟨(R Z507 u73 73),Z7525,(R Z507 u73 73),(R Z507 u73 73)⟩,(R Z1814 u115 115),(R (R Z2757 u50 50) u53 53),Z4929⟩,⟨(R (R Z988 u81 81) u115 115),Z1973,Z3140,(R (R (R Z6789 u55 55) u77 77) u119 119)⟩,⟨(R Z1196 u119 119),Z2188,Z3495,(R Z7180 u75 75)⟩⟩,⟨⟨⟨Z294,(R Z7402 u77 77),Z294,Z294⟩,(R u96 Z1560 96),(R u112 Z2481 112),Z4400⟩,⟨⟨(R u9 Z637 9),Z7612,(R u9 Z637 9),(R u9 Z637 9)⟩,Z1853,Z2882,Z5161⟩,⟨Z1027,(R Z2027 u119 119),Z3190,(R Z6926 u75 75)⟩,⟨(R u96 Z1245 96),(R u48 Z2243 48),Z3620,Z7235⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7261 u55 55) u119 119),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R u112 Z2269 112),Z3639⟩,⟨⟨Z300,(R Z7414 u77 77),Z300,Z300⟩,(R u32 Z1580 32),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),Z4572⟩,⟨⟨Z714,Z7626,Z714,Z714⟩,Z1863,Z2946,Z5213⟩,⟨Z1039,(R u48 Z2038 48),Z3207,(R Z6940 u77 77)⟩⟩,⟨⟨⟨Z87,(R Z7313 u75 75),Z87,Z87⟩,Z1360,Z2332,Z3763⟩,⟨⟨Z353,(R Z7456 u77 77),Z353,Z353⟩,(R u96 Z1645 96),(R u51 (R u49 Z2590 49) 51),Z4744⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z7772 u55 55) u119 119),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z1919,Z2999,Z5721⟩,⟨Z1114,Z2110,(R u112 (R u96 Z3309 96) 112),Z7001⟩⟩,⟨⟨⟨Z189,(R Z7336 u75 75),Z189,Z189⟩,(R u96 Z1451 96),(R u112 Z2378 112),Z3860⟩,⟨⟨(R u9 (R u1 Z421 1) 9),(R (R (R Z7483 u55 55) u77 77) u119 119),(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,Z1760,(R u113 Z2712 113),Z4850⟩,⟨⟨(R Z934 u81 81),(R (R Z7833 u55 55) u119 119),(R Z934 u81 81),(R Z934 u81 81)⟩,Z1959,Z3092,(R (R Z6640 u55 55) u119 119)⟩,⟨Z1147,Z2167,Z3397,(R (R (R Z7064 u55 55) u75 75) u119 119)⟩⟩,⟨⟨⟨Z267,(R Z7383 u75 75),Z267,Z267⟩,(R u32 Z1522 32),(R u112 Z2433 112),Z4104⟩,⟨⟨Z519,Z7547,Z519,Z519⟩,Z1820,Z2782,Z5061⟩,⟨Z1005,Z1990,Z3151,Z6808⟩,⟨(R u32 Z1210 32),Z2218,Z3521,(R Z7192 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z7281,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1327,(R u112 Z2279 112),Z3661⟩,⟨⟨Z320,(R Z7424 u77 77),Z320,Z320⟩,(R u96 Z1600 96),(R u113 Z2552 113),Z4624⟩,⟨⟨(R Z719 u77 77),Z7645,(R Z719 u77 77),(R Z719 u77 77)⟩,Z1867,(R (R Z2970 u50 50) u57 57),Z5271⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R u112 Z2058 112),(R Z3236 u55 55),Z6950⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z7319 u75 75),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u89 Z1397 89),(R Z2343 u77 77),Z3817⟩,⟨⟨Z380,(R (R (R Z7464 u55 55) u77 77) u119 119),Z380,Z380⟩,(R u96 Z1658 96),Z2647,Z4759⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R Z7787 u55 55) u119 119),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,Z1924,Z3032,(R (R (R Z6280 u55 55) u75 75) u119 119)⟩,⟨Z1133,(R (R Z2135 u73 73) u121 121),Z3333,Z7006⟩⟩,⟨⟨⟨Z193,(R Z7355 u75 75),Z193,Z193⟩,(R u96 Z1458 96),(R u112 Z2389 112),Z3869⟩,⟨⟨(R u9 Z463 9),Z7491,(R u9 Z463 9),(R u9 Z463 9)⟩,Z1765,(R u113 Z2725 113),Z4888⟩,⟨Z967,Z1966,Z3104,(R Z6716 u77 77)⟩,⟨Z1175,Z2171,Z3456,Z7139⟩⟩,⟨⟨⟨Z276,(R (R (R Z7388 u55 55) u75 75) u119 119),Z276,Z276⟩,(R u96 Z1547 96),(R u112 Z2437 112),Z4152⟩,⟨⟨(R Z612 u75 75),(R (R Z7574 u55 55) u119 119),(R Z612 u75 75),(R Z612 u75 75)⟩,Z1845,Z2786,Z5092⟩,⟨Z1018,Z2014,(R Z3156 u121 121),Z6842⟩,⟨(R u96 Z1232 96),Z2229,Z3572,(R Z7197 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z7298 u75 75) u77 77),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u89 Z1338 89),(R u112 Z2286 112),Z3708⟩,⟨⟨Z333,(R (R (R Z7430 u55 55) u77 77) u119 119),Z333,Z333⟩,(R u96 Z1604 96),(R u113 Z2556 113),Z4688⟩,⟨⟨Z749,(R (R Z7669 u55 55) u119 119),Z749,Z749⟩,Z1871,Z2989,Z5292⟩,⟨(R Z1089 u81 81),(R u112 Z2067 112),(R Z3261 u119 119),(R (R Z6967 u55 55) u119 119)⟩⟩,⟨⟨⟨Z159,(R Z7324 u75 75),Z159,Z159⟩,(R u32 Z1424 32),(R u48 Z2349 48),Z3829⟩,⟨⟨Z401,(R Z7472 u77 77),Z401,Z401⟩,(R u113 (R u65 Z1705 65) 113),Z2671,Z4769⟩,⟨⟨Z920,(R (R Z7799 u55 55) u119 119),Z920,Z920⟩,Z1943,(R (R Z3047 u115 115) u121 121),(R (R (R Z6336 u55 55) u77 77) u119 119)⟩,⟨Z1139,Z2150,Z3372,Z7017⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z7364 u75 75),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u89 Z1497 89),(R u48 Z2406 48),Z3884⟩,⟨⟨Z472,Z7503,Z472,Z472⟩,Z1796,Z2749,Z4915⟩,⟨(R (R Z984 u81 81) u115 115),Z1970,Z3134,(R Z6779 u77 77)⟩,⟨Z1186,Z2182,Z3488,Z7161⟩⟩,⟨⟨⟨Z286,(R (R (R Z7394 u55 55) u75 75) u119 119),Z286,Z286⟩,(R u96 Z1557 96),(R u112 Z2474 112),Z4232⟩,⟨⟨(R u9 Z619 9),Z7600,(R u9 Z619 9),(R u9 Z619 9)⟩,Z1850,Z2866,Z5101⟩,⟨Z1023,(R Z2024 u119 119),Z3176,Z6912⟩,⟨(R u96 Z1241 96),(R Z2239 u75 75),Z3613,(R (R Z7223 u55 55) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z7303 u55 55) u75 75) u77 77) u119 119),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u89 Z1342 89),Z2315,Z3756⟩,⟨⟨Z349,(R (R (R Z7449 u55 55) u77 77) u119 119),Z349,Z349⟩,(R u96 Z1608 96),(R u51 (R u49 Z2577 49) 51),Z4734⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z7749,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z1899,(R Z2994 u121 121),Z5455⟩,⟨Z1095,(R u112 Z2074 112),(R u48 (R u32 Z3283 32) 48),Z6992⟩⟩,⟨⟨⟨Z179,(R (R (R Z7328 u55 55) u75 75) u119 119),Z179,Z179⟩,(R u96 Z1444 96),(R u48 Z2364 48),Z3843⟩,⟨⟨(R u9 (R u1 Z408 1) 9),(R Z7477 u77 77),(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z2676 u115 115),Z4803⟩,⟨⟨(R Z930 u81 81),(R (R Z7819 u55 55) u119 119),(R Z930 u81 81),(R Z930 u81 81)⟩,Z1955,Z3073,(R (R Z6556 u55 55) u119 119)⟩,⟨Z1143,Z2162,Z3378,(R (R Z7027 u55 55) u119 119)⟩⟩,⟨⟨⟨Z247,(R Z7375 u75 75),Z247,Z247⟩,Z1507,(R u112 Z2429 112),Z4044⟩,⟨⟨(R Z508 u73 73),(R (R Z7527 u55 55) u119 119),(R Z508 u73 73),(R Z508 u73 73)⟩,(R Z1815 u115 115),(R (R Z2759 u50 50) u53 53),Z4940⟩,⟨Z989,Z1974,Z3141,(R Z6790 u77 77)⟩,⟨(R Z1198 u119 119),Z2189,Z3496,(R Z7182 u75 75)⟩⟩,⟨⟨⟨Z295,(R (R (R Z7407 u55 55) u77 77) u119 119),Z295,Z295⟩,(R u96 Z1561 96),(R u112 Z2487 112),Z4492⟩,⟨⟨Z676,(R (R Z7614 u55 55) u119 119),Z676,Z676⟩,Z1854,Z2885,Z5164⟩,⟨Z1028,(R Z2028 u119 119),Z3202,(R Z6927 u75 75)⟩,⟨(R u96 Z1247 96),(R u48 Z2248 48),Z3632,Z7250⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z7273,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R u112 Z2273 112),Z3641⟩,⟨⟨Z308,(R Z7417 u77 77),Z308,Z308⟩,(R u32 Z1581 32),(R u113 Z2549 113),Z4576⟩,⟨⟨Z715,(R (R Z7627 u55 55) u119 119),Z715,Z715⟩,Z1864,Z2965,Z5224⟩,⟨Z1040,(R u48 Z2041 48),Z3208,(R Z6941 u77 77)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z7314 u75 75),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1386 u25 25),Z2333,Z3810⟩,⟨⟨Z354,(R (R (R Z7457 u55 55) u77 77) u119 119),Z354,Z354⟩,(R u96 Z1648 96),(R u51 (R u49 Z2591 49) 51),Z4753⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z7776,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z1920,(R u51 Z3004 51),Z5723⟩,⟨Z1122,(R Z2130 u121 121),(R u112 (R u96 Z3310 96) 112),Z7002⟩⟩,⟨⟨⟨Z190,(R (R (R Z7339 u55 55) u75 75) u119 119),Z190,Z190⟩,(R u96 Z1452 96),(R u112 Z2385 112),Z3861⟩,⟨⟨(R u9 (R u1 Z424 1) 9),(R (R (R Z7484 u55 55) u77 77) u119 119),(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,Z1761,(R u113 Z2713 113),Z4870⟩,⟨⟨Z936,(R (R Z7837 u55 55) u119 119),Z936,Z936⟩,Z1960,Z3099,(R (R Z6658 u55 55) u119 119)⟩,⟨Z1148,Z2168,Z3434,(R Z7068 u77 77)⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),(R (R (R Z7384 u55 55) u75 75) u119 119),(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,(R u32 Z1523 32),(R u112 Z2434 112),Z4124⟩,⟨⟨Z522,(R (R Z7548 u55 55) u119 119),Z522,Z522⟩,Z1821,Z2783,Z5064⟩,⟨Z1012,Z2004,(R Z3152 u121 121),Z6809⟩,⟨(R u32 Z1219 32),Z2223,Z3524,(R Z7193 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),(R (R Z7288 u55 55) u119 119),(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,(R u89 Z1335 89),(R u112 Z2280 112),Z3663⟩,⟨⟨(R (R Z322 u3 3) u5 5),(R Z7425 u77 77),(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,(R u96 Z1601 96),(R u113 Z2553 113),Z4632⟩,⟨⟨(R Z720 u77 77),Z7655,(R Z720 u77 77),(R Z720 u77 77)⟩,Z1868,(R (R Z2971 u50 50) u57 57),Z5283⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R u112 Z2061 112),Z3249,Z6952⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z7320 u75 75),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u89 Z1399 89),(R Z2344 u77 77),Z3823⟩,⟨⟨Z383,(R Z7468 u77 77),Z383,Z383⟩,(R u113 (R u65 Z1695 65) 113),Z2666,Z4764⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z7792 u55 55) u119 119),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,Z1930,Z3035,(R (R (R Z6333 u55 55) u77 77) u119 119)⟩,⟨Z1134,Z2136,Z3335,Z7007⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z7358 u55 55) u75 75) u119 119),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1466,(R u112 Z2390 112),Z3875⟩,⟨⟨(R u9 Z465 9),Z7492,(R u9 Z465 9),(R u9 Z465 9)⟩,Z1770,(R u113 Z2726 113),Z4904⟩,⟨Z970,Z1967,Z3105,Z6722⟩,⟨Z1177,Z2172,Z3458,(R (R Z7141 u55 55) u119 119)⟩⟩,⟨⟨⟨Z277,(R Z7389 u75 75),Z277,Z277⟩,(R u96 Z1548 96),(R u48 Z2471 48),Z4160⟩,⟨⟨(R Z614 u75 75),Z7591,(R Z614 u75 75),(R Z614 u75 75)⟩,Z1846,Z2840,Z5093⟩,⟨Z1019,Z2016,(R Z3157 u121 121),(R (R Z6865 u55 55) u119 119)⟩,⟨(R u96 Z1235 96),Z2236,Z3585,(R (R (R Z7198 u55 55) u77 77) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z7300 u75 75) u77 77),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u89 Z1339 89),(R u112 Z2287 112),Z3713⟩,⟨⟨Z336,(R Z7431 u77 77),Z336,Z336⟩,(R u96 Z1605 96),(R u113 Z2557 113),Z4692⟩,⟨⟨(R (R Z773 u75 75) u77 77),(R (R Z7682 u55 55) u119 119),(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),Z2990,Z5357⟩,⟨(R Z1091 u81 81),(R u112 Z2070 112),(R Z3262 u119 119),Z6970⟩⟩,⟨⟨⟨Z160,(R Z7325 u75 75),Z160,Z160⟩,(R u32 Z1432 32),(R u48 Z2359 48),Z3830⟩,⟨⟨Z403,(R Z7474 u77 77),Z403,Z403⟩,Z1712,Z2673,Z4775⟩,⟨⟨Z922,(R (R Z7804 u55 55) u119 119),Z922,Z922⟩,Z1951,(R (R Z3049 u115 115) u121 121),(R Z6341 u77 77)⟩,⟨Z1140,Z2153,Z3373,(R (R Z7018 u55 55) u119 119)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z7366 u55 55) u75 75) u119 119),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u89 Z1499 89),(R u48 Z2408 48),Z3886⟩,⟨⟨Z501,Z7505,Z501,Z501⟩,(R Z1812 u115 115),Z2750,Z4921⟩,⟨(R (R Z985 u81 81) u115 115),Z1971,Z3135,(R Z6784 u77 77)⟩,⟨Z1188,Z2184,Z3491,(R (R Z7173 u75 75) u77 77)⟩⟩,⟨⟨⟨Z289,(R Z7397 u75 75),Z289,Z289⟩,(R u96 Z1558 96),(R u112 Z2477 112),Z4292⟩,⟨⟨Z621,(R (R Z7601 u55 55) u119 119),Z621,Z621⟩,Z1851,Z2878,Z5132⟩,⟨Z1024,Z2025,Z3184,(R (R Z6913 u55 55) u119 119)⟩,⟨(R u96 Z1242 96),(R Z2240 u75 75),Z3614,Z7226⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),(R (R Z7305 u75 75) u77 77),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u89 Z1343 89),Z2318,Z3758⟩,⟨⟨Z350,(R Z7451 u77 77),Z350,Z350⟩,(R u32 Z1642 32),(R u51 (R u49 Z2578 49) 51),Z4737⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z7750 u55 55) u119 119),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z1905,(R Z2995 u121 121),Z5480⟩,⟨Z1101,(R u112 Z2076 112),(R u48 (R u32 Z3284 32) 48),Z6994⟩⟩,⟨⟨⟨Z180,(R Z7330 u75 75),Z180,Z180⟩,(R u96 Z1445 96),(R u112 Z2375 112),Z3845⟩,⟨⟨(R u9 (R u1 Z411 1) 9),(R (R (R Z7479 u55 55) u77 77) u119 119),(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z2677 u115 115),Z4812⟩,⟨⟨(R Z931 u81 81),Z7821,(R Z931 u81 81),(R Z931 u81 81)⟩,Z1956,Z3080,(R (R Z6586 u55 55) u119 119)⟩,⟨Z1144,Z2164,Z3380,Z7028⟩⟩,⟨⟨⟨Z261,(R Z7378 u75 75),Z261,Z261⟩,(R u89 Z1510 89),(R u112 Z2430 112),Z4056⟩,⟨⟨(R Z509 u73 73),Z7533,(R Z509 u73 73),(R Z509 u73 73)⟩,(R Z1817 u115 115),Z2764,Z4946⟩,⟨Z992,Z1975,Z3145,Z6796⟩,⟨Z1201,Z2203,Z3500,(R Z7183 u75 75)⟩⟩,⟨⟨⟨Z296,(R Z7409 u77 77),Z296,Z296⟩,(R u32 Z1574 32),(R u113 Z2507 113),Z4560⟩,⟨⟨Z680,(R (R Z7619 u55 55) u119 119),Z680,Z680⟩,Z1856,(R Z2887 u119 119),Z5172⟩,⟨Z1031,(R Z2029 u119 119),Z3203,(R (R (R Z6928 u55 55) u75 75) u119 119)⟩,⟨(R u89 Z1281 89),(R u48 Z2253 48),Z3633,(R (R Z7253 u55 55) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7274 u55 55) u119 119),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1307,(R u112 Z2274 112),Z3642⟩,⟨⟨Z309,(R (R (R Z7419 u55 55) u77 77) u119 119),Z309,Z309⟩,(R u32 Z1582 32),(R u113 Z2550 113),Z4584⟩,⟨⟨Z716,(R (R Z7628 u55 55) u119 119),Z716,Z716⟩,Z1865,(R (R Z2967 u50 50) u57 57),Z5228⟩,⟨Z1041,(R u48 Z2047 48),Z3210,(R (R (R Z6942 u55 55) u77 77) u119 119)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z7316 u55 55) u75 75) u119 119),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u89 Z1388 89),Z2338,Z3813⟩,⟨⟨Z365,(R Z7459 u77 77),Z365,Z365⟩,(R u96 Z1649 96),Z2628,Z4757⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z7778 u55 55) u119 119),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z1922,(R u51 Z3007 51),Z5732⟩,⟨Z1125,(R (R Z2133 u73 73) u121 121),Z3322,Z7004⟩⟩,⟨⟨⟨Z191,(R Z7341 u75 75),Z191,Z191⟩,(R u96 Z1456 96),(R u112 Z2386 112),Z3866⟩,⟨⟨Z459,(R (R (R Z7485 u55 55) u77 77) u119 119),Z459,Z459⟩,Z1762,(R u113 Z2714 113),Z4875⟩,⟨⟨Z941,(R (R Z7838 u55 55) u119 119),Z941,Z941⟩,Z1962,Z3101,(R (R Z6660 u55 55) u119 119)⟩,⟨Z1160,Z2169,Z3451,(R (R (R Z7078 u55 55) u77 77) u119 119)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R Z7385 u75 75),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R u32 Z1535 32),(R u112 Z2435 112),Z4136⟩,⟨⟨Z531,Z7550,Z531,Z531⟩,Z1822,Z2784,Z5067⟩,⟨Z1016,Z2007,(R Z3153 u121 121),Z6812⟩,⟨(R u32 Z1221 32),Z2226,Z3525,(R Z7195 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z7294 u75 75) u77 77),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u89 Z1336 89),(R u112 Z2281 112),Z3668⟩,⟨⟨Z329,(R Z7427 u77 77),Z329,Z329⟩,(R u96 Z1602 96),(R u113 Z2554 113),Z4652⟩,⟨⟨(R Z721 u77 77),(R (R Z7656 u55 55) u119 119),(R Z721 u77 77),(R Z721 u77 77)⟩,Z1869,Z2984,Z5285⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R u112 Z2064 112),Z3253,(R (R Z6955 u55 55) u119 119)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z7322 u75 75),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u89 Z1401 89),(R Z2345 u77 77),Z3826⟩,⟨⟨Z386,(R Z7469 u77 77),Z386,Z386⟩,(R u113 (R u65 Z1701 65) 113),Z2669,Z4765⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z7793 u55 55) u119 119),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,Z1931,Z3044,(R (R (R Z6334 u55 55) u77 77) u119 119)⟩,⟨Z1137,Z2144,Z3337,(R (R Z7012 u55 55) u119 119)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z7360 u75 75),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1486,Z2401,Z3878⟩,⟨⟨(R u9 Z466 9),Z7495,(R u9 Z466 9),(R u9 Z466 9)⟩,(R u51 Z1771 51),(R Z2731 u119 119),Z4906⟩,⟨Z979,Z1968,(R (R Z3130 u53 53) u57 57),(R Z6770 u75 75)⟩,⟨Z1180,Z2177,Z3460,Z7143⟩⟩,⟨⟨⟨Z282,(R Z7390 u75 75),Z282,Z282⟩,(R u96 Z1549 96),(R u112 Z2472 112),Z4168⟩,⟨⟨(R Z616 u75 75),(R (R Z7593 u55 55) u119 119),(R Z616 u75 75),(R Z616 u75 75)⟩,Z1847,(R Z2864 u55 55),Z5096⟩,⟨Z1021,Z2018,Z3158,(R (R Z6870 u55 55) u119 119)⟩,⟨(R u96 Z1236 96),(R Z2237 u75 75),Z3586,(R Z7200 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R (R Z7301 u75 75) u77 77),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u89 Z1340 89),Z2295,Z3715⟩,⟨⟨Z347,(R Z7432 u77 77),Z347,Z347⟩,(R u96 Z1606 96),(R u113 Z2558 113),Z4716⟩,⟨⟨(R Z774 u77 77),(R (R Z7683 u55 55) u119 119),(R Z774 u77 77),(R Z774 u77 77)⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),Z2991,Z5437⟩,⟨(R Z1093 u81 81),(R u112 Z2071 112),(R u48 (R u32 Z3274 32) 48),Z6973⟩⟩,⟨⟨⟨Z161,(R Z7326 u75 75),Z161,Z161⟩,Z1437,(R u48 Z2360 48),Z3831⟩,⟨⟨Z404,(R (R (R Z7475 u55 55) u77 77) u119 119),Z404,Z404⟩,Z1723,Z2674,Z4777⟩,⟨⟨Z923,Z7810,Z923,Z923⟩,Z1953,(R (R Z3051 u115 115) u121 121),(R Z6343 u77 77)⟩,⟨Z1141,Z2156,Z3375,Z7022⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z7370 u75 75),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u89 Z1503 89),(R u48 Z2411 48),Z3976⟩,⟨⟨(R Z506 u73 73),Z7524,(R Z506 u73 73),(R Z506 u73 73)⟩,Z1813,(R (R Z2756 u50 50) u53 53),Z4923⟩,⟨(R (R Z986 u81 81) u115 115),Z1972,Z3139,(R Z6787 u77 77)⟩,⟨Z1191,Z2185,Z3493,(R Z7179 u75 75)⟩⟩,⟨⟨⟨Z293,(R Z7399 u77 77),Z293,Z293⟩,(R u96 Z1559 96),(R u112 Z2478 112),Z4308⟩,⟨⟨Z622,(R (R Z7608 u55 55) u119 119),Z622,Z622⟩,Z1852,Z2879,Z5159⟩,⟨Z1025,(R Z2026 u119 119),Z3189,(R Z6919 u75 75)⟩,⟨(R u96 Z1244 96),(R Z2241 u75 75),Z3617,(R (R Z7234 u55 55) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),(R Z7307 u75 75),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1353,Z2326,Z3759⟩,⟨⟨Z351,(R Z7454 u77 77),Z351,Z351⟩,(R u96 Z1643 96),(R u51 (R u49 Z2579 49) 51),Z4742⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z7755 u55 55) u119 119),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z1911,(R Z2996 u121 121),Z5559⟩,⟨Z1102,Z2083,(R u112 (R u96 Z3300 96) 112),Z6995⟩⟩,⟨⟨⟨Z183,(R Z7331 u75 75),Z183,Z183⟩,(R u96 Z1446 96),(R u112 Z2376 112),Z3847⟩,⟨⟨(R u9 (R u1 Z415 1) 9),(R Z7480 u77 77),(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,Z1756,(R Z2678 u115 115),Z4819⟩,⟨⟨(R Z932 u81 81),(R (R Z7823 u55 55) u119 119),(R Z932 u81 81),(R Z932 u81 81)⟩,Z1957,Z3086,(R (R Z6588 u55 55) u119 119)⟩,⟨Z1145,Z2165,Z3384,(R (R Z7032 u55 55) u119 119)⟩⟩,⟨⟨⟨Z262,(R (R (R Z7379 u55 55) u75 75) u119 119),Z262,Z262⟩,(R Z1516 u77 77),(R u112 Z2431 112),Z4084⟩,⟨⟨(R Z510 u73 73),Z7534,(R Z510 u73 73),(R Z510 u73 73)⟩,Z1818,Z2777,Z4971⟩,⟨Z993,Z1976,Z3146,Z6797⟩,⟨(R u32 Z1206 32),Z2204,Z3515,(R (R (R Z7184 u55 55) u75 75) u119 119)⟩⟩,⟨⟨⟨Z297,(R Z7411 u77 77),Z297,Z297⟩,(R u32 Z1575 32),(R u113 Z2509 113),Z4564⟩,⟨⟨Z694,Z7621,Z694,Z694⟩,Z1858,(R Z2890 u119 119),Z5196⟩,⟨Z1036,Z2030,Z3205,(R Z6930 u75 75)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u48 Z2259 48),Z3635,Z7255⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16798 ok16798)
