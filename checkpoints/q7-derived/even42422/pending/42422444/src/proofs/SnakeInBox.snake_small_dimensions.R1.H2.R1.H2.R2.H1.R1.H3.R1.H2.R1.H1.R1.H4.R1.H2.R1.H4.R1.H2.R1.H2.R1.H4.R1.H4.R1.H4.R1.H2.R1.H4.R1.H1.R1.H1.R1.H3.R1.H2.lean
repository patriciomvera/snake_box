import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s32337 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3522881) (lf 945866977925742634) (lf 1204357)) (node (lf 11342749833) (lf 7379517376979811090472) (lf 11342749833) (lf 11342749833)) (node (lf 1053955576194228418) (lf 1071946882073083940) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 16577847527) (lf 7231871352502177021966) (lf 16577847527) (lf 16577847527))) (node (node (lf 918820095555379332) (lf 3416479) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16308953269) (lf 8043618184630142189620) (lf 16308953269) (lf 16308953269)) (node (lf 14027432081) (lf 1157555960211685458) (lf 14027432081) (lf 14027432081)) (node (lf 1153054011731607728) (lf 6125012669280108625942) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 87421443301523) (lf 6862891440528599253016) (lf 87421443301523) (lf 87421443301523)) (node (lf 1531963) (lf 9372081028500401651824) (lf 1531963) (lf 1531963)) (node (lf 9076770979996205891734) (lf 891787500258377736) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 69827377979483) (lf 747682207786909722) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 52228882915351) (lf 8855274910680699322396) (lf 52228882915351) (lf 52228882915351)) (node (lf 1515697) (lf 1157560353694859278) (lf 1515697) (lf 1515697)) (node (lf 14832853149) (lf 747674511205515276) (lf 14832853149) (lf 14832853149)) (node (lf 3482023) (lf 9002902910864219226148) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1188989885655154697) (lf 3162451) (lf 1126034055449444394) (lf 1188989885655154697)) (node (lf 103365704188044) (lf 9371783753541599313964) (lf 103365704188044) (lf 103365704188044)) (node (lf 114912724033677) (lf 1157555957258895398) (lf 114912724033677) (lf 114912724033677)) (node (lf 131956832010408) (lf 1098956382189486094) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 113811198713999) (lf 963877533244899358) (lf 113811198713999) (lf 113811198713999)) (node (lf 16443187381) (lf 9371927874227233570870) (lf 16443187381) (lf 16443187381)) (node (lf 8929188018558074372242) (lf 1157562559563251828) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528305913909) (lf 747680004334469142) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 84628054252200188107210772) (lf 7896026202248525037592) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8389107765) (lf 882794046778015752) (lf 8389107765) (lf 8389107765)) (node (lf 14564368537) (lf 7231763265011608305676) (lf 14564368537) (lf 14564368537)) (node (lf 9372081034554964132026) (lf 8781532969282489057306) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8191210140627843072142) (lf 9371927859933582409756) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 112713432342661) (lf 88520752709654) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114587355) (lf 8781532961585907662860) (lf 17114587355) (lf 17114587355)) (node (lf 3162391) (lf 9224471005331995918372) (lf 3162391) (lf 3162391)))) (node (node (node (lf 900812294652502148) (lf 3490145) (lf 9003083072441500418116) (lf 900812294652502148)) (node (lf 131404458746023) (lf 7600878309163263246382) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912858300559) (lf 141303619682346) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826572574799) (lf 91262283989012) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 82209907429036952849055752) (lf 8043465042451602014224) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16577405111) (lf 9298239979323086733370) (lf 16577405111) (lf 16577405111)) (node (lf 134704470319301) (lf 74769609424904) (lf 134704470319301) (lf 134704470319301)) (node (lf 69827109511223) (lf 7453367393773962166294) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 50031738740763) (lf 6346391615862070296604) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341883) (lf 1157516373094875148) (lf 8523341883) (lf 8523341883)) (node (lf 138003542139091) (lf 6051207673089068548108) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060609606975676) (lf 1071941381092376602) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 94569275629700) (lf 7379508364282998194206) (lf 94569275629700) (lf 94569275629700)) (node (lf 1035941177416278210) (lf 738678859909857306) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1827037) (lf 1071933684510982156) (lf 1827037) (lf 1827037)) (node (lf 3408159) (lf 891803992932794406) (lf 3408159) (lf 3408159)))) (node (node (node (lf 5167620109) (lf 3252619) (lf 9076897073632771997770) (lf 5167620109)) (node (lf 3288670225) (lf 7896134300734210031662) (lf 3288670225) (lf 3288670225)) (node (lf 8781650092566125265038) (lf 1157536168196784198) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773485231) (lf 1071964470836232212) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 29139004497941) (lf 7822203192758487072784) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639543) (lf 9298140911126400680014) (lf 8120639543) (lf 8120639543)) (node (lf 119311441748119) (lf 7231871349203642138632) (lf 119311441748119) (lf 119311441748119)) (node (lf 9372063017957968363702) (lf 9224470997635414523926) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 33537051025421) (lf 8043537106642709839900) (lf 33537051025421) (lf 33537051025421)) (node (lf 9371806279240076607646) (lf 738678859104550926) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 9224371956933029675162) (lf 9076491715581447454732) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445881521099733975230) (lf 1071946878649974820) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 26940786663433) (lf 8043681222930297585694) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027399365) (lf 1157560354500165658) (lf 14027399365) (lf 14027399365)) (node (lf 1990887) (lf 7453178238191565750286) (lf 1990887) (lf 1990887)) (node (lf 3244331) (lf 9003083055948826001446) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 9463472261) (lf 3211591) (lf 1107996566926999594) (lf 9463472261)) (node (lf 1417261) (lf 7822320299542938452008) (lf 1417261) (lf 1417261)) (node (lf 59928551710789) (lf 1157560355171254308) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577781927) (lf 882783596853936142) (lf 16577781927) (lf 16577781927))) (node (node (lf 7527046286980976582788) (lf 3539325) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16308986039) (lf 9372026952319524274228) (lf 16308986039) (lf 16308986039)) (node (lf 1728595) (lf 130852689133676) (lf 1728595) (lf 1728595)) (node (lf 2007283) (lf 7748326147769501958166) (lf 2007283) (lf 2007283))) (node (node (lf 118209782161559) (lf 7379409281792660979736) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685107355) (lf 10805583892) (lf 12685107355) (lf 12685107355)) (node (lf 5973401625) (lf 1071931485487726600) (lf 5973401625) (lf 5973401625)) (node (lf 1702429936701104218) (lf 891797393312661530) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 86441664234464075638292494) (lf 7527172387765978988572) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 2105521) (lf 90170758299668) (lf 2105521) (lf 2105521)) (node (lf 14832738461) (lf 891789696731267084) (lf 14832738461) (lf 14832738461)) (node (lf 3178761) (lf 909817291930681380) (lf 3178761) (lf 3178761)))) (node (node (node (lf 92918464454789) (lf 3293523) (lf 7748542345840383574084) (lf 92918464454789)) (node (lf 61026184060967) (lf 9298077842039919706156) (lf 61026184060967) (lf 61026184060967)) (node (lf 990906280989720716) (lf 1157562554328760358) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16040943819) (lf 84665214124052) (lf 16040943819) (lf 16040943819))) (node (node (lf 113261375783055) (lf 1144021519950659638) (lf 113261375783055) (lf 113261375783055)) (node (lf 134702591025317) (lf 8043681238323460374586) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972369429) (lf 5682227753418909384712) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104664576181) (lf 747680008763654166) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 119309428007049) (lf 7822320290746845429784) (lf 119309428007049) (lf 119309428007049)) (node (lf 12685107381) (lf 1157559253780561928) (lf 12685107381) (lf 12685107381)) (node (lf 1794139) (lf 693631310173995020) (lf 1794139) (lf 1794139)) (node (lf 68727732084845) (lf 7748524308352129875994) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 270361) (lf 6862945487022662680606) (lf 270361) (lf 270361)) (node (lf 918844288368394372) (lf 1157533965952270358) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 14967038111) (lf 7453376395475658784780) (lf 14967038111) (lf 14967038111)) (node (lf 3326231) (lf 945847186716180518) (lf 3326231) (lf 3326231)))) (node (node (node (lf 352269) (lf 3244399) (lf 9002920943954426413126) (lf 352269)) (node (lf 1071961176731410598) (lf 7896044228741662457902) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 122609439695047) (lf 891820489163980868) (lf 122609439695047) (lf 122609439695047)) (node (lf 1648386740367253582) (lf 1071947978161569812) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 114908697059465) (lf 7379400270195359711248) (lf 114908697059465) (lf 114908697059465)) (node (lf 12819292311) (lf 8855365006862502707272) (lf 12819292311) (lf 12819292311)) (node (lf 1098999269854716114) (lf 7231817306008113594376) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1684412239320891446) (lf 7453376400973216923670) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 120407060603027) (lf 6862900449926877265948) (lf 120407060603027) (lf 120407060603027)) (node (lf 8523341871) (lf 1157532865769537548) (lf 8523341871) (lf 8523341871)) (node (lf 122610245066955) (lf 7748308127873434304524) (lf 122610245066955) (lf 122610245066955)) (node (lf 69827243729007) (lf 7231871364596804927524) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1324087980348211239) (lf 8043600158137004769310) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 40136939708425) (lf 141297579278362) (lf 40136939708425) (lf 40136939708425)) (node (lf 1826977) (lf 9076870017950147264524) (lf 1826977) (lf 1826977)) (node (lf 3522847) (lf 7748542329347709157414) (lf 3522847) (lf 3522847)))) (node (node (node (lf 42334217805837) (lf 3375481) (lf 1099009158747635820) (lf 42334217805837)) (node (lf 11879702697) (lf 9371873826633658515502) (lf 11879702697) (lf 11879702697)) (node (lf 5436465169) (lf 1157560357452955718) (lf 5436465169) (lf 5436465169)) (node (lf 9372026984762366017710) (lf 108858899480596) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1243022086335823893) (lf 8043618164838932889616) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 8120639529) (lf 9372081009808703979598) (lf 8120639529) (lf 8120639529)) (node (lf 122609976631495) (lf 9002758780282980319240) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372058511608756486326) (lf 7305649328194964455450) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 85837127663781805736280076) (lf 6715398554930970476572) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 499761) (lf 88520215838734) (lf 499761) (lf 499761)) (node (lf 6241869909) (lf 7305649320498383061004) (lf 6241869909) (lf 6241869909)) (node (lf 1056895) (lf 7305793448880598712356) (lf 1056895) (lf 1056895))) (node (node (lf 97318121824421) (lf 8043735266125826129950) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027399305) (lf 90170758348836) (lf 14027399305) (lf 14027399305)) (node (lf 1990851) (lf 6125057700878335901710) (lf 1990851) (lf 1990851)) (node (lf 3506477) (lf 909834881834975274) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 13221601413) (lf 3342663) (lf 1098993765584617514) (lf 13221601413)) (node (lf 59926403915789) (lf 9372080988917983051816) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 141298384584742) (lf 59928551661581) (lf 59928551661581)) (node (lf 16711999657) (lf 7305793436785970806798) (lf 16711999657) (lf 16711999657))) (node (node (lf 25840603766799) (lf 3473791) (lf 25840603766799) (lf 25840603766799)) (node (lf 133053390684306) (lf 9371864823832450269238) (lf 133053390684306) (lf 133053390684306)) (node (lf 185823505580115) (lf 141303753916524) (lf 185823505580115) (lf 185823505580115)) (node (lf 16846315731) (lf 738672805079711766) (lf 16846315731) (lf 16846315731))) (node (node (lf 963857191877664914) (lf 7527046284777389129752) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 16845856923) (lf 725156514947497992) (lf 16845856923) (lf 16845856923)) (node (lf 5973286937) (lf 9003083039456151584776) (lf 5973286937) (lf 5973286937)) (node (lf 139105067163835) (lf 1071941381091835930) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 87421577519247) (lf 9371864809538799108124) (lf 87421577519247) (lf 87421577519247)) (node (lf 1630403) (lf 108862456250388) (lf 1630403) (lf 1630403)) (node (lf 6376087583) (lf 1071933684510441484) (lf 6376087583) (lf 6376087583)) (node (lf 3375377) (lf 9224281854147646013476) (lf 3375377) (lf 3375377)))) (node (node (node (lf 110512261111941) (lf 3359063) (lf 9076707919149887209540) (lf 110512261111941)) (node (lf 61026049810447) (lf 9371900847131911159852) (lf 61026049810447) (lf 61026049810447)) (node (lf 52232104534087) (lf 141300532297770) (lf 52232104534087) (lf 52232104534087)) (node (lf 7584194637) (lf 1071941381091704852) (lf 7584194637) (lf 7584194637))) (node (node (lf 26939175854093) (lf 1144026468625399884) (lf 26939175854093) (lf 26939175854093)) (node (lf 31339772698647) (lf 9298086856935755857978) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135158293) (lf 7231754255613330292744) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664330421) (lf 891795194289405974) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7969822190145161576584) (lf 7896161310237346398232) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12685058221) (lf 141296639574028) (lf 12685058221) (lf 12685058221)) (node (lf 52232909905947) (lf 891789696731086860) (lf 52232909905947) (lf 52232909905947)) (node (lf 114852675792889672658419804) (lf 7748542322750639390746) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319065) (lf 6862963501421172195358) (lf 1319065) (lf 1319065)) (node (lf 1468220762757857351) (lf 88520753250326) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 778333) (lf 909804097791148044) (lf 778333) (lf 778333)) (node (lf 3490073) (lf 7305793449980110340134) (lf 3490073) (lf 3490073)))) (node (node (node (lf 614415) (lf 3408241) (lf 1126008766681940038) (lf 614415)) (node (lf 1071961176664227982) (lf 9297996778346138517550) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131405532717199) (lf 945863684692525124) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203907735787) (lf 115454224187412) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7674638256168252850312) (lf 7379409277394614468624) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16577388695) (lf 9372081006510169096264) (lf 16577388695) (lf 16577388695)) (node (lf 1761367) (lf 6125057697579801018376) (lf 1761367) (lf 1761367)) (node (lf 140204444672215) (lf 9002920917566147346454) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 981871590655615122) (lf 7822131141761518780444) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819325087) (lf 1157540562351046668) (lf 12819325087) (lf 12819325087)) (node (lf 122610245001371) (lf 6125012663782550487052) (lf 122610245001371) (lf 122610245001371)) (node (lf 115457138711704186634616894) (lf 747687705345048612) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 100617059377319) (lf 7600896314765679738910) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912455614661) (lf 909815645750247450) (lf 114912455614661) (lf 114912455614661)) (node (lf 1810593) (lf 909805195020632078) (lf 1810593) (lf 1810593)) (node (lf 3260711) (lf 9224281855247157641254) (lf 3260711) (lf 3260711)))) (node (node (node (lf 95118293082253) (lf 3473785) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879686289) (lf 9371909855430677545006) (lf 11879686289) (lf 11879686289)) (node (lf 5436416017) (lf 1157540566511796298) (lf 5436416017) (lf 5436416017)) (node (lf 9372022478413690945710) (lf 1098989367538040852) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1237015) (lf 8043681215233716191248) (lf 1237015) (lf 1237015)) (node (lf 12416639129) (lf 9372026971011221946454) (lf 12416639129) (lf 12416639129)) (node (lf 118211661586583) (lf 945830694041763848) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872528070710125068344) (lf 8781388854094412939290) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 121508719730843) (lf 8043591149838238384156) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564857) (lf 1157533965415399438) (lf 1564857) (lf 1564857)) (node (lf 8389369941) (lf 8781388846397831544844) (lf 8389369941) (lf 8389369941)) (node (lf 2105599) (lf 8781532974780047196196) (lf 2105599) (lf 2105599))) (node (node (lf 97318121824393) (lf 8855419026968287068190) (lf 97318121824393) (lf 97318121824393)) (node (lf 5302231115) (lf 1157532867380150308) (lf 5302231115) (lf 5302231115)) (node (lf 892965) (lf 7453223274187839537166) (lf 892965) (lf 892965)) (node (lf 3359031) (lf 1098986069003108394) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 22541666230281) (lf 3391821) (lf 134148204101674) (lf 22541666230281)) (node (lf 846773498580074636) (lf 9371729710346070769708) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912724082829) (lf 1157533967026012198) (lf 114912724082829) (lf 114912724082829)) (node (lf 16174882985) (lf 891790798793261070) (lf 16174882985) (lf 16174882985))) (node (node (lf 5301985295) (lf 963877532842246168) (lf 5301985295) (lf 5301985295)) (node (lf 11363716799950966136868) (lf 8043744286519220420662) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 120410819158163) (lf 1157560360137310318) (lf 120410819158163) (lf 120410819158163)) (node (lf 8389599349) (lf 738672809508896790) (lf 8389599349) (lf 8389599349))) (node (node (lf 1253401) (lf 7822203197156533583896) (lf 1253401) (lf 1253401)) (node (lf 4094124061) (lf 725162012505718792) (lf 4094124061) (lf 4094124061)) (node (lf 16711885015) (lf 5682236762817187397644) (lf 16711885015) (lf 16711885015)) (node (lf 138004481663163) (lf 7305793443383040573466) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 7010483411371519295630) (lf 8043744272225569259548) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 46734412161093) (lf 141303619682324) (lf 46734412161093) (lf 46734412161093)) (node (lf 6375989279) (lf 7305793435686459179020) (lf 6375989279) (lf 6375989279)) (node (lf 3490065) (lf 1071946878650515492) (lf 3490065) (lf 3490065)))) (node (node (node (lf 110512261243017) (lf 3375457) (lf 1071964470836559940) (lf 110512261243017)) (node (lf 97318524477583) (lf 9372026947921477763116) (lf 97318524477583) (lf 97318524477583)) (node (lf 61029271330887) (lf 141301337702442) (lf 61029271330887) (lf 61029271330887)) (node (lf 8389500973) (lf 891802890870751252) (lf 8389500973) (lf 8389500973))) (node (node (lf 82208726765350394861289480) (lf 1144046259834699888) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 11437512784544570728486) (lf 8855419042361449857082) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 119311307530437) (lf 630578721870413832) (lf 119311307530437) (lf 119311307530437)) (node (lf 1135041812513849524) (lf 1071939182068580374) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 32437673631771) (lf 9371927857734559154200) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091053) (lf 1157509776025010188) (lf 16980091053) (lf 16980091053)) (node (lf 50033349713947) (lf 1071933684510261260) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067245789) (lf 9076707896060143026202) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 95119098552453) (lf 7822203200455068467230) (lf 95119098552453) (lf 95119098552453)) (node (lf 118211393167559) (lf 1107974029086474262) (lf 118211393167559) (lf 118211393167559)) (node (lf 1056861) (lf 9224281840953506480140) (lf 1056861) (lf 1056861)) (node (lf 3440925) (lf 9002893904764476096550) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9814001136677396004876) (lf 3506545) (lf 8781596046065551425610) (lf 9814001136677396004876)) (node (lf 7583703087) (lf 9371846805035894243374) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092566125297862) (lf 1098986069875916868) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735759) (lf 135247849406484) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14161207443) (lf 7822176171160722800656) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 9372026965513663807564) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 7453223270889304653832) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805995245751) (lf 1107967979624955926) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1286173) (lf 9150296715071022415900) (lf 1286173) (lf 1286173)) (node (lf 17114325175) (lf 1107974028415385612) (lf 17114325175) (lf 17114325175)) (node (lf 138003407855771) (lf 7748326142271943819276) (lf 138003407855771) (lf 138003407855771)) (node (lf 140204578824383) (lf 891802890870800420) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 126456052383911) (lf 8855274911780210950174) (lf 126456052383911) (lf 126456052383911)) (node (lf 14027399367) (lf 88521021685786) (lf 14027399367) (lf 14027399367)) (node (lf 2105553) (lf 6051225688587089690638) (lf 2105553) (lf 2105553)) (node (lf 3424553) (lf 1071947978162143270) (lf 3424553) (lf 3424553)))) (node (node (node (lf 112710479093893) (lf 3219847) (lf 112710479093893) (lf 112710479093893)) (node (lf 16174686353) (lf 9372026949020989390894) (lf 16174686353) (lf 16174686353)) (node (lf 16174948559) (lf 1157560357721391178) (lf 16174948559) (lf 16174948559)) (node (lf 13577380161132188794928) (lf 137447141638164) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 47832447049751) (lf 8043744265628499492880) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622837) (lf 9372026973210245202010) (lf 16711622837) (lf 16711622837)) (node (lf 135804116066455) (lf 1125974681820938248) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712114393) (lf 7231871359099246788634) (lf 16712114393) (lf 16712114393))) (node (node (lf 990895282853224588) (lf 9371765730346996776988) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1548473) (lf 1157540562485264398) (lf 1548473) (lf 1548473)) (node (lf 8389369885) (lf 747674506776330252) (lf 8389369885) (lf 8389369885)) (node (lf 3252619) (lf 7453376408669798318116) (lf 3252619) (lf 3252619))) (node (node (lf 97318121808009) (lf 9372026940224896368670) (lf 97318121808009) (lf 97318121808009)) (node (lf 129207314784459) (lf 1157536165915082788) (lf 129207314784459) (lf 129207314784459)) (node (lf 1958119) (lf 9002749776382260445198) (lf 1958119) (lf 1958119)) (node (lf 3408193) (lf 945864778902454314) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 1597573) (lf 3547567) (lf 111057922768938) (lf 1597573)) (node (lf 11879653513) (lf 9371765736944066543656) (lf 11879653513) (lf 11879653513)) (node (lf 1053962173263995074) (lf 1157555957124677668) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 16040911047) (lf 7453232281387094294542) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828891648401540) (lf 3441021) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12550840467) (lf 7822320306140008218676) (lf 12550840467) (lf 12550840467)) (node (lf 16174948553) (lf 1157559258746617938) (lf 16174948553) (lf 16174948553)) (node (lf 16577896691) (lf 693636808805924886) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615582834835) (lf 7379400274593406222360) (lf 100615582834835) (lf 100615582834835)) (node (lf 67624059232283) (lf 9372081032898448162936) (lf 67624059232283) (lf 67624059232283)) (node (lf 9076798002144061472918) (lf 909801898767892488) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69827377979451) (lf 9002758790178584969242) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 34636696870927) (lf 9150422815860589019164) (lf 34636696870927) (lf 34636696870927)) (node (lf 1515681) (lf 1157562552718147598) (lf 1515681) (lf 1515681)) (node (lf 14832804045) (lf 9002758782482003574796) (lf 14832804045) (lf 14832804045)) (node (lf 3514795) (lf 9076689887159191650340) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1188989886728896521) (lf 3195219) (lf 7453376426261984362564) (lf 1188989886728896521)) (node (lf 846773498580074636) (lf 8043699245025388494892) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121509793800333) (lf 1157559255793827878) (lf 121509793800333) (lf 121509793800333)) (node (lf 136354878521512) (lf 82466190835732) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 113811198828687) (lf 981891931754414110) (lf 113811198828687) (lf 113811198828687)) (node (lf 12685058213) (lf 9372026953419035902006) (lf 12685058213) (lf 12685058213)) (node (lf 8929206032956583854226) (lf 1126035157578367094) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8389566517) (lf 7231871356900223533078) (lf 8389566517) (lf 8389566517))) (node (node (lf 84628054252200188107210760) (lf 9371765728147973521432) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094009373) (lf 1157532865501102088) (lf 4094009373) (lf 4094009373)) (node (lf 16711885001) (lf 7453124193896525578252) (lf 16711885001) (lf 16711885001)) (node (lf 9298289549712696230074) (lf 9002893898167406329882) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1318945) (lf 9372026939125384740892) (lf 1318945) (lf 1318945)) (node (lf 117111478853765) (lf 141297310842902) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967070879) (lf 9002893890470824935436) (lf 14967070879) (lf 14967070879)) (node (lf 3211543) (lf 882796790993469478) (lf 3211543) (lf 3211543)))) (node (node (node (lf 900812294652559497) (lf 3514795) (lf 9076897070334237114436) (lf 900812294652559497)) (node (lf 131403384938639) (lf 7896026214343152943150) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405666967751) (lf 135250735710250) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826572574767) (lf 882796790993436692) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 79724190736521) (lf 9371630615761105649680) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107859607) (lf 9372026955618059157562) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704738771141) (lf 6051225685288554807304) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528440148023) (lf 882787997585014806) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 102815008792731) (lf 6420178592157042720796) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228309039) (lf 88520081621004) (lf 4228309039) (lf 4228309039)) (node (lf 121510733439131) (lf 675616912738271244) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609606779068) (lf 1098962979259252762) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 98967322140804) (lf 8043591150937750011934) (lf 98967322140804) (lf 98967322140804)) (node (lf 1035945575462789314) (lf 1157515274522755098) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1827033) (lf 1098955282677858316) (lf 1827033) (lf 1827033)) (node (lf 3440927) (lf 8781541983078813581350) (lf 3440927) (lf 3440927)))) (node (node (node (lf 24740957921293) (lf 3277175) (lf 1071972167417954386) (lf 24740957921293)) (node (lf 7583703081) (lf 8043708253324154880046) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092016033906830) (lf 141300532609094) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773452495) (lf 1098986069003108372) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46731190542357) (lf 7379508356586416799760) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825639449) (lf 9371927887421373104206) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415303) (lf 7305658325498614562824) (lf 135804250415303) (lf 135804250415303)) (node (lf 9372063017957968232630) (lf 6125057707475405668378) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 51129237069837) (lf 7379472334386467536924) (lf 51129237069837) (lf 51129237069837)) (node (lf 516157) (lf 1157515273717448718) (lf 516157) (lf 516157)) (node (lf 9224371956933029609626) (lf 6125057699778824273932) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445881521099197104318) (lf 1098968476816850980) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 26940786647049) (lf 8043699237328807100446) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912455598217) (lf 1157562553523453978) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892547) (lf 693632415188598798) (lf 1892547) (lf 1892547)) (node (lf 3375405) (lf 9076897053841562697766) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 11074084997) (lf 3227975) (lf 1126010965704917034) (lf 11074084997)) (node (lf 24741897609229) (lf 9371864816135868874792) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 1125990077601628196) (lf 42336231399437) (lf 42336231399437)) (node (lf 15503777959) (lf 909805195020812302) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171471) (lf 3359103) (lf 1171471) (lf 1171471)) (node (lf 102266796671122) (lf 9372080995515052818484) (lf 102266796671122) (lf 102266796671122)) (node (lf 1522266157846528083) (lf 141303216980076) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16846348531) (lf 693636813235109910) (lf 16846348531) (lf 16846348531))) (node (node (lf 100615985488019) (lf 8043492068447412797464) (lf 100615985488019) (lf 100615985488019)) (node (lf 16845873339) (lf 17247862817) (lf 16845873339) (lf 16845873339)) (node (lf 8120901717) (lf 1098953083654602760) (lf 8120901717) (lf 8120901717)) (node (lf 1702429936633724986) (lf 909811792090578970) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 86441664369572614550798358) (lf 7822320292945868685340) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2105505) (lf 141298250317844) (lf 2105505) (lf 2105505)) (node (lf 6376087639) (lf 909804095509184524) (lf 6376087639) (lf 6376087639)) (node (lf 3211529) (lf 8781559996377811468324) (lf 3211529) (lf 3211529)))) (node (node (node (lf 110510650499205) (lf 3342675) (lf 909834884116725828) (lf 110510650499205)) (node (lf 34637770743847) (lf 9371864818334892130348) (lf 34637770743847) (lf 34637770743847)) (node (lf 1695823) (lf 107762944606250) (lf 1695823) (lf 1695823)) (node (lf 16846250187) (lf 882790193923571732) (lf 16846250187) (lf 16846250187))) (node (node (lf 927837191354318991) (lf 981891933633462330) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 134702859460773) (lf 8043699252721969889338) (lf 134702859460773) (lf 134702859460773)) (node (lf 51132995624981) (lf 6051162634893771505672) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104933028053) (lf 9002758787979561713686) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 828750302635278472) (lf 7896107267041817853976) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12685107373) (lf 1125988426656464904) (lf 12685107373) (lf 12685107373)) (node (lf 67626206978131) (lf 738667307118788620) (lf 67626206978131) (lf 67626206978131)) (node (lf 68727732019293) (lf 891797395863027738) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 270353) (lf 7379454321087469649950) (lf 270353) (lf 270353)) (node (lf 954873085387358340) (lf 909815645481811990) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 17114587343) (lf 891789699281633292) (lf 17114587343) (lf 17114587343)) (node (lf 3408153) (lf 91266713206822) (lf 3408153) (lf 3408153)))) (node (node (node (lf 614413) (lf 3285391) (lf 945864780647383110) (lf 614413)) (node (lf 1071953480082833550) (lf 8043618181331607306286) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 131405532717255) (lf 1157533969039278148) (lf 131405532717255) (lf 131405532717255)) (node (lf 1648386740367253550) (lf 107756703268884) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 97316510998665) (lf 8043483056850111528976) (lf 97316510998665) (lf 97316510998665)) (node (lf 16577454263) (lf 9371873840927309676616) (lf 16577454263) (lf 16577454263)) (node (lf 1098997070630109380) (lf 7453178234893030866952) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1684415537855774774) (lf 891795196839772182) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 120407194820755) (lf 7379409283991684235292) (lf 120407194820755) (lf 120407194820755)) (node (lf 8523341855) (lf 891801246301208588) (lf 8523341855) (lf 8523341855)) (node (lf 138003676356819) (lf 675616917167456268) (lf 138003676356819) (lf 138003676356819)) (node (lf 69827243728991) (lf 7305658340891777351716) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 161631296618535) (lf 9371765731446508404766) (lf 161631296618535) (lf 161631296618535)) (node (lf 44535120453641) (lf 882794047985975322) (lf 44535120453641) (lf 44535120453641)) (node (lf 1810649) (lf 693632409685622798) (lf 1810649) (lf 1810649)) (node (lf 3162407) (lf 909818391442309158) (lf 3162407) (lf 3162407)))) (node (node (node (lf 86321394720901) (lf 3408249) (lf 1108016358136594540) (lf 86321394720901)) (node (lf 11879702673) (lf 8855401021365870575662) (lf 11879702673) (lf 11879702673)) (node (lf 7583965261) (lf 1126008769299300422) (lf 7583965261) (lf 7583965261)) (node (lf 8855513644349823500462) (lf 945866977925742612) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1243039678521868309) (lf 7527172381168909221904) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 8120639513) (lf 9372026969911710318676) (lf 8120639513) (lf 8120639513)) (node (lf 135804653068499) (lf 882780298319052808) (lf 135804653068499) (lf 135804653068499)) (node (lf 2039929) (lf 7453223280784909303834) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736230924) (lf 7379481341585722294300) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 466993) (lf 141296773971982) (lf 466993) (lf 466993)) (node (lf 6241869901) (lf 7453223273088327909388) (lf 6241869901) (lf 6241869901)) (node (lf 1056893) (lf 7453367401470543560740) (lf 1056893) (lf 1056893))) (node (node (lf 101716168335525) (lf 8043744273325080887326) (lf 101716168335525) (lf 101716168335525)) (node (lf 14564270217) (lf 90168610865188) (lf 14564270217) (lf 14564270217)) (node (lf 133056612319426) (lf 738668407033200654) (lf 133056612319426) (lf 133056612319426)) (node (lf 3359023) (lf 945863679390810154) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 13221798021) (lf 3424585) (lf 1108000964973576234) (lf 13221798021)) (node (lf 90673421238059478307602444) (lf 7527055302971760164908) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344237589254090412032012) (lf 882796797234806822) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15503794345) (lf 7453367389375915655182) (lf 15503794345) (lf 15503794345))) (node (node (lf 43432789811215) (lf 3506559) (lf 43432789811215) (lf 43432789811215)) (node (lf 133053390700690) (lf 7896134305132256542774) (lf 133053390700690) (lf 133053390700690)) (node (lf 185823505596499) (lf 137449758998636) (lf 185823505596499) (lf 185823505596499)) (node (lf 2056435) (lf 7231862349700968775702) (lf 2056435) (lf 2056435))) (node (node (lf 963870386017198226) (lf 7895981166252251250712) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1126004373065261210) (lf 1157502079175065608) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8120901657) (lf 9224443968341068857352) (lf 8120901657) (lf 8120901657)) (node (lf 139105067032763) (lf 1098962979258712090) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 105014032031887) (lf 8043708243428550230044) (lf 105014032031887) (lf 105014032031887)) (node (lf 1663171) (lf 141301337702420) (lf 1663171) (lf 1663171)) (node (lf 8523604055) (lf 1098955282677317644) (lf 8523604055) (lf 8523604055)) (node (lf 3408145) (lf 945846088949710884) (lf 3408145) (lf 3408145)))) (node (node (node (lf 92919001391241) (lf 3424599) (lf 9224281871739832057924) (lf 92919001391241)) (node (lf 61026049777679) (lf 8855419034664868462636) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197556295) (lf 111061479538730) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727060930637) (lf 747687700647411732) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 26939175854089) (lf 963883583041880142) (lf 26939175854089) (lf 26939175854089)) (node (lf 34638307581975) (lf 9371873833230728282170) (lf 34638307581975) (lf 34638307581975)) (node (lf 64327135043605) (lf 7305541231908302716936) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135043461982863572) (lf 909809593067323414) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 972878685320454280) (lf 8043744270026546003992) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685058205) (lf 725162012774154252) (lf 12685058205) (lf 12685058205)) (node (lf 52232909840411) (lf 909804095509004300) (lf 52232909840411) (lf 52232909840411)) (node (lf 114852675792889672658288700) (lf 909811794372542490) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319057) (lf 8043555122140730982430) (lf 1319057) (lf 1319057)) (node (lf 179225630408775) (lf 141297311383574) (lf 179225630408775) (lf 179225630408775)) (node (lf 778329) (lf 8781559983183671934988) (lf 778329) (lf 778329)) (node (lf 3522841) (lf 7453367402570055188518) (lf 3522841) (lf 3522841)))) (node (node (node (lf 352283) (lf 3441009) (lf 9224444002425929318470) (lf 352283)) (node (lf 3288719405) (lf 9371783754641110941742) (lf 3288719405) (lf 3288719405)) (node (lf 122609439662223) (lf 107759387836449) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507192090831) (lf 7248101396) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7674638256168252833928) (lf 7895918111459421437968) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015642742935) (lf 9371900864724097204300) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426781003847) (lf 738665108498317320) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204444672183) (lf 945838392368316438) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 981886983952629915) (lf 7895918118056491204636) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325179) (lf 141296640294924) (lf 17114325179) (lf 17114325179)) (node (lf 138003676356763) (lf 693631311247785996) (lf 138003676356763) (lf 138003676356763)) (node (lf 115457138711704186097745982) (lf 9002758795676143108132) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 127005875364007) (lf 7822257243650597011486) (lf 127005875364007) (lf 127005875364007)) (node (lf 119310502125765) (lf 1157536165243994138) (lf 119310502125765) (lf 119310502125765)) (node (lf 1777873) (lf 6051207674188580175886) (lf 1777873) (lf 1777873)) (node (lf 3309863) (lf 9002956955159259398182) (lf 3309863) (lf 3309863)))) (node (node (node (lf 112710479126669) (lf 3506553) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686381) (lf 9298140893534214635566) (lf 16174686381) (lf 16174686381)) (node (lf 7583965201) (lf 141300801044554) (lf 7583965201) (lf 7583965201)) (node (lf 1974385) (lf 115455969345556) (lf 1974385) (lf 1974385))) (node (node (lf 30238650343447) (lf 9371864802941729341456) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622839) (lf 9372062999808240975958) (lf 16711622839) (lf 16711622839)) (node (lf 135804116164759) (lf 74774038790152) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712130805) (lf 9076536759274302636058) (lf 16712130805) (lf 16712130805))) (node (node (lf 990879889489084556) (lf 6863008536317934354460) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1564849) (lf 909815644944941070) (lf 1564849) (lf 1564849)) (node (lf 6241820701) (lf 9002749775282748817420) (lf 6241820701) (lf 6241820701)) (node (lf 2105597) (lf 9002893903664964468772) (lf 2105597) (lf 2105597))) (node (node (lf 11879653543) (lf 9150566932148176764958) (lf 11879653543) (lf 11879653543)) (node (lf 1486237360290627659) (lf 891802896977936420) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 958533) (lf 7748371179367729233934) (lf 958533) (lf 958533)) (node (lf 3424567) (lf 1107993268392067114) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 40133852274697) (lf 3457357) (lf 135247849947178) (lf 40133852274697)) (node (lf 103365905588388) (lf 9371765739143089799212) (lf 103365905588388) (lf 103365905588388)) (node (lf 121509793849541) (lf 1157536166049300518) (lf 121509793849541) (lf 121509793849541)) (node (lf 16711753897) (lf 909805197302775822) (lf 16711753897) (lf 16711753897))) (node (node (lf 43433863667727) (lf 878288799225069596) (lf 43433863667727) (lf 43433863667727)) (node (lf 11363716799950966136852) (lf 8855401025763917086774) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 133605361377491) (lf 1126030759531855982) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867093) (lf 8781388851895389683734) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13745439023113) (lf 9371729699350954491928) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107771) (lf 738678858701897736) (lf 8389107771) (lf 8389107771)) (node (lf 14564384921) (lf 6051171644292049518604) (lf 14564384921) (lf 14564384921)) (node (lf 9372081034555501134042) (lf 7453367395972985421850) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 8191075032088930599054) (lf 8855419025868775440412) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 5704851525) (lf 1157509776696098838) (lf 5704851525) (lf 5704851525)) (node (lf 8523603999) (lf 7453367388276404027404) (lf 8523603999) (lf 8523603999)) (node (lf 3522833) (lf 1098968476817391652) (lf 3522833) (lf 3522833)))) (node (node (node (lf 756688309946753156) (lf 3408225) (lf 1098986069003436100) (lf 756688309946753156)) (node (lf 131403519221927) (lf 9372080991117006307372) (lf 131403519221927) (lf 131403519221927)) (node (lf 61028197523471) (lf 10805411882) (lf 61028197523471) (lf 61028197523471)) (node (lf 68726792233005) (lf 909817289648668692) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 82209907356971112272592904) (lf 1144052856904466556) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 11437512784544570728470) (lf 9150566947541339553850) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 134704738771155) (lf 8781280757807751200776) (lf 134704738771155) (lf 134704738771155)) (node (lf 1135043461982617780) (lf 1098960780235456534) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 50029859676187) (lf 9372026936926361485336) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341815) (lf 738678858970333196) (lf 4228341815) (lf 4228341815)) (node (lf 67626072694811) (lf 1107962482066096140) (lf 67626072694811) (lf 67626072694811)) (node (lf 139105067245757) (lf 945840591391571994) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 99517145063557) (lf 8043564129339985739806) (lf 99517145063557) (lf 99517145063557)) (node (lf 127007486189767) (lf 1157560354231730198) (lf 127007486189767) (lf 127007486189767)) (node (lf 1056857) (lf 945832894810177548) (lf 1056857) (lf 1056857)) (node (lf 3473693) (lf 9224254833649393369126) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1155085) (lf 3539313) (lf 9002956974950468698186) (lf 1155085)) (node (lf 3288703017) (lf 9298077843139431333934) (lf 3288703017) (lf 3288703017)) (node (lf 8191291231262545068174) (lf 1157559257807093828) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735727) (lf 137447141097492) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1269907) (lf 7379472327789397770256) (lf 1269907) (lf 1269907)) (node (lf 9076653869361651826838) (lf 9372062994310682837068) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151126) (lf 7748371176069194350600) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310323415) (lf 1125982378402873366) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 15944730714125) (lf 9297870667660967264284) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819226783) (lf 1157562552583929868) (lf 12819226783) (lf 12819226783)) (node (lf 138003407790235) (lf 693631315676971020) (lf 138003407790235) (lf 138003407790235)) (node (lf 140204310388959) (lf 909817289648717860) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 126456052433063) (lf 9150422816960100646942) (lf 126456052433063) (lf 126456052433063)) (node (lf 114912455614601) (lf 141297579819034) (lf 114912455614601) (lf 114912455614601)) (node (lf 1712289) (lf 6125012664882062114830) (lf 1712289) (lf 1712289)) (node (lf 3457321) (lf 1098969576329019430) (lf 3457321) (lf 3457321)))) (node (node (node (lf 112711552835717) (lf 3244411) (lf 112711552835717) (lf 112711552835717)) (node (lf 8855234388183685070992) (lf 9372062977818008420398) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14027448465) (lf 1157562556744679498) (lf 14027448465) (lf 14027448465)) (node (lf 16175194321) (lf 1099009158747635732) (lf 16175194321) (lf 16175194321))) (node (node (lf 1252047977422454807) (lf 9372026932528314974224) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12416524441) (lf 9298276025712291807322) (lf 12416524441) (lf 12416524441)) (node (lf 9076798002144061571270) (lf 7453367386077380771848) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712114361) (lf 7305658335394219212826) (lf 16712114361) (lf 16712114361))) (node (node (lf 1302559) (lf 7600896313666168111132) (lf 1302559) (lf 1302559)) (node (lf 1548465) (lf 141296774512654) (lf 1548465) (lf 1548465)) (node (lf 14832853205) (lf 7231871351402665394188) (lf 14832853205) (lf 14832853205)) (node (lf 3350935) (lf 7748524313849688014884) (lf 3350935) (lf 3350935))) (node (node (lf 11879653541) (lf 9372080983420424912926) (lf 11879653541) (lf 11879653541)) (node (lf 129207314800843) (lf 945846092506480676) (lf 129207314800843) (lf 129207314800843)) (node (lf 2023655) (lf 9076536752677232869390) (lf 2023655) (lf 2023655)) (node (lf 3440961) (lf 108858899480618) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 1597587) (lf 3293509) (lf 1071967769371164714) (lf 1597587)) (node (lf 6789194545579406164104) (lf 7379535391378320605224) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1053962173398212802) (lf 1098968479837356068) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911015) (lf 747675610717143054) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828892453732493) (lf 3473789) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16308986037) (lf 9371864822732938641460) (lf 16308986037) (lf 16308986037)) (node (lf 14027399313) (lf 1157560358258262098) (lf 14027399313) (lf 14027399313)) (node (lf 16846332147) (lf 7231817313704694988822) (lf 16846332147) (lf 16846332147))) (node (node (lf 118207768879251) (lf 8043483061248158040088) (lf 118207768879251) (lf 118207768879251)) (node (lf 67624193450011) (lf 141296371245064) (lf 67624193450011) (lf 67624193450011)) (node (lf 9076798001593970114710) (lf 9002920909869565952008) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727731871803) (lf 9224119719063502241818) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 52228882915343) (lf 9297996768450533867548) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105529) (lf 141297310679060) (lf 2105529) (lf 2105529)) (node (lf 16980353237) (lf 9224119711366920847372) (lf 16980353237) (lf 16980353237)) (node (lf 3547567) (lf 9224263839749136498724) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188989886728962057) (lf 3227987) (lf 891820485607211076) (lf 1188989886728962057)) (node (lf 1433647) (lf 8855355984270085161004) (lf 1433647) (lf 1433647)) (node (lf 990906280989769924) (lf 1157560355305472038) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 136355549610152) (lf 82470620020756) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 95668115996815) (lf 963877534318641198) (lf 95668115996815) (lf 95668115996815)) (node (lf 16443220149) (lf 9372062982216054931510) (lf 16443220149) (lf 16443220149)) (node (lf 8929206034056095482002) (lf 1157562559697469558) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727329169461) (lf 7305658333195195957270) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 84628054252200188107194376) (lf 7379535382582227583000) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8389107757) (lf 891801246032773128) (lf 8389107757) (lf 8389107757)) (node (lf 14564270233) (lf 639588120148426764) (lf 14564270233) (lf 14564270233)) (node (lf 9372076526007534436538) (lf 9076680874462378754074) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 270367) (lf 9372080982320913285148) (lf 270367) (lf 270367)) (node (lf 117111747289221) (lf 882794047717539862) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967038159) (lf 9076680866765797359628) (lf 14967038159) (lf 14967038159)) (node (lf 3277079) (lf 891803990382428198) (lf 3277079) (lf 3277079)))) (node (node (node (lf 122893) (lf 3539297) (lf 9224471022924181962820) (lf 122893)) (node (lf 131404458745999) (lf 9150404811357684154414) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912858267791) (lf 141303753916458) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129856700463) (lf 909818389160312852) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 97316511015053) (lf 5829873768000938803216) (lf 97316511015053) (lf 97316511015053)) (node (lf 135802102669479) (lf 9372080998813587701818) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206597) (lf 6125012661583527231496) (lf 134705007206597) (lf 134705007206597)) (node (lf 69826975031351) (lf 9002893895968383074326) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 120407194837147) (lf 6641539521041959993372) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228309023) (lf 141296639754252) (lf 4228309023) (lf 4228309023)) (node (lf 121510733373595) (lf 7231799293808627335180) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060609204125884) (lf 1107970178648211482) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 98967590576260) (lf 6863008537417445982238) (lf 98967590576260) (lf 98967590576260)) (node (lf 1035945575865442498) (lf 1157516374034399258) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1827025) (lf 1107962482066817036) (lf 1827025) (lf 1827025)) (node (lf 3473695) (lf 9002902911963730853926) (lf 3473695) (lf 3473695)))) (node (node (node (lf 42333143965709) (lf 3309943) (lf 1098993765584830546) (lf 42333143965709)) (node (lf 7583703057) (lf 9150512897748741242926) (lf 7583703057) (lf 7583703057)) (node (lf 5436465225) (lf 1157555959406379078) (lf 5436465225) (lf 5436465225)) (node (lf 140203773255855) (lf 1107993268392067092) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 46732801155093) (lf 7379517363785671557136) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120639541) (lf 9298239990318203011150) (lf 8120639541) (lf 8120639541)) (node (lf 119311441649815) (lf 7748380183268449107976) (lf 119311441649815) (lf 119311441649815)) (node (lf 9150697582724241866934) (lf 738675004102967322) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 51129237020685) (lf 8043555121041219354652) (lf 51129237020685) (lf 51129237020685)) (node (lf 516153) (lf 747686058359308302) (lf 516153) (lf 516153)) (node (lf 9224362949183415074970) (lf 738667307521572876) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9445881518900173848766) (lf 1107975676205809700) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10920724719606218145800) (lf 9371864810638310735902) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14564270277) (lf 1157516374705487908) (lf 14564270277) (lf 14564270277)) (node (lf 1990891) (lf 8781343811501069385742) (lf 1990891) (lf 1990891)) (node (lf 3391789) (lf 9224471006431507546150) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 13221568645) (lf 3260743) (lf 115455969345578) (lf 13221568645)) (node (lf 59926403964965) (lf 7896161319033439420456) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551710733) (lf 1157562554194542628) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175128777) (lf 78072573673486) (lf 16175128777) (lf 16175128777))) (node (node (lf 2080514063) (lf 3383707) (lf 2080514063) (lf 2080514063)) (node (lf 133053390700724) (lf 8043618185729653817398) (lf 133053390700724) (lf 133053390700724)) (node (lf 1522266157846528083) (lf 134151224066156) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16577880275) (lf 8781343815899115896854) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782210711) (lf 7379454317788934766616) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819325083) (lf 141303216980001) (lf 12819325083) (lf 12819325083)) (node (lf 5973385241) (lf 1107960283043561480) (lf 5973385241) (lf 5973385241)) (node (lf 140204713140467) (lf 945840589646413850) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 86441664369572614550798350) (lf 8043681221830785957916) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 9445588753034933305504) (lf 107762944606228) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087631) (lf 945832893065019404) (lf 6376087631) (lf 6376087631)) (node (lf 3293449) (lf 9002920925262728740900) (lf 3293449) (lf 3293449)))) (node (node (node (lf 92919001325701) (lf 3391829) (lf 8781560013969997512772) (lf 92919001325701)) (node (lf 25841409253391) (lf 8855364991469339918380) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523139655) (lf 141300398063658) (lf 44535523139655) (lf 44535523139655)) (node (lf 137454927306954) (lf 909811792090447892) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 113261375897743) (lf 963880284506996808) (lf 113261375897743) (lf 113261375897743)) (node (lf 1098981675520925860) (lf 8043708259921224646714) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 64327135158341) (lf 6124949611188743929864) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028021) (lf 9076545764274534137878) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 972865490711134344) (lf 8043681219631762702360) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12685107357) (lf 725157614727577612) (lf 12685107357) (lf 12685107357)) (node (lf 67626206978075) (lf 747674506507747340) (lf 67626206978075) (lf 67626206978075)) (node (lf 68727732019261) (lf 8781541976481743814682) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1319071) (lf 7822176178857304195102) (lf 1319071) (lf 1319071)) (node (lf 954875284410613892) (lf 1157536164975558678) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 14966972575) (lf 9224263826554996965388) (lf 14966972575) (lf 14966972575)) (node (lf 3424537) (lf 1098969576328478758) (lf 3424537) (lf 3424537)))) (node (node (node (lf 221199) (lf 3309935) (lf 1098987168515063878) (lf 221199)) (node (lf 1071961176731410574) (lf 8855274920576303972398) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 113813078204559) (lf 909834887673495620) (lf 113813078204559) (lf 113813078204559)) (node (lf 1648379043718479918) (lf 108856349114388) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 114908697043081) (lf 9371648630159615164432) (lf 114908697043081) (lf 114908697043081)) (node (lf 12282290327) (lf 8043744296414825070664) (lf 12282290327) (lf 12282290327)) (node (lf 1098999269653364932) (lf 7748326140072920563720) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905775538391) (lf 9224263832052555104278) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 120409073901723) (lf 7526983236581629083676) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325111) (lf 909815644810723340) (lf 12819325111) (lf 12819325111)) (node (lf 122610245066907) (lf 9076473701182937939980) (lf 122610245066907) (lf 122610245066907)) (node (lf 69826975227999) (lf 7453232293481722200100) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 161631833489447) (lf 7379535385880762466334) (lf 161631833489447) (lf 161631833489447)) (node (lf 48933166964745) (lf 882790198017556506) (lf 48933166964745) (lf 48933166964745)) (node (lf 1810641) (lf 747675606019375118) (lf 1810641) (lf 1810641)) (node (lf 3211559) (lf 8781559997477323096102) (lf 3211559) (lf 3211559)))) (node (node (node (lf 95117487743109) (lf 3424633) (lf 1108019656671527020) (lf 95117487743109)) (node (lf 16174686383) (lf 9150548926545760272430) (lf 16174686383) (lf 16174686383)) (node (lf 5436448785) (lf 1157562556476244038) (lf 5436448785) (lf 5436448785)) (node (lf 9372026984762365821102) (lf 111057922768916) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1243039680132481045) (lf 7822320286348798918672) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12416639157) (lf 9372081013107238862932) (lf 12416639157) (lf 12416639157)) (node (lf 122609976631447) (lf 891787497708011528) (lf 122609976631447) (lf 122609976631447)) (node (lf 113643749955258445950812216) (lf 7748371185964799000602) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 103914386186381) (lf 8043564128240474112028) (lf 103914386186381) (lf 103914386186381)) (node (lf 96718788214909369626001440) (lf 882794047180668942) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369947) (lf 7748371178268217606156) (lf 8389369947) (lf 8389369947)) (node (lf 1056889) (lf 7748515306650433257508) (lf 1056889) (lf 1056889))) (node (node (lf 92919941079177) (lf 8855401012569777553438) (lf 92919941079177) (lf 92919941079177)) (node (lf 7969930299079227113608) (lf 141298250367012) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 958573) (lf 7231862345302922264590) (lf 958573) (lf 958573)) (node (lf 3391797) (lf 107759387836458) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 882795696314450053) (lf 3457353) (lf 1126015363751493674) (lf 882795696314450053)) (node (lf 97318390243469) (lf 7600842279266732589100) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114897932) (lf 1157532867514368038) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16712081609) (lf 882783599538503694) (lf 16712081609) (lf 16712081609))) (node (node (lf 43433863553039) (lf 3539327) (lf 43433863553039) (lf 43433863553039)) (node (lf 1482805) (lf 9371873831031705026614) (lf 1482805) (lf 1482805)) (node (lf 120410953392339) (lf 141304022384748) (lf 120410953392339) (lf 120410953392339)) (node (lf 1990867) (lf 7305649325995941199894) (lf 1990867) (lf 1990867))) (node (node (lf 963870386419859607) (lf 7379481339386699038744) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4094124085) (lf 725157614459142152) (lf 4094124085) (lf 4094124085)) (node (lf 14564384981) (lf 9224470989938833129480) (lf 14564384981) (lf 14564384981)) (node (lf 140204578791611) (lf 1107970178647670810) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 122606218076303) (lf 8043735265026314502172) (lf 122606218076303) (lf 122606218076303)) (node (lf 1728707) (lf 10805411860) (lf 1728707) (lf 1728707)) (node (lf 6376054815) (lf 1107962482066276364) (lf 6376054815) (lf 6376054815)) (node (lf 3440913) (lf 8781596025174830497828) (lf 3440913) (lf 3440913)))) (node (node (node (lf 110511187435657) (lf 3539287) (lf 945863681135755332) (lf 110511187435657)) (node (lf 61027123585039) (lf 9298140892434703007788) (lf 61027123585039) (lf 61027123585039)) (node (lf 43435743043599) (lf 141300800765994) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727060930605) (lf 90162772344852) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 44531361882121) (lf 963886881576763476) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424633159703) (lf 8043735281518988918842) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400632852) (lf 7453115184498247565320) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135043461982863540) (lf 945838390623158294) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1269787) (lf 8855401009271242670104) (lf 1269787) (lf 1269787)) (node (lf 16980091061) (lf 1157507577001721868) (lf 16980091061) (lf 16980091061)) (node (lf 67626341195803) (lf 945832893064839180) (lf 67626341195803) (lf 67626341195803)) (node (lf 114852675792889672121417788) (lf 8781559990880253329434) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1351717) (lf 6862972508620426952734) (lf 1351717) (lf 1351717)) (node (lf 179226167279687) (lf 1157555956185153558) (lf 179226167279687) (lf 179226167279687)) (node (lf 778321) (lf 9002920912068589207564) (lf 778321) (lf 778321)) (node (lf 3375389) (lf 882796793678037030) (lf 3375389) (lf 3375389)))) (node (node (node (lf 614427) (lf 3457393) (lf 9224480031222948347974) (lf 614427)) (node (lf 3288719401) (lf 7600959373956556062766) (lf 3288719401) (lf 3288719401)) (node (lf 131405532684431) (lf 141300398391364) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192090799) (lf 130849266024468) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10403111059) (lf 8043492064049366286352) (lf 10403111059) (lf 10403111059)) (node (lf 135802505322663) (lf 8855419052257054507084) (lf 135802505322663) (lf 135802505322663)) (node (lf 47834326425623) (lf 7231862342004387381256) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775308983) (lf 1071939182069121046) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 981886983818403986) (lf 8043492070646436053020) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12819292335) (lf 1098966829160628236) (lf 12819292335) (lf 12819292335)) (node (lf 138003407855819) (lf 7231817308207136849932) (lf 138003407855819) (lf 138003407855819)) (node (lf 140204578889967) (lf 9076545771971115532324) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1035927981531660455) (lf 7896044219945569435678) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 13490512069) (lf 945844442769276954) (lf 13490512069) (lf 13490512069)) (node (lf 2105561) (lf 7231799294908138962958) (lf 2105561) (lf 2105561)) (node (lf 3326247) (lf 9076743931454231822374) (lf 3326247) (lf 3326247)))) (node (node (node (lf 112711552868493) (lf 3539321) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879653521) (lf 9371927869829187059758) (lf 11879653521) (lf 11879653521)) (node (lf 14027448525) (lf 1157555959674814538) (lf 14027448525) (lf 14027448525)) (node (lf 13577380161132323242032) (lf 130849266565140) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 47830836387863) (lf 7896161305839299887120) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416622761) (lf 9372081014206750490710) (lf 12416622761) (lf 12416622761)) (node (lf 135804653068487) (lf 1098953083654062088) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712130777) (lf 9224110711864247484442) (lf 16712130777) (lf 16712130777))) (node (node (lf 990895282853224602) (lf 7379517370382741323804) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1564833) (lf 1157536164438687758) (lf 1564833) (lf 1564833)) (node (lf 8389369933) (lf 9076536751577721241612) (lf 8389369933) (lf 8389369933)) (node (lf 2105593) (lf 9076680879959936892964) (lf 2105593) (lf 2105593))) (node (node (lf 12416524455) (lf 9298140884738121613342) (lf 12416524455) (lf 12416524455)) (node (lf 120410416455883) (lf 1157533966891794468) (lf 120410416455883) (lf 120410416455883)) (node (lf 958501) (lf 738668411462385678) (lf 958501) (lf 958501)) (node (lf 3350935) (lf 1126007667169984554) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 40134926082057) (lf 3490125) (lf 137447141638186) (lf 40134926082057)) (node (lf 96768634421388) (lf 7527109346167288709164) (lf 96768634421388) (lf 96768634421388)) (node (lf 112713566560397) (lf 1157540564095877158) (lf 112713566560397) (lf 112713566560397)) (node (lf 136355549855944) (lf 9002920913168100835342) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 96217938927759) (lf 981891931620196380) (lf 96217938927759) (lf 96217938927759)) (node (lf 93091568025198314593222676) (lf 9298122883533751631926) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8929206034056162730178) (lf 1157562559160598638) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727597867061) (lf 9076536757075279380502) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 31337759301653) (lf 7379508360984463310872) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094074925) (lf 1157515273314795528) (lf 4094074925) (lf 4094074925)) (node (lf 14564368585) (lf 6124958620587021942796) (lf 14564368585) (lf 14564368585)) (node (lf 9372081034555501134010) (lf 7748515301152875118618) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 8191210140627843104918) (lf 9150566931048665137180) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1459212463857270853) (lf 738678859641421846) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070935) (lf 7748515293456293724172) (lf 14967070935) (lf 14967070935)) (node (lf 3178773) (lf 1107975676206350372) (lf 3178773) (lf 3178773)))) (node (node (node (lf 900803498022609028) (lf 3440993) (lf 1107993268392394820) (lf 900803498022609028)) (node (lf 131403519221903) (lf 7379508373079091216430) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644900102929465358) (lf 17247862826) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429788193594314162220) (lf 90167201529876) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 82209907429036952849072140) (lf 7379382255796850196496) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639143) (lf 9298140900131284402234) (lf 12416639143) (lf 12416639143)) (node (lf 121510330785989) (lf 9076428662987640897544) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023543) (lf 1107967979624415254) (lf 2023543) (lf 2023543))) (node (node (lf 50031738724379) (lf 9372080980121890029592) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341807) (lf 1157515273583230988) (lf 4228341807) (lf 4228341807)) (node (lf 67626072629275) (lf 1125976880844013580) (lf 67626072629275) (lf 67626072629275)) (node (lf 139104664395965) (lf 9002956948562189631514) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 99517413499013) (lf 9371729702649489375262) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486466157489772093634) (lf 1125988427595989014) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 729121) (lf 8781596011980690964492) (lf 729121) (lf 729121)) (node (lf 3490077) (lf 7453376409769309945894) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1946296333) (lf 3211639) (lf 1098989367538319434) (lf 1946296333)) (node (lf 3288702993) (lf 9371864819434403758126) (lf 3288702993) (lf 3288702993)) (node (lf 8781587041621250719886) (lf 1107993269130674244) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507191861423) (lf 909834881834975252) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 14161240211) (lf 7527046280379342618640) (lf 14161240211) (lf 14161240211)) (node (lf 3825655861) (lf 9372081008709192351820) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748167) (lf 738665112927502344) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204310192311) (lf 9003083047152732979222) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 33537051025429) (lf 9371657643955939688476) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325167) (lf 1157507577135939598) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956933029675210) (lf 8781343810401557757964) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445881521099734106334) (lf 945846087204552740) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1384489) (lf 9297996769550045495326) (lf 1384489) (lf 1384489)) (node (lf 14564270279) (lf 1157555956453589018) (lf 14564270279) (lf 14564270279)) (node (lf 9445732885817342951584) (lf 693632410759413774) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3506473) (lf 1107976775717978150) (lf 3506473) (lf 3506473)))) (node (node (node (lf 112711552966797) (lf 3375485) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550856885) (lf 9372080992216517935150) (lf 12550856885) (lf 12550856885)) (node (lf 14027432137) (lf 115459526328402) (lf 14027432137) (lf 14027432137)) (node (lf 16175194289) (lf 1126034055449444372) (lf 16175194289) (lf 16175194289))) (node (node (lf 1252047979033067543) (lf 9372080975723843518480) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 16711622825) (lf 9372081016405773746266) (lf 16711622825) (lf 16711622825)) (node (lf 8191327264458147414166) (lf 882780301003620360) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445854497302812229816) (lf 7453232287984164061210) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 17044242358287) (lf 7896044218846057807900) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548449) (lf 1157555955648282638) (lf 1548449) (lf 1548449)) (node (lf 14832853197) (lf 7305658327697637818380) (lf 14832853197) (lf 14832853197)) (node (lf 3416479) (lf 891802893421166628) (lf 3416479) (lf 3416479))) (node (node (lf 101716168319113) (lf 7822203205952626606120) (lf 101716168319113) (lf 101716168319113)) (node (lf 8634058124478226456770) (lf 90170758889508) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1892551) (lf 9224110705267177717774) (lf 1892551) (lf 1892551)) (node (lf 3473729) (lf 1098987168514752554) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 13020315780) (lf 3162439) (lf 1098989367538040874) (lf 13020315780)) (node (lf 1342104577880981547) (lf 8043618178033072422952) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1679437) (lf 1157559255659610148) (lf 1679437) (lf 1679437)) (node (lf 16577781959) (lf 9002758783581515202574) (lf 16577781959) (lf 16577781959))) (node (node (lf 918828892453707908) (lf 3506557) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12550856851) (lf 9371909858729212428340) (lf 12550856851) (lf 12550856851)) (node (lf 16174948497) (lf 1157562557281550418) (lf 16174948497) (lf 16174948497)) (node (lf 16443662547) (lf 7453178242589612261398) (lf 16443662547) (lf 16443662547))) (node (node (lf 118208171548823) (lf 6862900447727854010392) (lf 118208171548823) (lf 118208171548823)) (node (lf 67623924883483) (lf 88520216551438) (lf 67623924883483) (lf 67623924883483)) (node (lf 8120901719) (lf 945830695786921992) (lf 8120901719) (lf 8120901719)) (node (lf 69827243499579) (lf 882790193923702810) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 52231030431771) (lf 9371783744745506291740) (lf 52231030431771) (lf 52231030431771)) (node (lf 1450145) (lf 141297579147284) (lf 1450145) (lf 1450145)) (node (lf 14832803997) (lf 882782497342308364) (lf 14832803997) (lf 14832803997)) (node (lf 3383707) (lf 7748542328248197529636) (lf 3383707) (lf 3383707)))) (node (node (node (lf 84122371432581) (lf 3277139) (lf 9002902928456405270596) (lf 84122371432581)) (node (lf 26941189349415) (lf 9150503889449974857772) (lf 26941189349415) (lf 26941189349415)) (node (lf 990906280989769868) (lf 1125991177113255974) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16846282987) (lf 738675003700232212) (lf 16846282987) (lf 16846282987))) (node (node (lf 113260302041231) (lf 963877534855512118) (lf 113260302041231) (lf 113260302041231)) (node (lf 16443154597) (lf 9372080996614564446262) (lf 16443154597) (lf 16443154597)) (node (lf 1744981) (lf 630578715964833800) (lf 1744981) (lf 1744981)) (node (lf 139104664576213) (lf 7748380190965030502422) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 119307280507017) (lf 8043618169236979400728) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389107741) (lf 141296371859464) (lf 8389107741) (lf 8389107741)) (node (lf 16711884953) (lf 9076437672385918910476) (lf 16711884953) (lf 16711884953)) (node (lf 2072701) (lf 7453376403172240179226) (lf 2072701) (lf 2072701))) (node (node (lf 270365) (lf 6420223629252828135454) (lf 270365) (lf 270365)) (node (lf 954875284611965122) (lf 1157532866440626198) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 17114587351) (lf 9224254819355742208012) (lf 17114587351) (lf 17114587351)) (node (lf 3293463) (lf 909818389160345638) (lf 3293463) (lf 3293463)))) (node (node (node (lf 221197) (lf 3244397) (lf 909835983628353606) (lf 221197)) (node (lf 855780697969049742) (lf 7600896323561772761134) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 131405666967695) (lf 141304022384682) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826438094895) (lf 91266713174036) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 114908697059469) (lf 6862891436130552741904) (lf 114908697059469) (lf 114908697059469)) (node (lf 12819292327) (lf 9371864833728054919240) (lf 12819292327) (lf 12819292327)) (node (lf 990910679573217476) (lf 693629112224530440) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1684415537923154006) (lf 9076680872263355498518) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 102814874558611) (lf 6715326497336932417564) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228243487) (lf 882794047046451212) (lf 4228243487) (lf 4228243487)) (node (lf 138003542139035) (lf 7453160222693544607756) (lf 138003542139035) (lf 138003542139035)) (node (lf 2089087) (lf 747687700915863588) (lf 2089087) (lf 2089087))) (node (node (lf 1368103) (lf 7896026205547059920926) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 88521021145114) (lf 1646665) (lf 1646665)) (node (lf 2105567) (lf 1125976880844734476) (lf 2105567) (lf 2105567)) (node (lf 3490079) (lf 9076689888258703278118) (lf 3490079) (lf 3490079)))) (node (node (node (lf 42334217707533) (lf 3342711) (lf 1108000964973789266) (lf 42334217707533)) (node (lf 11879702701) (lf 9298086850338686091310) (lf 11879702701) (lf 11879702701)) (node (lf 7583965263) (lf 1098987171535028294) (lf 7583965263) (lf 7583965263)) (node (lf 9372026984762366017742) (lf 1126007667169984532) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 46732801187861) (lf 9371765723749927010320) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825541145) (lf 9372026966613175435342) (lf 3825541145) (lf 3825541145)) (node (lf 135804250415255) (lf 747672312182259720) (lf 135804250415255) (lf 135804250415255)) (node (lf 9372063017957162926262) (lf 7231862351899992031258) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 85837127663781805736280084) (lf 9371720694350722990108) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516145) (lf 1157516373229092878) (lf 516145) (lf 516145)) (node (lf 9224371956382669815962) (lf 7231862344203410636812) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105473) (lf 1125990074983727140) (lf 2105473) (lf 2105473))) (node (node (lf 10920724719606218129416) (lf 8043708244528061857822) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 13490495625) (lf 90162772344865) (lf 13490495625) (lf 13490495625)) (node (lf 1925315) (lf 9002704740385986658318) (lf 1925315) (lf 1925315)) (node (lf 3457325) (lf 891820483057057834) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 11074117765) (lf 3293511) (lf 1071972167417741354) (lf 11074117765)) (node (lf 59926403964941) (lf 9372026945722454507560) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388872717) (lf 91270269976614) (lf 44535388872717) (lf 44535388872717)) (node (lf 16711999689) (lf 1098956382188945422) (lf 16711999689) (lf 16711999689))) (node (node (lf 3154255887) (lf 3441023) (lf 3154255887) (lf 3154255887)) (node (lf 133053122248850) (lf 9371846809433940754486) (lf 133053122248850) (lf 133053122248850)) (node (lf 185823237144659) (lf 141303619682412) (lf 185823237144659) (lf 185823237144659)) (node (lf 2023667) (lf 9002704744784033169430) (lf 2023667) (lf 2023667))) (node (node (lf 819742003801809042) (lf 7822176175558769311768) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 16845889723) (lf 137449759055994) (lf 16845889723) (lf 16845889723)) (node (lf 8120901705) (lf 1125974681821478920) (lf 8120901705) (lf 8120901705)) (node (lf 140204713140459) (lf 84669643440154) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 86441664369572614550765582) (lf 8043699236229295472668) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1614019) (lf 141300398063636) (lf 1614019) (lf 1614019)) (node (lf 8523604059) (lf 76973062045708) (lf 8523604059) (lf 8523604059)) (node (lf 3391755) (lf 9076707901557701165092) (lf 3391755) (lf 3391755)))) (node (node (node (lf 110511187370117) (lf 3424597) (lf 9002920942854914785348) (lf 110511187370117)) (node (lf 61026049810471) (lf 9371873825534146887724) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028331806791) (lf 108862456250410) (lf 61028331806791) (lf 61028331806791)) (node (lf 8389533805) (lf 84669643309076) (lf 8389533805) (lf 8389533805))) (node (node (lf 1187857) (lf 963882483530252364) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 8855364999165921312826) (lf 1499191) (lf 1499191)) (node (lf 46734814781461) (lf 630578717441228808) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641074869) (lf 882787994900447254) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 972878685320454294) (lf 9371864807339775852568) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 16980091067) (lf 88520081440780) (lf 16980091067) (lf 16980091067)) (node (lf 52232909905995) (lf 76968632680460) (lf 52232909905995) (lf 52232909905995)) (node (lf 68727329366109) (lf 9002902905366661087258) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1319069) (lf 8043537107742221467678) (lf 1319069) (lf 1319069)) (node (lf 1630279) (lf 1157540563022135318) (lf 1630279) (lf 1630279)) (node (lf 17114587295) (lf 7748542315054057996300) (lf 17114587295) (lf 17114587295)) (node (lf 3473689) (lf 1125991174495354918) (lf 3473689) (lf 3473689)))) (node (node (node (lf 352271) (lf 3375473) (lf 1107994367904022598) (lf 352271)) (node (lf 8781505959783715618958) (lf 9150422825756193669166) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609439694991) (lf 1157536168062566468) (lf 122609439694991) (lf 122609439694991)) (node (lf 1648386740299874350) (lf 111055640805396) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 7674638256168252850316) (lf 6862900443329807499280) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16577388711) (lf 9372026963314640552008) (lf 16577388711) (lf 16577388711)) (node (lf 1098999269854716100) (lf 693629116653715464) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 140204444672231) (lf 909809595349286934) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 837756402579759250) (lf 7600770212876601507868) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819325103) (lf 945844441829752844) (lf 12819325103) (lf 12819325103)) (node (lf 138003676356811) (lf 6051225687487578062860) (lf 138003676356811) (lf 138003676356811)) (node (lf 115457138711704186634747966) (lf 7748380198661611896868) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 161631833538599) (lf 7527109338470707314718) (lf 161631833538599) (lf 161631833538599)) (node (lf 12101460473106039078920) (lf 1157533966220705818) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2105565) (lf 78068144308238) (lf 2105565) (lf 2105565)) (node (lf 3227943) (lf 9002920926362240368678) (lf 3227943) (lf 3227943)))) (node (node (node (lf 112709673787525) (lf 3449251) (lf 9224471046013926146158) (lf 112709673787525)) (node (lf 11879686313) (lf 9298122879135705120814) (lf 11879686313) (lf 11879686313)) (node (lf 7583965257) (lf 945866983227408458) (lf 7583965257) (lf 7583965257)) (node (lf 9372026984762097385646) (lf 1071967769371164692) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1243039680132513813) (lf 7896107262643771342864) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12416639145) (lf 9298239994716249522262) (lf 12416639145) (lf 12416639145)) (node (lf 135804116164807) (lf 909801896485928968) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872528070710259286072) (lf 738675008532152346) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 121506572230797) (lf 7379508363183486566428) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564861) (lf 1157532865903755278) (lf 1564861) (lf 1564861)) (node (lf 6241869853) (lf 738667311950757900) (lf 6241869853) (lf 6241869853)) (node (lf 1056881) (lf 882795694166409252) (lf 1056881) (lf 1056881))) (node (node (lf 11342766245) (lf 9371909846634584522782) (lf 11342766245) (lf 11342766245)) (node (lf 1663051) (lf 882795697723179044) (lf 1663051) (lf 1663051)) (node (lf 892997) (lf 7305649321597894688782) (lf 892997) (lf 892997)) (node (lf 3424565) (lf 1071964470836232234) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1122313) (lf 3260747) (lf 130849266565162) (lf 1122313)) (node (lf 103915460010125) (lf 8855220876281263800364) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082885) (lf 891803996489564198) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712081577) (lf 9002893891570336563214) (lf 16712081577) (lf 16712081577))) (node (node (lf 5301854223) (lf 963877532305375248) (lf 5301854223) (lf 5301854223)) (node (lf 64324987297813) (lf 9371900852629469298742) (lf 64324987297813) (lf 64324987297813)) (node (lf 118211795902611) (lf 1157559260625666158) (lf 118211795902611) (lf 118211795902611)) (node (lf 2007157) (lf 7453223278585886048278) (lf 2007157) (lf 2007157))) (node (node (lf 963870386419851410) (lf 7600842268271616311320) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4094124077) (lf 141296371138568) (lf 4094124077) (lf 4094124077)) (node (lf 14564384969) (lf 639588114242846732) (lf 14564384969) (lf 14564384969)) (node (lf 140204578660539) (lf 1125984577425588250) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 105014031999119) (lf 9371900838335818137628) (lf 105014031999119) (lf 105014031999119)) (node (lf 1613893) (lf 17247862804) (lf 1613893) (lf 1613893)) (node (lf 8523604047) (lf 1125976880844193804) (lf 8523604047) (lf 8523604047)) (node (lf 3457297) (lf 9224317882944665042980) (lf 3457297) (lf 3457297)))) (node (node (node (lf 110512261177481) (lf 3318163) (lf 9002956971651933814852) (lf 110512261177481)) (node (lf 91277957943850287122137102) (lf 9371927868729675431980) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028197556239) (lf 115459526115370) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129722466349) (lf 882795691481792532) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 44533509398537) (lf 981902379597906006) (lf 44533509398537) (lf 44533509398537)) (node (lf 11437260579666835849238) (lf 8043744288718243676218) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 102762974726248130400518164) (lf 7748263089678137262088) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1117027414004367540) (lf 82470620184598) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 2080612379) (lf 9371909843336049639448) (lf 2080612379) (lf 2080612379)) (node (lf 12684992669) (lf 725164211797442572) (lf 12684992669) (lf 12684992669)) (node (lf 67626072694859) (lf 76973061865484) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792886373586534460) (lf 9002920919765170602010) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 99517413531813) (lf 7600842271570151194654) (lf 99517413531813) (lf 99517413531813)) (node (lf 179226167328839) (lf 1098966829831716886) (lf 179226167328839) (lf 179226167328839)) (node (lf 761945) (lf 9076707888363561631756) (lf 761945) (lf 761945)) (node (lf 3391773) (lf 8781532975879558823974) (lf 3391773) (lf 3391773)))) (node (node (node (lf 614443) (lf 3482023) (lf 945866979670638666) (lf 614443)) (node (lf 3288719377) (lf 8855337970971087274030) (lf 3288719377) (lf 3288719377)) (node (lf 131406606491791) (lf 1071964474259128388) (lf 131406606491791) (lf 131406606491791)) (node (lf 140203907735783) (lf 134148203560980) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1237139) (lf 6420223621556246741008) (lf 1237139) (lf 1237139)) (node (lf 135802505322647) (lf 9298140910026889052236) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426781003799) (lf 7305649318299359805448) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204310421719) (lf 1098960780235997206) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 981886983952621714) (lf 8855148809891132719132) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819292319) (lf 1157559254048997388) (lf 12819292319) (lf 12819292319)) (node (lf 120410684874907) (lf 7305604284502109274124) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204578889919) (lf 882795691481841700) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 126455515512999) (lf 8043618172535514284062) (lf 126455515512999) (lf 126455515512999)) (node (lf 110514274869385) (lf 1157540563290570778) (lf 110514274869385) (lf 110514274869385)) (node (lf 1777825) (lf 675618016679084046) (lf 1777825) (lf 1777825)) (node (lf 3408169) (lf 9224317884044176670758) (lf 3408169) (lf 3408169)))) (node (node (node (lf 95118293049477) (lf 3187075) (lf 95118293049477) (lf 95118293049477)) (node (lf 16174686377) (lf 9298239972726016966702) (lf 16174686377) (lf 16174686377)) (node (lf 14027448521) (lf 1157559258209747018) (lf 14027448521) (lf 14027448521)) (node (lf 13577380161132323012656) (lf 134148204101652) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 47832447000599) (lf 8043735258429244735504) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416622745) (lf 9298239996915272777818) (lf 12416622745) (lf 12416622745)) (node (lf 122609976533143) (lf 1107960283043020808) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130745) (lf 747682203357724698) (lf 16712130745) (lf 16712130745))) (node (node (lf 8117414157133615939724) (lf 8043600157037493141532) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 2105535) (lf 945844441963970574) (lf 2105535) (lf 2105535)) (node (lf 6241755165) (lf 9224110704167666089996) (lf 6241755165) (lf 6241755165)) (node (lf 2105585) (lf 9224254832549881741348) (lf 2105585) (lf 2105585))) (node (node (lf 11342766217) (lf 9371927861033094037534) (lf 11342766217) (lf 11342766217)) (node (lf 129206509478091) (lf 909817295487451172) (lf 129206509478091) (lf 129206509478091)) (node (lf 565285) (lf 8781388847497343172622) (lf 565285) (lf 565285)) (node (lf 3375425) (lf 909835981346619434) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1188972293469110281) (lf 3539279) (lf 1108019656671526954) (lf 1188972293469110281)) (node (lf 103365905588364) (lf 8043618180232095678508) (lf 103365905588364) (lf 103365905588364)) (node (lf 121509793849485) (lf 141298385125414) (lf 121509793849485) (lf 121509793849485)) (node (lf 136355549855912) (lf 945833994321805326) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 113810124972175) (lf 878304192522305566) (lf 113810124972175) (lf 113810124972175)) (node (lf 12416622757) (lf 9371909859828724056118) (lf 12416622757) (lf 12416622757)) (node (lf 8043744303020015894674) (lf 1157560360539963508) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131061) (lf 9224110709665224228886) (lf 8121131061) (lf 8121131061))) (node (node (lf 48929945346069) (lf 7379517368183718068248) (lf 48929945346069) (lf 48929945346069)) (node (lf 4094074909) (lf 88519813185544) (lf 4094074909) (lf 4094074909)) (node (lf 16711885013) (lf 639588115719241740) (lf 16711885013) (lf 16711885013)) (node (lf 9372081034555501002938) (lf 882790196608270362) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 8191210140627843104910) (lf 9298140883638609985564) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117111747322053) (lf 1157516373765963798) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070927) (lf 882782500026875916) (lf 14967070927) (lf 14967070927)) (node (lf 3293461) (lf 1125990074984267812) (lf 3293461) (lf 3293461)))) (node (node (node (lf 900812294115631236) (lf 3473761) (lf 1126007667170312260) (lf 900812294115631236)) (node (lf 105015105872015) (lf 7600869301964008489006) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858300615) (lf 141303216980010) (lf 114912858300615) (lf 114912858300615)) (node (lf 1957999) (lf 1098968476816801812) (lf 1957999) (lf 1957999))) (node (node (lf 82209907429036952849072136) (lf 7895891089861657165840) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416639127) (lf 9371927876426256826426) (lf 12416639127) (lf 12416639127)) (node (lf 134705007206611) (lf 6051171642093026263048) (lf 134705007206611) (lf 134705007206611)) (node (lf 69827109511255) (lf 1125982378402332694) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 6107160603) (lf 6198817663272125448220) (lf 6107160603) (lf 6107160603)) (node (lf 4228341791) (lf 747686058225090572) (lf 4228341791) (lf 4228341791)) (node (lf 121510733439179) (lf 5682272791614206427148) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606975708) (lf 9076743924857162055706) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 98967590600869) (lf 6862999530218191224862) (lf 98967590600869) (lf 98967590600869)) (node (lf 963883583378350274) (lf 1157562553255018518) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 106390194915959185433296928) (lf 9002956940865608237068) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3359007) (lf 7748524314949199642662) (lf 3359007) (lf 3359007)))) (node (node (node (lf 5167521805) (lf 3228023) (lf 1107996566927278154) (lf 5167521805)) (node (lf 7583703085) (lf 7822347324439237607470) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092566125297806) (lf 909835987185123398) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773485263) (lf 107759387836436) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1728659) (lf 9371720687753653223440) (lf 1728659) (lf 1728659)) (node (lf 3825655833) (lf 9371909873022863589454) (lf 3825655833) (lf 3825655833)) (node (lf 135804250415315) (lf 9076536749378697986056) (lf 135804250415315) (lf 135804250415315)) (node (lf 9372063017957968363734) (lf 9224443976037650251798) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 51129237069845) (lf 7379454319987958022172) (lf 51129237069845) (lf 51129237069845)) (node (lf 17114325151) (lf 1157509776159227918) (lf 17114325151) (lf 17114325151)) (node (lf 8191345281055680184474) (lf 9002704739286475030540) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445881521099734106302) (lf 90167201579044) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 22542605918217) (lf 9371783745845017919518) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490512009) (lf 1157559254988521498) (lf 13490512009) (lf 13490512009)) (node (lf 1925351) (lf 7231817309306648477710) (lf 1925351) (lf 1925351)) (node (lf 3195179) (lf 1125991174495895590) (lf 3195179) (lf 3195179)))) (node (node (node (lf 774704907479523460) (lf 3391869) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12282405011) (lf 9371765743541136310324) (lf 12282405011) (lf 12282405011)) (node (lf 16174948557) (lf 141301337915474) (lf 16174948557) (lf 16174948557)) (node (lf 16174948529) (lf 6051225692985136201750) (lf 16174948529) (lf 16174948529))) (node (node (lf 1252047979033116695) (lf 5829873772398985314328) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16711622809) (lf 9372063014101892137072) (lf 16711622809) (lf 16711622809)) (node (lf 9076798002144061571222) (lf 9002893888271801679880) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056315) (lf 7748380193164053757978) (lf 2056315) (lf 2056315))) (node (node (lf 34636696870935) (lf 8043618171436002656284) (lf 34636696870935) (lf 34636696870935)) (node (lf 2105533) (lf 1107974028549603342) (lf 2105533) (lf 2105533)) (node (lf 16980353243) (lf 7453232280287582666764) (lf 16980353243) (lf 16980353243)) (node (lf 3449251) (lf 8781541981979301953572) (lf 3449251) (lf 3449251))) (node (node (lf 12416524453) (lf 7379508369780556333096) (lf 12416524453) (lf 12416524453)) (node (lf 981897982156300482) (lf 141298250907684) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1892519) (lf 747675606287958030) (lf 1892519) (lf 1892519)) (node (lf 3506497) (lf 1107994367903711274) (lf 3506497) (lf 3506497)))))))
set_option maxRecDepth 524288 in
private def p32337 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5a40b59173098e141c2898a9f1246125c8bbd0cf22ed45e63b88775154a17541c5838505d645fc8b04b298ee21dd45528a970a161dcc553869b0eee2a8c33a8633152218d450d876707120dfc378886d0efe1e548bc915f1652239c13286bb0d6645bc2f0915b044545e63b88775154a2a5c2858773154e1a6c3b386f110da1dfc3ca8777154619d43198a910c6a286c2ec85cf22f245bc1f38428a2df016c03a88e7035645ba33ac7710eea2a943bb8aa30ee62a9c3b38b2707be0f9c8bc867510a61dfc436917f22fa2a5c34d850b0de145f63b88775154a2c9c8bf83df07ce1ddc55191790cea214c3bf87d918aa45f428989230072280c2fb81e6a2ff0ba41758a030072248a8becb2707be0f9c3b88777154645e433a88530efe21b43ba8aa50ece17542e7917b8de22a5634b84ce8ceb1dc43bb8aa30ece17642e785c70cf219d4235846708e618fc5488a9511ce10a40618460a2f3098c1328a03006e239a8bbc5d507160e1409951758ee21ddc5518773154e0e7c548863307ce2c9a8b9c1350ee21dd4552877715461dcc55387670bb217542e7838b06fe133c0ba869712f21bc48b3815b10da18d4319877f14362a443ca842900ea239c8b8c26522df11cc060516d84ca11cc33c516b86421cda8b4c97900fa05e28b3c3270af21bc439b886b22cb220443f5163a2be239c00c91618266248a8afc5d907160e248af50a1a142187a8afc07501a5201641b88048f671e143d9515d8af20c9c0b4515b836e187a8acc0db062519be61e8b5304162ffa336c66f0bbe19b28abcb57009231028aac5cf07160dfc0bc50c58d2243128a9c6930622036c1494c1f987a322c1178c1ea2a331b42198c9ca1331a2484c514f8622053a8a6c6032279452e0c8815090ef008c3e5c7cb0f1321dc3c451498002173c1c5837f02a2451e0358178a18b1dcc3b8871b0ab22f7a3eac7d5218a0ed28a2c4f12279450e06e8006a2831dc42d585dca27f09bc0db8204a27b0e441e2512b88fa44aa89dc477000e445c1c783eca2730ddc2e3819e828f051c0035137835e05d2888c5bf222220f2886c5bf221a12da89ac5bf0ea2222c41c5133866606bc0a48174a24f06bc2c09126a26306bc196834d071944be34285eaa25b099c10f512b873e0fb2894c8090769449e2cf85dca24b14742645119871e11dc2cf8b8b223217741fa851d07592d265a38b4907192e2e2bd857d07592e265c58b890719448e3fc836ca23311dc88c85dca2430fd4213511f871e0eaa884d10906d944761c783aca2371a0c370511987a6116a88bc391000d1b9e0f982da8dc71b8c2f086e6a22b1a2c36f51138f0a2112888c6ef221f1dfc436510d9076442e440882c90831e0c42085be903b170c22d47e98aea18ec10984150fd2210c40e51098fee222e446888a8f4721e43d151079f2e14e47c85105861e0b1c881c69305252cee59e8b3b071930360db82189817302c606838c8fdf06c487985d507191ee630d86b2853b05ac14e87b910de1fba880c68b0bd543fe30585eaa1fb0cc4137838c825706c409550fb8bda3eaa607cc0f18220e3287cc5ff0bd543de72985ed1cad43d62498c2d985a1e8a098c1b10a4a04c2879c1b1026106660d68351033143c61c785eaa1df30b43e650b389aa42cc1da50ed8c0217aa875c6270bd543a62fc87550dd10ef61c883bca1cf22043db50e58ede19dc1b6885510ae1ff2871c88110a14386412887b90c221ea86fc68f0bd520c64468830a1bb1a3c37250db8fa21e9642587a495cb1ddc3b9877115d2190c57250d9845e08cc5b550d78b9e171c1c583770296158406c819ca1ab1ddc3b9877114fa29e43198a5ca1a7173c2e380df01b61582868c38906ee18a412450cf8bb2173c003800d219b002421450cb87120dfc00980110445430686083b2901f20dc407477b8faa124c3bd882aa1931dec3ea50c78faa0edc862c77b1021430e3bb87750c3a187c1e381dd0766072c860c80f106e1f4a85fd089076d42f62fc85eaa177189c85cc7770ee242de2fc8666a16b0edc859c49321132024616c87910452f7e3b9877121122f7c349871a97bf2f7c2e785c7185a157c1c9908921631a4c2f550878726004420e83ac97bf17845ef90992162421c5ed50b180a642365f685f118792f7e8468c4100a62f7a846c5ed211a2f6a3cec8770f3942be41b8828904f212c41350ad87aa1872855c5ed192142a611981ce985b1a442aa8c2ca14f32642198c68a14b004400340ef82b603ba851c0e5173142863bb87750bb217542fe83ed0c49427e2fe8458a13b030c054509b80a62f72362c6c514f542663ba8773054e1ad2616d099185a30f284cc05300ae2f4a616cc2d212f17b46204c2d8eea1dcc35984c10bde30b284ac5ed192d313e2f78c4ea113071c31585e50eea1dcc8448c730bda31dc35a82a72115424e2f68c9ea123035c00350898bca0154844508f841a300a846c0531879422e2ef87770eea0e241c285ef0be22fc430e861f07ce0812844c7750ee62f6c2f68bdf0d6a0a9c843c5f11785421643c88088fc321843f04779839e1de43e750838eea1dcc51f8a650d3a299a840c5e70bca13c4252507f8c6e18ec57b47df8fbe41f643c87cca0f710cc1db5079976a08bc5d15077845e073a83ac6090dc141ce640822f183941c623782630ced) (ReplayFast.packedGroup 6 0xa7407087d6853b069c14e41898bb20e241c580d10116022402d81b50ee21dcc56e877715b21d9c2ea85cf070a0dfc0388a2b04be18d41928b0b164e084c3f187e70f0e1e043df888502662e5c0ba8737125e046c09a85b1176606240c889e49653022400780af165206dc0414b298ee217541c58385150a1f5c551c7750ee22b6c172877315ba0c840da851315460a663be87ed05312a961b687fb0efe21b43784aa38eea1dc456d82e5152f1d9c505c86b0de108d62ec838b071200dc06940898ee2173c1c5837f046a02240bc8990846b1dc43ba8adb0ee62b7434c87770eea187c2fc877115b6282c1748625154206d43b8877315ba0dfc2e7838b02f226441938579034e17541c28a9711e608d400b80190faf04cc49742358eee1dc456c847304c61dcc56e876707120ddc0f387d70fb21df43bf887f0f2a1fec4298737017e0db433b808b046a093c86a4a978eee1dc456c82630eea2b6c3b385d907160e240698017006a079c49787db0a261e0443886f081131dc454b8a850ee62b743bb8ad90bb20e2c1c481b70376080451580d3011223ca550c7770eea17fc0f7861e952f1dd43b88adb0ee62b7434e8a972132323a54bc7710ee62b743bb862f15b12a3e3ba877115b61dcc56e838506fe1a5c34e8a7f855a2a1250dc7b711021eaa42ac78110a9280e1c2837f0d2e0ab24bcc38906fe001c0de89238012088a044c159041218d4031808916a5239e3bb87750c3e00e430e48158de20f3c4388857102922a62f0828e8ceb003c00344158012001a03ec7770eea1dcc3b887670baa173c5538aa3154a1054547846f0a1e01f44bc86751436097c31a867910a61dfc40988a914060f3a454ca7f00b61dc44548923082a2a3c2ec838b0712005c00d80d311cd29fe3b8877715461054547846f0eea2a943b98aa70cea286c31a876704be19e4428877d0fca25e4647869d14fe0c941c2837f04262a460da82ac8ceb1dc44bc8775154a10543b98aa7070a0dfc33a869d14fe0ab43bb8775036e1892501c397099d19d63b88775154a22a449182eb12f21ddc5518415151e143c2378773154e1d9c2ec85cf191e1bc4319887115221e0440a8a03079e19d41cb842894071dc44548923082a2a3c00b801b22be239a454c77112f2280c03e88a90baa173c1c58385099e132409790cb152b03640034a0392f201f43b8877715461dd45528773154e17542e7838b070a0dfc50d8635191e1a7453f84cf055a04cc00689cb840207024bcc7710eee2a8c3ba8aa5082a2a3c287846f0ee62a9c45487670b9e1a5c30e85e10d6a272c50d825f0c6a0c9433c885110a61df43bf887f10da1cdc37885790ada15d4175897915422a44491913322ed272e3ba87730eee105430e85e10d6a17fc31286970ee222a41c4838506fe44fc0db80170446002433a8571124519d602d87710eee2a8c3ba8aa5082a2a3c287846f0ece0bac378886d0efe19d40d4879512f201c44738265018119d602d87710eee2a8c3ba8aa5082a2a3c2878773154e1d9c8b389cb0c66239c03a8a908ae317541c58385212204ba03ec7710eea2a9420a8773154e22a454b869b00fa0eac008881b22ad01f63b98771154e1dd45528a970d361ddc5518415151e17642e7838506fe15c4548842900b6206c6478635143601d403e88e712f22ca417482e50cea280a40dc7770eea1dcc35985e10c3915c6319839918a910563b88775154a1ddc5518773154e15c45488633082a2a5c34d8c8f092f1dd43b986890d65105654a83970ee21ddc5518571152211ac3b98aa70c6615d43ba8aa50ece0e141bf849700b6105440c881b0efa1e0442888850cf20da412f82630e6e286c50186970d3a19d653f81b70559125e3b885711522125c00b85d907160e24069867511cd2a5624b80170baa17641f687710eee2a8c3b98aa70ae22a4431985cf07160e145cb8133098e248c08d8bb301b2184e27881128ae3125c00b87770eea15c4309839f2141184e3b88777154615c45018497002e1dcc55385d507160e14309863522c6286a309c7730ee22a9c3ba8aa5152e1a6c6318c8e8ae315c454a8c8f0c26318e3b887750ee617542e38a970d661a0c3438c9118fe458462a83d518c613ec2698a9ea2c312bc5cb46138ae2184c54a8c8f092e005c3b888a90bb217542e7838b070a0e7c8958425172e04cc26389230d0e046c2f58bb307ee451254ac7710eea2a943b98aa70baa173c34b869b152e0e7c2674571892e005c3b8877715461dcc55385d90baa173c31a91791436457c47385710852016c03e897916522a5c8b08a951395458624b80170ee21dd455285d507160e14289916093971dcc3b88aa7064e15e43bb8aa308e609940d58775154a1d9c1c589ca96531dcc3b88aa7064e15e43bb8aa308e609940d58775154a1d9c1c5869b0a16272e378886b10da1df43bf87b70f2a20f40b480bd0b7e04d40c2808b2272272a2b8c7710eee2a8c3b98aa70c6a286c8bc8497002e1dd455287670baa173c1c5838506fe0e5c1cf8a970d36142c2b886f110d61df441684b70266248c07191688ceb1dc43bb8aa30ee62a9c3198b5300ca45544bc44978ee21dd4552877715461dcc55388a90bb217542e786750c6a18cc50d8a9122f22ca48ba842900b601d403e88e712f206ac1328579064e45bc3c9877d0f6e)) (q (ReplayFast.packedGroup 6 0x1dd457f818b0a1e2b3c2838af10b661eac0a3893b05ca1fe43e0877316020c9c0d3806d0ece2cd4083810913f201f41a2836d031e09840598a0f00722c4a0c5c7710eee1dd457f82e50ee62c0434e8a9682931d9c378414785ca069c28980e1024101b63b987710eee2c043ba8aff00b62ca449d81a90a260bac3f88a89154a2efc552806d0ee21ddc12989f9165224ec0d488b90b9e0e2c1bf8175026a051c1908007158621f40a4833f0f0e2be43df859103150c863b987710eee2c043ba8aff0fe22a2434e832100da22e43b38147000e2b0c0a48af90ada1c143994b05835215e4070816a954b1ddc3b88b291276094c4fc80f515e203c40368aa5117217542e388f3053a13fa479c7750ee21824167868f0dc11fc6552838506fe2a841568aa50bfe1dc43ba8777165224ec3b986890d66318c3d68b0501ae09fc5d4807d11e61fc2582c7710eee01b45824c6380da1dc43bb88b90baa173c42bc29d098d1f6e42b87da91e71dd43b8911a8fe31dc43ba877715fe17542e38bbb09fe23ca3d6c7750ee6130434386b2856f0354003421390de1eb2036c7710eea1ddc57f8b291276003c00882130d2e0bac289876720f21bc4436877f0ff621a43c387f1064a094c4fc8aa5038e01b403e80f3068a0ada109c7730ee21ddc580877515fe17542e7838506fe084a129c7710eee22e430980070022003c594893b0ee62c043ba8aff0baa173c1c2837f04a6084a309c5c707160ddc06b80db0339094e631868921321a5c3b887750eee2bfc594893b05d6144c3b987670baa173c2e3838b06ee0004004801120f21bc435986bb10d621b4263877d0efe1edc3fd806d0526094c309819c84a71dc43bb8b29127606a402d8773160204d40a1915d134501b655287710eea1ddc57f8b2912760bac0d4877316021d9c13e81d1158629e418d833d06da095c12988fb00da28e283cc01100121ddc3ba90a098c71a243ba87730d692efe4d1857901c205ac50d8120974f1fec1b64aa58eee1dc445c8ba721222a92505c77d14152a963b88777165224ec55288b9174e001c3b98b010eea2bfc2e7838b06fe2ea4544869d177e2e6407080db02ea268a5dfcb29154a1dc43bb893b11722e9c0038ba90eea1dcc35a87770ee217542e3838506ee1a0c34382db09fe318a5d4c7770ee2171c1c5837704fe036c03e819d01e627e25d3c7770eea17642ea8389070a003c0048011040a1f941f68b5d8bfa187a109c4cf055a2bac1098a88954b2a945cf87770ee22e8c5d48b5d174e29e483c84550cd92e9e5cf8ba317522d743b8877711720e241bb824908aa180c1e0866721a20f545d68bb30bb2173c5d38425081202225d4c7770ee20e241bb808b045a091c53c4aa5954a0ddc1c48249174608945cf8ba90eee1dc42fc90c30856199c868805717592a965cf87710eea1ddc57f8b2912760bac28981a90ee62c043b38a79174641e411582270bf219a43138bb3177e1ca43968aa4a1c717e430f50cb8352049406090a38f5a21bc3ca4c6395e203dc03e4c198a7a2be2594cac701ae2b4c585c7770ee22c1645c800695b708c46104ad9911a1fc2569c5d507160e140048132958f0e2c1c285d5025d2a8e4398a8f90861ec2542c2590cf129fe60c8c31045e31920b5c32702d5297634e916a8f2f1eb4437883c8f031e043cb4a2b8f0e1efc0c649e5911a1efa42ec87910b918ee31b838906fe086a31bc7770ee61dc431d8637160126462f286b2925f034c47d48f38d862bc2458c7750ee61dc458186c315e91f9e2df86f1221e20f231bc637147518ee3bb87710c751f963bb87750c4918ee319863b14711aee3bb87750bb217541c48385040a0fb42ff861c84271a7485140898eee1dc456c877315ba18bc0448bff04261dc445886bb0bee31543f1c3e707511f5e3bb87750bfe07dc30f46bb84261dc44589091164e1dc41c4838506fe0ddc5d987ef125e046c5cb421381121dc43b98add0eee2b643ba85cf07160e241bf82130d76088c515863516a62c9c0bc899100c623cc3cdc0290056189235dc21301121dd43b88adb0ee62b743bb8ad90ece17541c5838500b600245478b27160a04cc31a892f1456144c175806d0de223cc43a826508e603042d8c7850f35084e04487750ee22b6c3b98add0eee2b643b385d507160e141bf8017053204cc497851305d6084c479806d00d628ac4c88635172e459c070869714fd084e3b882990022016c3b98add0eee2b64239821314560dfc1c480890435084e3b38635042617dc62a4299871202243b8877315ba1ddc56c837f044628ac0c4c6350cdd02263b880890eea1dcc56e877715b20e241bb8aa10c3e17e41248a5d0c5e307a044c08900b606d43b8877515b61dcc56e877715b21d9c0c48ac70a1e11bc1098a2b036e2a1434e832105ca1bc414c886a864b1dd43b985d50b9e1ad435d8687098d084e12f8635064a084c33c90e30fc90626044805b036a1dc43b98add0eee2b640c48017006e23cc0d5826508e603043c9877d0fca16c454281b7145618d419282128b631dc40c48039125e1dd456d877315ba1a7455141898112003c3b888b10eea2b6c3b98add0baa173c0c486970d362b4c264829d81be001a0c4c089001e016c0da87750ee22b6c3b98add0baa0e2c1c28b2911e606244c880870af20c9c0db8a8505ca) (ReplayFast.packedGroup 6 0xddc1bf8385016203c43f7893b0bb20e2c03680d311f602cc05a8af90aae056456787e500362c4c031806514720a640dc8107163a17dc59141598baa173c1d184c6816b02cc05880f10ee61dc43bb8b01064e056445c877515fe1d9c2ea85c707160e241c2837f06ee14a405a85b30b6a16342c8858b15ce27e457881a10116027c051844d11f629e427e850304ae037434686bd02aa001c25182850fde24ec17585fb0dde1b84435827d0efa2a243f6869d01c20a6a142c0b101e2069c3b887750eee2bfc3b385d50b9e0e2c1c28017001a02fc09784cf0f2a24ec34b877f05d621b437640b58a5202cc0ac80b50317036c0aa40b58a5202cc09a80b101e2056403687770ee222e42ea85c707160e141bb80db02a2068409780b5127603840718a8915d609f4142807d01ee2bc40c587750ee217642ea85cf0b8e177c3708503089a0ffc1e08007074610a20c5c06d0eee1dc445c85d90b9e100c2148107000d02d605880f100da1ddc3b885d507160e140978b31016a24ea059c0b101e201b43bb87730ee2171c1c58377033a27e40598af90276164459c846d127603cc03e80b501c22a240c58be30c5609f4390418b8ee61dc43bb8b010e0a09f456140b58ee21dd43bb8aff05d6144c3b98b01064e15e40d3806d0ece17641c5838902ce1edc3be87ab107604942df8017016a24ba059c0b101e21dc43bb85d507160e1420783210ee21ddc1bb85c7016203c41c5819d13f21dcc2ea85cf01ea03cc578807d0166119457584950ac213fc31586d90e3902ce3b887770642062c0598aeb08cb038c5c343218ee21ddc1bb85c7016203c41c5819d13f20dfc0c0813915861194575846d1276038c19086ff062511b605880f1158d11963b8877706ee171c05880f1071606744fc81391586062c2ea8385082302cc207c12f127502ce3b8877706ee171c05880f1071606744fc88b90baa03d40798af100fa125405984fe86431dcc3b8877716020c9c2bc81a700da1dd457f87670bb20e2c1c4869b0a161ccc43f8883110e1df43bf87830f5620ec41787bd0b7e12dc0b5840f05320fd4573846908ca23ec56780d3046a00d400b8a0f12760ba40924253892a131a083c7770ee200341d083a5159e2bac083825285c30dfc1c48219011218dc337418b86fe0ddc3158312816717ec36c85ea81630b84058877d00da1ddc3b888b90bb2173c21480b30642433c080818b15d60e7c567432180da035c59a40b386421dc43bb806d06fe0e2405982231472083c1088bec86431dc43bb80b301621df443f877316020c9c2bc877515fe1d9c52e873714062a22170c0b300da1ddc3b8838906fe02241118a390c6e01a45a940b385c202cc058877d105a1dcc3b88777160215e403688b90eea2bfc2ec85cf082210a41cb839f15d61a6c28584b701c624ec19090ce882302cc00580b10efa17542e7841108da1e1c58584c701b203745c2815b17351e1e23680b10efa02cc208800b0ee21ddc03688b90baa173c59a8507952a131a236c0b307ce0b82208c089001621fc3b987710eee2c0419385790eea2bfc3b38aeb0d36142c39b846d105a1edc2bc81a702d6104425b446d8eee1dc445c80e30ae224ea190c38b070a175406b812e85c302cc10087e481671ddc3b880b10efa040457587b705c202cc3b8877707160e142ea81331276038454485d9071201b406988fb159e1f940c581b700c628e2170c7710eee17641c4838b00da034c47d8773160215e40d385cf02d6019414c8429073e2b3c129c7710eee17641c4838b00da034c47d85d5070a04cc58b801b127504063b887770bb20e241c5806d01a623ec41687b70ee62c042bc81a70eea2bfc2e7869b0a16041c0b584b700ca0e5c08041078eee1dc42ea838b070a038c083418b8ee21ddc2ec8389071601b406988fb0baa0e14589801b020f04cc49d40b395421dc43bb85d907120e2c03680d311f602c43be88190f6e1dcc58083270af2069c2e785c701660e5c1cf808900ca11b40b48b41082604d45ef83ef16b6158c60c410188520a62059c5d50b9e426426740b18ee61dc43bb8b01064e069c036877515fe1d9c2ec85d50b9e0e2c1c487ab10d602c454480b31276144c17581230242005c07180d315d623ec00c801b141e2b3c08081b5036e28e4031917b04ba0e5c1cf808908da1fa2080c767070a0dfc0c540b38baa0e2c1c2812f00da1dc43ba87770bb20e2c1c480b311f6034c01980350c4902ce3b887750eee2bfc0598af1020e0ba40808a0e820f1dc43bb80b1151202cc57887710eee1d9c435877515fe141c2ea838b070a0dfc09981070016062e15686970de1041e3b88777117215c2080c38b070a175409987710eea1ddc57f850710761dcc5808579034e22e43b38039005a2b3c23885bf0b2a27e4080800681671dc43bb87f90ee62c0419381a70eea2bfc3b38107020a04244fc807d05c20d141b687710eee1dd42ea838b070a04cc059818b11f600cc312418b8eee1dc445c8261141e00b400340b38eee1dc401a803911f6098450740b18ff21f043d587730ee21ddc5808327034e01b43ba8aff0ece17641c5838905ca051c49d818b0b66141c2878af1159e2b1c083810913f201f41a2836d031e022c06788fb01661ddc3b885d5070a0d9c13080b1141e063c01c89f9020e43ca059c7710eee))) (q (q (ReplayFast.packedGroup 6 0x5e44d281a7005e2b44312846f0a1e00b4014893d11fa0bac13286f110da21bc3ca80c100c625e451d402f8ee61dc41bf85cf071600240bc89a5034e002c00b86970eea2c0c0368767071200bc015893d11fa0bac289826508e61bc4436886f0f2a02ce0608063044628ea03bc6970ee61dc43ba8b030ece0e2c2ec85d50b9e0e241c28133127a126403b80f1064202d41f680b304be051c000800f040a1a2416686b3022613c426341478ee21dcc49e88bb071617542e7837f056e05d44d280e30a0e2bb205ac7730ee21dd4581838b070a1754099893d0a260bac34b87670de221cc42187b1035201dc0788123093221b4437883d10d6220440c85d90b9e0e241bf83970f5a05640bb839f15ba0eb40bc80d3134a23f40a3801900ca2a2c50880b502010eb6036846b0ee61dc445d87670716173c2e3837f00b60adc0ba89a50aee16fc20983ef0abe2bf4297853317ad05de3b98771117612640ac87670d2e0e2c1c285d5026624f43ba8b0300ee03c419085cf06fe2bb41d680e3134a18dc0ba4077893217642ea857500ee0fb40acc3a3092d01de2ba84990ee61dc43ba8b030d2e0e2c1c285d5026624f417587670a261bc4436886f0ff620f40d4806d071202cc1ea825f001e0c94102868911e61acc0ac846702ee2a9c13e81d1158a29f412c833d06da0c6418b89a500ee28ea233c06d0ee61dc43b383b9092a2ba457e84670b1a16fc2b7856b134a01e456e45758aea12641ea87710ee6175445d87750b9e1a2442b86b28aeb12643b987710eea2c0c34b838b070a1754099893d05d61d9c28986f110da21bc429806d0eee17642e3837707da1eb427e90990d121acc1cf8add08d6142c0bb8aa705b617fc30f81d114fa18ec542450b8eea1dc42fd86de89331dd41c287770712189430e85ff21320812232c46f0a1e20520a4c0db000d041e0bb8aa6819f1a0c2fd85ea816712640a483910ee217642e7838b07120dfc0bc80b301aa142c0448101020e033c0698191000e1dc4083800d004e15d427881108203040404440b38b9e12641bf838b02f2119405983910292142e28586378eea1dcc34480db0d660e9400340b387160e142ea812f06fe173c0bc87710bb20e240448637172e2ecc5a980b30aea16440698b270236230a2c8c391001a0f5c1d445758c6e31fc5cb87710baa173c2638c55095e265c0348a3088cb12640a485c707160ddc06e87ad0a16022431b8b5318aa102c639855702a211940d0450b8bb212d62e7842882ef1dcc3b888b102ee2bd224cc38906fe087a1e2c4a70d650c860d482eb0a26048455186f085371a0c2f54285872217f41e2425f8eee1dd45ae417781ee2eea0a4c37f06ee052418983910bb2173c34281770bfa17ac315842682ef1bfc34b817721320a120bbc06d011211ac2e7837f071605dc3b987710ece18dc19089a512ce15d4398825f05350a6614c89a1130e05044ae42998532277c09d8abe85c30e442fe85ea831317dc59d41498312173c1bf838b02ee0e443ba87730ee217642e3838921321a2410c82e10e3a177c31586b30abe109c24a849902920f0c003846d8056034a170c37f0712426410c85cf071605dc3b885c70ac211b404482e10c6e0c844b3446d8bb2173c3d6842883130dfc03687730ee20e242369099043212d42858ac503122882285c37f0712426410c85cf071605dc03687730ee2142c57e8189146d142e1bf838904321dcc3b8838506ee04f44d289670e0a311c5ad820b181512d61bf838904321dcc3b88b3917922f8c5e1820b147628dc3828a2088db1dcc3b886850e3d11961c887750ee617642e7844d07fe10142ef85e507821acc208c39f0851103e3c287c88293022431b814886432f6c5a9815b172d0a6e43f877d10a219e214cc13d027227da142c38906fe088a0b3c30714a505263b8838906fe2d4c10f81078166233403488de81670194033896681630e441ea83aa80db1ddc3b885cf07160dfc03680b102f2268a058c06d0ee21ddc2ec838b07120e141bf8377016203c405980d30fde23ec49d816701120194589811b1661040631b8b52816b0e241bf8c0c816702cc03685d90b9e05240d387730ee21ddc5808579064e005c05a8aeb0202041c0b4806d07120dfc034821f1471059e2e780b300da17642134149884e0a62083c7710eee005c05a8aeb0baa173c08386970992037c14284ce820f1edc3be886b0ee21ddc236893b0eea2bfc28982eb0291040605980b101e21ddc3b885d50b9e171c1c5838506ee04d40ce89f9027204ec5618af90ac61c6420840b5816602c407887730ee21ddc58083270af21dd457f87670baa173c2e3838b070a0ddc34d850b016a04d40ce89f902762be42b1855f0dfe122439988830efe20bc25a80e3081d02d63b887750eee2bfc3b98b01016203c419385790baa0e2c1c28106816702c407887730ee21ddc58083270af21dd457f85d507160e1405981350202005c05a8aeb020f103c28581a705d6038c0928a1b02cd02d608080b30eee1dc405a8af90aae17542e78107098e0a163bb8771117206e60068006820f156c869410181661ddc3b880b515f2156c86987770ee204040838aea82031dc43ba877715fe0e241bb837f070a02c407887ef12760bac289877316021d9c34d8a0b0201041e3b887771172001c3b887770712) (ReplayFast.packedGroup 6 0x9345af85ff0bf60c1c5b38b8121b21d24529477d95a6009c06946c390f244a2113c77d044e2dac2fc85ff0bf617f4622838906ee09241c2837f181e30fc61a85d90baa171c618845908661ec45d1850305b60ad426c8a928cef178c003838b0baa0e1408780270265089e3be822716ea17fc2fd85f918ea306c117838906ee092463c85fd0bb217542e3838506ee11643d8850305b614ba113c5fb044d15de64e822f1851089e2ff82268a5f1dd43b8852e844f1df42fc85770eea1dc42ec85d50b8e0e241c2837704921eac2fe84590f62140c16d82270cee14be29786c30d821afc52146c38ee21dd4297807d0d8629c233bc38506ee1ec416d85c70baa140c3b98771214e2eec5208a6914ce298438080f901b61e1c531814d136d089e1c28377071209243d882db0b8e175428187710f5a29fc06d8787044e08bc38c8749173e136456f4227826a1ddc3b98767161a30845da822704560ad426c807d15362a74549874b0e0210b454c8677029a213c51589c68f63064405647ad993208bc61247ab8eea1dc42ec85c7193a30a4652822f0bfa1164636915114ca29a436086bf0d8b431c0e746a7815a05343c3457787120ddc5c1857716fa2e0412687490d4e1dc43628a688f0f178c2f0838b0b9e0e141bf837705260b6c0c88007014e451c0a747858e0e1c14017477d8b9e171c1c4837f06ee0c4c2b1877d0f32311c61a8bc90a7a17e461f87870c16181c124878518891e1e61f8c350ee61dc42ec85c718621164219878715c61c0c57047998b9e171c2b1837f06ee0c4c2fc805718f631d41c483770bfe17ec1248c790f0b1d243c2477d8b9e171c2b1837f06ee0c4c3be8c47186a2f2429e85f9187e1c643d5879915591eae2ec85c7213d1e6638c877115ca1c0c571477d86fe0ddc18985f900ae173c2e3856318f62f4c63a8307045e1c6460d877d0f0d1e5e2f1801107511e1e3b98771155a2acc3808ab08f0b1dc40178a750e0a294a3c1c7750ee200bc34c8a7a8eff285c3208a148e6f1dcc64e86d90e6d1df62ec85c70c0a182c22c45778bb2171c2bb845e8e6f292c3808a508e63287c3818a348e33191c322806c8db32f741838c9c8d8b10cc2fe8b708d4f43642ff8b668d43024c04a89ba8cf32f2461a87710b9e171c62385630a7a1d24571463b95ae2b5431a8a228aef177c2ec85c70aee180c22d463794aa2b2c3218ac88aef1ddc3b8838906ee19b43338605048d15d60d380e305ce04922b8c6a70bd515ae2d087648a5f29143628a6c8a1f1f7c103450b85920a4c1a8810e86d306343df888d0f221ed405e836902d1141e23e857d0bb912d63b7867689331dcc17c86ad0df905e60d78178892f09c410f4219871a0a7c10c446b8d1e037c25243a3864e1cd2192c00d0fc5040608482f10201097e2e085c5084d05de28b85a508ee17720a3c2eb0a2616fc3cb81208203146c097402f805e1dcc3b88101117605dc4d28147000d05de1bf87710ee6173c1c581011176097a080c3250012003c235402f864a00bc3b9877107120dfc08083a3001608640bb8a3b180e2d5c1058c4087471dcc3b888bb000e45544d28147864a00bc3b98771117617542e784cf15da0e8c071814687471dcc3b8802f0baa0c942e784cf15da2e645c784ad01be2e4a080c7730ee20e2c2ec838906fe034c47e83a3043e1dc43b98add1476019c08043a38bb212d4192c325005e1dcc3b8877516060e2c2ec85d50b9e0e241c2837f001a0044009817901a60ab409989a511fa2a2c49e80e117322c5c350801b15da0e8c56843258ee61dc445d8325000d11be3ea81cc864b0c9401787730ee21dd4581838b0baa0e1424b8b9907ce04cc49e846f15da1a84545827f01ae184c5538b8501e627ea192c7730ee20e2c2ea8385092e0f9c099893d08de2bb40718325134911be01785d50b9e11ba24bc02f0ee61dc445d85d50b9e0eac237c0df099111ae01787730ee20e2c2ea85cf070a0dfc156813302ee133c545893d17320394576446587aa1192233c68d0a150ba617481e688cb1ddc3ba85fd0c39104e100803e875b107404043258ee61dc445d838b0b9e0dfc12fc14902e905de01787730ee21dd458185d50b9e0e141bf82ad099e2a2c3508aec820f155c27d40b590b202ce421879880ef099423980bc805f1a5c3b987710eea2c0c3bb8767071617542e785c7070a0dfc1bb8077002e1f5c01780b507be05dc0bc89a5034e097c49e82eb0a261bc4436887310de210c3ca87b1024603c405982350c3e17ec28182db020d02ce0d3801700da1dcc3b8838906fe23f401d826508e60804059425f8ee61dc42e7838b00ee02d41f3802f0eea22ec2ea838504bd05de03b80b507ce00bc3b987710eea22ec1c585d50b9e0e140bb893d04bf04bc47385e10a0e1aca0bbc05b00ee005c34b87730ee21dd4581806d0ece06a417585130de221b4437879502ee45c447e41778ee61dc43ba8b030a260bac03b801703521a5c3b386f110e6210c3d8812301e202d41ef8777071617542e38377018600dc0d0861f13f617ec07a850315e902d63b9802f0ee222ec05a81478ae224f205ac0770eea1dcc40d877115a200bc00b8697160622ec03687670baa173c1758465072e215a017c077002e1a5c3b987710eea2c0c45d806d0eee1d9c1c585cf06fe00040068009064a)) (q (ReplayFast.packedGroup 6 0xe9e1c783a687870e441e143bf87220efa1e0c3910781128e1ca84a2894b0e5425243fd87260ff2202c393080904ce0d88132825b06c4096412f836204ba1ffc39307fd100e1c984028e8b1dcc3a247658ee21d9237ec7750df91fb606c9080833706b40cd419f835a067a3b1c7710ec51d863b887608ebf1dc43af475d8ee21d723a1c7730e851d063b987408e7f1dcc39f4325871e0c92080c1b102011f6643787d88fd70db42df911310011fa62f890568fcb162421247e38fee0db23efc36d100620023ebc191014d118e061808288bb134c29b90b484a3118c2e2845c8497092c1b982508d772a8403e87770eea187c3eb86ba8f9b1a1c2f547c9911a1faa3dfc38f225d1ede0e8861e8f5b0f1c1da479998f2134c638474b8d2217aa36cc2250f611b062f68c228d7f01f486146798a761242245c07d0eea1dc437086df055e1344362438b89b20eda190c53b092504268478c3e80fb17fc2fe848b00fa022c2f185e10bbe1dcc3b885d90b8e17e4230838b0f7a04242ac871a821301f4045838906ee091c116852f0bf6042463c8057188904262e385d900fa022c230877514ca122c2f087730ece0e141bb86bd0f6e1b0435f82db0f322984078827d02121ad43a59083147e245c24a832101ca297a1c5c07d0bf208b42e385d90116118424580df07120ddc12385e10ee61dc41bf86790f5a0c4c2fd8293055e0e2c5348a67148e1e643818ca4871701f41c58c6d087632721c5c7c906fe0ddc189838b011644e43df86d9060e10ec5e747c9986210ec61f47bf845a0e241bb808b048e025c4da47998ee61dc45348a67148e1afc3818c290d8a31b233cc07d0916177c33c90c5009e304233cc07d0bf214bc11685c70bb2022c23087990bf630fc33c8c448f7b155c20247b794821b063ba877114d21b0453247ad891617842ef87730ee2155438d47ab876e1b24406879b9096218a245c5fd09151afe3ba877114d21afc532448b8bfe17ec245474b8b8e176403e808b08c2178c2ef87730ee210142978a6914ce298c841870119411a9e1bf837717be0c4a297c74b0d4e3192245c48b00fa013c622448b8baa171c27d807d01160e241bb82470bf208b4245804f0f35122e29782af0b8e176403e808b08c2178c2f085df0eee1dd43b9877114c229ac5388a6f14da19046108c651902073c21a87d318ea20dc20288290a52122c253869b0d66325a116c7ab045a08cc61f47ab95b630423cdcc3909a630c23bec729005d1d2e21b843b18c11a9e21a8c748cef43040e7417582ea0eda09ac135101515de4308848878b18bc036422b8e921c2a113c5ed190505d64058749026b2184424864e820f04d42bb407d80fa041c2ff87710bc2177c3b9838906ee0e141bf8c0f17be0c4438e41078bfe041a09ac4d309b22eba083c07d0bbe1dc42f087730e3a0c445ef87b680fb0e241bb82270bf2041c5b5807d0c16092409a817480fb17ec2ff8c3f188e31143a48c310ee20e241c2837f06ee0924607822b00fa0abc16d80d70cee1a9c61c84d307891a9e2f185e1094a0fd43cd467787120ddc12487ab21aa30f203ec07d056a2e8c06b8676845717542e384d109f6140c06f8677055e043436580ad10ca10ac11546778bc20dfc1bb82930cee0c4a083c5ff020d15de64284d517750f160368a710d961914432822b901e0eda0b3c70b21c2124a083c5fd020d04d630380db0bc6177c22686a70809041e2fd838906ee17e4124816701b6089c2f1838b0bb217542e38385020e0b6c09a8191014a001c11584fb0efa0442115c557229104d62f185df0ee217642ea85c717062df45b38b8108c22dc41178749080a155c5bc84fb09a629c2083c38906ee17e4124816701b6089c2f087770ee61dc42ea85c7052615dc08386770a0604d4115852f18d22eec1e28c8509aa29c45358a6f0c821c0485a43c58bc617842ab84a48457171c2ea85030bc617843ba87730ee21eb453f8719045e1d245cf802f0f5613641db8adf15e620241fa8879094a208c839869918460f1424741358b8e175428181350eee1dcc3b38b0d18ca308464c8bb50a5e136415a822b00fa2a6c54e874b0e022a642ab814d1902271c249818d10461f1c43c884310121f3442c83b520e2073233bc0db0ced041e2f185df0bb217542e38b7d16ce2e04230822f0a5e041c202457781b617542e38b830aee329429785030cef064433b80a48f0f03540c881168ef303540c881568e6f1354249446d8e321ddc3b88aaf0c862aca0bac5e30bbe0e2c2ec85cf0b8e0e241bb844d080a100405480ad0ac2067486b84f1000e0efc037846c82cf17fc2fd838906ee17e4124878706fe0c4c11387710f7e17f43cd81750e6e30845e2816718491cde21587750ee2173c2e387df0f7a0abc3bc8a53149e1d2439b86bf0ac229243e48c8a8ef31b643a4864f0ef221223efc05317c105d61bf83770626178c2f08771071617542e785c70f5a1f7c6108bc50e920c1c3d583f5157e14ec60e80df094a0a4c281810d02ea0a623efc22f21351f262f087750ee61254359909482cf1d240b347bf80a62f8a3dec5e10baa171c149852f01ae037c27e479b8bc6177c3bb8775071617641c484050802434c054800700de1e6c06947b780a62f123d5c06d005e02243198c1e8f0f0dfc1bb83130bf21dc41c48b8316fa) (ReplayFast.packedGroup 6 0x1dd42ec85d50c3e187410083ed071e004c0a44aed846a0e241c2837f06ee2bb402b8c0e95db08d4550805721191e66157846e8d83136415a846e88cf1ad43604235846a2a845fc85f118e508d658b8aed044a2c4c60d807d0eee1dd42e785c707120ddc63082490c3e187435f81dd078e10ac0e590b90fa61794313880f076a2be426884670f322eb406c84a5046a1f5c2b14aed983631cc03e87770ee22bb461a822f18ea19a42f68b0d21152bb661a8c1b162601f43bb877515da2c5c630861f0c3a07741e381cb0fa6203c1da8467175a1ec40298bd288cf134426a84d918e2119c63c42358bb2175401b823510060fb258bcb1718e52bb65768c730bb2171c22c8b1788ca313a576cb1318361ddc3b8866d08aa10ac5764b1396ea013c61a4b0da13231da31dcabd0272267a206c4f10949102e3bb87730c7510261c4838506fe0ddc205840d16921024205cc5508162d4a585c2cd021d118e004846295af323c1068c4094cf00bc3bb877315ae299a581c06d0c6600ba580c74902cd2bfe2ab8402938b27544e280f7120d291e03780d28efb311c569877d188111b62368a4695fb10742004afb8be2300a57cc07d0eea1dc436f84d107692bd634584fe8cdf19bc57a8bed041e2cf257ac20d04222d12578c00b15e12bce3a48c968d8f1d243634af183da0702576c6bf18c11aee35d8c4b0d7e3052362c42b0d8929760ee8a5c95d71dd43b98afb0e062aea574c37f06ee4562569cad3187d1e663cc8c6095cf01f43bb877107120ddc124824708a2199a572caa104912b8606f84a48217042c0ce4adf8056034a56ed1650ffd2b6e0a7806b01492b5e3208a76949b1c0c5394a47948e1ddc3b88a4d14a52b566428749190d2b4e6238749188929363208a4c845b14bc1164ad1886e10cc5b84a2f87120e141bf8377145a015c5b58c0f045b08b435f4a2d80ae30c23bfc7770ee21dfa448c855112128660f681d68eff28b43bf8a18945b1c643bb8771145a190c517436b835620544048781042602fc1b58124959715ec2b14ac980260ea2563c337043d2b162ef83dd0786146430e4ac384da1a0255fc24b049a09a40ec403980720bec0994ab38a3a14541de4ab196da2dbc2ee4aaf8d22156406e84a2954f02b40538aa584d6034a551c0d705212a762d58458952f043c54ac51b02652a2e399916522452a2650a83590e8a17043b24a858c4e42f253fc55901ba268a53ec26f043d29ee1ca914294f306740564a718662099c1c64a6f8c060f02507c7250e3a15fc5074a6d96a22d3c1c64a6b8d0a1ac43914a698bda368a532c4fb0221214e34982a310a5298e17b8a618a4204ba52fc2730d01297614a81c294ab1e6c3e84a4f854e070a51dc5ff14752926087851b09f5291626b82b501fd290e26983b4948311e41e04a3f8bde3eda51dc1ef03ad28e6884875294630a9c14749a589822692515c0df052528862fe83c0943710cc1c548df87ce237a50bc6910946128426e854a8887110c4734a158e461c741ac856a94231c9438d832f0e8918960e88624941f0cd43a24a0b85e61bf2501c44307b20f024fdc0df052127e63d6911e93ef1a441ec83dd0a96268c25184e9097e17724efc4c12239271e1e383a8934b2694251454b8a82152c2ee49b7898212844d2c0012239268e34884a4934307d40eb4997878e0f02161c5ff0585261e2f68f72858707d416181d892f3421483d496788f21a024aec5ed1bf108ee2ff823b127b07cc0eb493b82a206bc0b785dc925f12c424749178bde3dc247ec26b049123ee00683d7223d239e1e883c08e4317f41ea83c08e3f1c842f2871e91bf003488f48cd8986109c1d3488d8bfa2232461c2b5039d22ee3e3836c917317bc6f648b1906e2192446c3d50785220e008911f075214542c185dc9103188430e887f85fa21f628c86fc90f317c47a5486f8bde3d22436c3c7094e447a435c0c3007d218e1da8861a112123a42bc1910149214e1858290909f21ac8b287329097181411d884983d2075a211c4232239211e31386052161211612181d690871a4c06b82cd052520fe195821e907b2104449483b854e20e6349831101b60a4241bd0af091d20ce00981c4905f1a4c06b8292905b14e42494369834e0da210cc3310431051e0d4814690531dac8b345758a1a15d2285c0d70a150e8e3b583a282d7069c0b547f585ea43f2378c76d0de11bbe3b686ee82d3069c0b447518ed21d423a9c7690ea51d3e3b4874e817306ac05c40bb835602ea376c76d0dd903060d580c0817b06ac05e412583520492090c1a90241048e0d481228e671dac39947358ed61cd23e3c8430f8d1ea63fa87a88f4f20dc3d3479f906e1e7a3c6c8370f19206e4378832902721bc40947f390de1fca02cc88100b1206643088468f1721e43c545bf908a16fa40ac83f0b7d202641e85be8fff20ec2df47fd907216fa1b6c7ff06d91e3e3fe836c80b31e3c02c4803871e42920c6c1a5031902fe0d580be831f06940c7456b8ee215aa1d6c011075911ae1ca846a8757004c1d54801865644b203bc1ab00ed1fee3b7916c8ff301f447347f7871e2e2a3f8c51d22551fbe38c8ae481a706cc06940d1836603421d4c38f075105ce0d7817288030e4c20041a1835a06820cec1ad03391a063bb868089430e54250449f872a127a24ec3950939)))) (q (q (q (ReplayFast.packedGroup 6 0x5340ce46e3854e0a3235fc693051d118e061800908c6020419bc337226d1aee31584028d531b5450546a78a2a125427f46a38c4e17e489745bd8b6e16ec2de870306822a2a337c2e50d3a1bb231cc5a706b21b743b040698c72019403488da8c73258c03388c88c63149c28d86e28c27145c29281128c1b1a24152828c8bbb149c09745d58caa1a022e7c6810e86183431385c7a25e1d122a5c6a9066a17ac31387428a0f1554201448b8d1643b2236c57d0b06128a068c087010209c4068446783ea0b140ec402f805e29c21e2c02f13ed0ec60178882871b00bc49d4389805e285a1c2c02f0a950dfe017850682ef00bc0bb4219805e08621bbc02f223108d60179126844f00bc3fa41ab805e44c203ec02f0bb900de017838c8063134c1d8402f806200bc315839300fa42c2017c1ab0be2089c01880370bca1ddc3b8807d005e19a45738aa117d9089e0d58031006e17943bb877100fa00bc3348ae72172114402785f115422d8a0d5c0370bca00bc01890b908a230f40278b7a805f00dc344802e80db14a42158404805f0dfc017806d035618bc64741ab846a0dfc017838906ee1ca411381ab06fe1e0a113c37f005e08d439480370d1e3244113848900fa1dc42ea85c7044a307c0ed8281059a13fc5d984d70d462a1a1bfc0370d1e0dfa0d5c5f5035609221bfc235006e0e1464586890bda0dfa1c2c235006e1d241c28689193d0e1611a874921550dfe5798c9e844f00dc34a8385006e31fc113837e870b00bc03683850c5e31fa1c2c695006d089e341822686ff2b5464041598c7627d208fc13b1309047631485ea806f00dc61e815915d208d43b987710baa173c1c2837f01ae037c30980db21a62ecc63f8b97025e44dc5ed83070a760a644938abd15d625fc34c811d023e20a20acc037187a01245a980310726001c0078158846329445298701149505665ff8031072601f43bb87750bee17d462a8c8f0c3a05640034037806e00c41c9807d0bd618a457d803700620e4c03e85eb0c52426484a4109887a0634207881e820f456c10d4089912212d201bc031072601f42f58235006e022438083c4811308d401b87850c7e01f43bb87750ee61dc4017808915a61b840838643158209f435a9096820f18fc017808915a601f43bb877507120ddc08382490c7210ac30e807d0ee21dd436f863f07120e141bf83770492303c31c848b077230c2044c63f00621ddc3b9838906ee022408382490c7229dc1fb863114b5041e4798235005e1d2455086a6811308d40178749006e1e14294803100fa1ddc3b985d50b8e0894117864304621fbc5608ae9011223cc5c0844d18d2076c166850315de1294083408980fa1dd43b98771184a1b8413e8466806f18fc018839300fa1ddc3ba87730ee20e241bb85eb08da022433786e111e60abc12480372132042431c83fb14e6190c57b46398fde299a084c2350e521c0c611822f039e1f3c3f08639040d00de31f838906ee19bc47982490eea01f43b886e1055e1b7c268823500620e4c2f5808908da0dfc10d80370efe08345f2822f039e299c39487030ef60422337c23500620e4c03e85eb01121d2433786a78be23022337c23501121d2484c9092811318fc018877107120dfc1bb806d005e022431a83f707f22b8c51b871904362b9453a446d80620e4c03e85eb0c7e1dc41c4837f0cde1df4569909900da00bc044821b0c6a11b2337c031072601f42f588f30bda422c84c8c4088db0fe451b410980620e4c03e85eb06fe0e2410d87750ee600dc337810908da09f435a8ad7180d04260188629021119be018839300fa17ac31487750ee61dfc6408c970d661ad424a827d143d00de01883f707f600da11acc95046a32541c4838506fe0ddc2f8909918151766213852f80221092232c59b069644d2205c98f13c604e45554409928226cc09e89b084b3030c01e42358bda3282116c7810f7506ae5508bfe81132c0c04440378eee1dcc01b8a23146a18cc519403784121ddc3b9907f081500c6018822d006e11940d585f117e108b601b90990bde00c423285ed18b506ae2f78037806e08d205ac013038100de02b8c3c806308d401b803115f2015c02a8bc8806f2bb40e382350eee1dc42ec85c707120ddc22d82470cda14bc517403186fe0e2410d8aed038e08d403e87770eea17642e78385011600c430f861d006e081400b83e7084a118c204866f142623740448a2504b2190c23984b5016a02fa018caed044a00c40e3807d0eee1dd41c483850c3e187435f820517ea0f9c2fb86ba80632bb40e3838906ee0924116807d0eee1dd43b883850856199c2f381ab0ece2ba4003861f0c3a00c410241ab845a2bb40e3807d0eee1dd42e785c707120e1430f861d040a00c453d86a70ac606aa3b3c22d0b9e171c2ae81ab86fe0e2410d8aed038e08d403e87770eea1dcc3b385d90b9e0e1430f861d006e08143fc83e7084a118c204866f11ba24445118089143a289c5148a25035611a4132851305d616342b6834106361faa116caed046a01f43bb8771045a42ec3138669044a10ac35f8a2c845b08b45868aed038e17642e3838906ee116412480a9006f01f43bb877507120e1430f861d006e0812116caed038e08d42ec85c708b642ec02b8c31045a2daa297c23515a214bc5be4b0d95da2f7c57cc07d0eee) (ReplayFast.packedGroup 6 0x6b42ed85d1044a024435347bb836206b448481af1206053c4928139179507260d881ad121206bc4818151125a04ec5e5406180020724574818900122c8408d806117491a9e0528ab0839300040c4800f001217dc0e4408f836606b4112808f014a2c52259c6f30c45074e344828e83930e0c0d981ad035e0e1c0d88b1b023600645ce810f0392252c4af820503a202940e9896a839306c40d68b1b02362e740878019070606cc1c380e1039227fc4e0820503a2029451e81d381222d820e4c1b1035a043c1c181af070e1e1413e8205029e28144d58139178106260c48ae9168e00041c1837d070e0dd459785f71676002c588896f02362ccc3c281c8831306bc0d88903039206240d8891f036622f40d689090f9624540e98a01038e00042e487850f760b3c5ac88bf0d4e12ca45fc1b112560f0c26c8b4a896706cc0d881c90312247c45e81ad12121f2c48a81d100862ba45a38929165e12cc0738a09002906260e480010bae17240d981ad03620abc0878b330312077402181d9162218243058b590a062d2c26c88bf003224aa0c4c001036206b4157810f1666238c0e481ef15d22d1c1c1837d070e0dd40c448e3835a06c44d580f3121907260e48b2e8f9706cc0d687ca839306cc0d881c900862c4459f8ae9168e175c1c185d106ea00544c588e511c62a0c16d85fb0c461bcc4ba4a8391c628040e481b30362010c5748015168e00040d6811104a624a425980e714132d54153891c84a7175c2e88252940306c40d68909000206bc0a8892d02762cda471c1c9036606c40218b11167e2ba400a898b0002175c0d685d101c6038408d8b33022213444718019141211bc26384f11695238e2eb81b30ba223b447182a7099d23960d981b11402247c00c88e493172ba45a380010bae06b42e881b1055e043c59982b502362d64347828f054e25d62678b55096624a20e4cb3f000600042e48383035a0df41ba81b1165e0724157810f16660ad45ac868f051e0a4c0dd82ad0bf6033c37986e10c3a194438ac7150ec507260ee81b3035a06c44ba88bd121207243e5c2250122029459641c995d22d1c1c1837d070e0dd40e48b11001606220e4c0250f9607224bac1dd15d22d1c00085d7070606b41be85d1070e0dd40d880e301c217dc59d800b03762c44541811b098e2ccc08884d109e211bc5a5496f802e2ba400085d7070606cc0d681af0ba20e1c0d888c9120600644af8aeb044a25d415781d1040a2cfc0dd81c9165e25bc3e9811b01ca203c599898b0222131c26884f1076a2d2a4bac1b1035e240c0d6894b0002043c4ba80f316652bae0d781ad129606cc57588c895d300041c181b3035a06bc1c381b1002600340088b2f16222ba4464894b1206046c00c8b3312be043c10281d115d70294577896a95d300340088b1106ea0e1c1c1837d00262cec57581dd03be2ba459f4aeb801a00445888b2f15d6046c5764aef81222cb2576c00100222ccc006839700c31e140304aeb801a004400980010bae17241c181b3035a06bc1c381b1117a243448482050f0a2ccc0468137165a2cdc05380a502a207445a1891f00ae03e45a6892b07f6155c1fa8a7509f92ba61c380030bae176c2ff86210c46075c0ec82cf14161a242ea85ea80c300041c181ad035e0df41c38375036201840098011167608145978b11167e077c4af89ab121a04dc08d80e1166e2ccc4ff814f15cf09f408740618002175c1c181ad035e0df42e8838706ea06c45a48c131642003c5f78205171a077c4af89ab121a04dc08d80e317962e94504815104a6044202fc1b3035e017c03088c895cb0bc40ec4ae385ea0bb40ec4add87921b0256bc309006d2b560c8877901aa2b4e0a78ad18b0205e2469c3df078122fe46980f3117d088606b8117021e146c27d8695051e0ca4515421d843a0dec1104ac984ca11cc25a450585d6144c09190a3017d140628285c30a012b061c8839308ee116a414c5af0341066606f869510520a4c0cc8351033e13b456048298d2a037c1ab8829033e2b062d184a48f2f10743cb4aab8bca177c550c1db03b20a3c149834f04d20bd415280369517147428a83c2950f17042e6845e842b085410b803694ef0d642d386dd0ec929d622684008cd744f4335866d0c4e18e2422c605108929ce314845108010b4e16981da94e313542474a6783ba008a52dc47f1585294e0f6800b0bfe28ec0e18af114a307641aa82ed005d28de2bf8742946b06ec0eb4a338bfe07bc17981d8945f168438b8760945b148c28f83aa94531c7c39286850e89289e2d58a2586b21d82511c401002644742018ac90a3a167c2bd847700f928761e0913d06ff16741bf4a1795ba1cca509c58902f127de2c3817893c71454281498f801607b44c749b38c0a090c0ed49b18b0601f24c7c1c10662070a4c2c1ef12c717fc0ec49418a6e124a49dc47508bd24462d5876291e7182c0ed48dd8236009246dc1f703ad0dfe28b837e9123106c1e9807c91070bbc3fa482986ae04342d481a08ff316b42d786708feb09bc19580368fdf07bc2ff86228f0706cc0d887828f772cfc3c28b328f07002c3c14785835a06c4585478383da00ea3bfc4d521691df61be838704351dee34a84a08eef182c1e047758f5220423b9c5150ee3169403e47678c021d5436f47198d260a42376c3510b46)) (q (ReplayFast.packedGroup 6 0x10121c5c38f075507262fd90f080c30b04150828c80bf14a42e885c90f6a122402f855f00c222f40e48188851317f41ea8620839306bc0d9801100fe0204203838f035a0df41c3821b056e072402b8ba1014e10ac1f98817104e124424984a709aa0eac1ea8c2e849f036c8a741c9871e00441be8387035e06cc03f821b056e2eac0d680a7014a10ac0e4877f18bd07262ed838706ea115434082490c160f540f78620831306cc0d7837d0bb617441c38425010a072410d406191de017e3da84890bae1744294838b08560fd4030805f094e06242488823210a131c4e383b2831314a43da838b07f6018402f85d10bae1224253842b072600040c484c9091a033c494405f8716017c0d981af075a018421587b50a52093c0008289031306b40d881890221093e1c583f5223a017e030838b07ea1ed4294824f00be016c45f87ba91af092405248bf8a521ed41c583f500c2093c02f88bf085600040d681b1216a134426a81110d4d22fe0248c2a80bf10ac1c181b3035e0df41c38375216a134426a805f01022cec2fb8b4680bf0ebc2eb81ad0bb606c4000811116662e9400483ed16320f2402f448d876e4224246424f80c20e2c1fa842b0f6a14a40e4891508a2093c3dd90b5036606b41c383750362134426a84d316662d64052811505b209223ddc393008e01243dd82b7178d1eee030838b08561ed42948289a16a135448f424f83920ebc2eb85db00160fb402f824f00921eec615424f968e0f2458841c9836606bc00780808313134485a406180c22454484892480c30e2c1fa81b3035e0eb4040800f00c2242445f409189ae2c02030c1b3035e0eb42eb85d107160fd4040800f0b92176c030890d156101861c58061009e02442258c2e8123013c026838b07ea06bc0d9808100020fec1c985c9035a176c230860b012223cc5e3814f051217aa048c38706ea0932047c5ef179501861c583f507f60e0c1be838706ea018453a808f16ca013c607408f87160fd41fd8a7508961ed448a838706ea093c24485d7070606cc0d785d1075a02040078009040a131c48781c9036606c40478b6117de2c6c11984af13fa246400c88e0811f06cc047809111b223840ef82331629024624481b3031212bc1198b2103be235a047c489035a023c0c484af0466023459081df134d023e0d6808f03be26b44fe85f70121023e0d68b15011e02344dc490f98ae17dc600406187160fd43da8925182e12242eb8383036606bc2ed85d1070e06c402d83ad010231240078009040a2fcc5c884c7164a0fb40ef84af00c2236400d890e917f22fc6244925985e01245a5438b871606cc0d7837d070e0fe44758915010a0204007821a80bf017c030491f966601245d0438b87261ed424485d70b9206cc0d783750a52249448f892b075a24b44af84ff12d626242ff85fd0bf21d944b784d70926208c842898b126a0e2c54982b5182d24d62ed83870d02135c49a864118ae17bc6444935835a06c454d89ed01e624d24c5c1ad03622a7c4f780f3126d26261c9891f12eb1a242f5496f974a17bc5d8496b87060dd416d868921f1257e48f892507261ed424485d70b9206b42e881b112be045408784fb01aa17f4897856092bf1ed4492892b123e0e4c24485d70b9206b42e881b101ae257c2b0912f0bfa29924afc1b3035e0eb424485d7035a0df42e8855b029e1d0c344827d098e1ae2496c8eb16fe013c621491f923e24ae0d981ad014e245648a8b2d009e2d0a494c4d309aa2ee248fc1b3035a06bc1d680a7123d24961c985fb21bd247e48f85f30bde323248fc5d70b92176c2e88ab1009e30aa48ec5f30bee301248ac049008a2da2486c5f716c123ae0d981ad014d017e0d981af00be23ac02e8988921306cc0d68903889a029a45fc5f717e51ed645f81b3035e240c029804912120eb448687b517a924360298557179617bc5ec490987060df41c3837514da155c59b4903917e30dc2ab8bc7008e2d0c0d981af075a30ac478c5ef187523be477805700a22da2477cc33009e2dca472c081001e0044472805711dd23b61e48060917f23b445ec8bf117923b646888ed18de037453d8803001e23be62685f717ed23b602b8c3701ba29ec401800f11cb30ac2fb8be891a32344619805317a1234602a8057178d232637986b4917f015c0248b4c917b2d0c0258c328f770f2458f47b587060df41c383750092155c53681b3035e0eb462885ef18f9094e4f287b48313175c2e485db0ba22ac42578b7680c306cc0d681af036200045748189001e018446488bd11a21eec07188ed11ca094c0a888f1027622fc5e548e5836606b446881b1117a044447780f5173a17dc5d248e384262e9a3ddc189001e2ba40e4cb8d06fa0e0c1c38375039101860c4800f15d20e0c1be838706ea01845c681c98bee2e22073c3270e65018657480010bae17240d981ad035e176c2e881b100c2240c484808d026e238c0e487bb15622f2c07380a7174a30ac02b8c4d0aae11346288c4909fa135449548e3836206b40308909035e240c5748189026e003c00085f7178205444728929095e238c5fd48e5835a06bc0a885d70ba2131c471c55717ee015c5f4422d82d208b405e48bf8bee2f023e5c5f70bde2ff2353c5f71739039e0d881af120606b4088810f04a624a4073827d123902462eb85c90366) (ReplayFast.packedGroup 6 0x6cc46a81a301ca0c645d3821306da02cc0ac89e10c3227c43ef888910ea0df42e883050e8a1a5c378430581760c6409c80b7035a06bc1be838706d627d41d187330d3a18d44e18409057706dc10d4159803611c409dc125020f056c06040e5835a1dbc3b689f10c2e27ca05dc231036606b40d181af06fa17444aa88cb067e02ec4cf8745020e1ab43558971132a0c5417180e50a1a2c2409189610c2e266c1328ba70426049400d861b1319048e00c826111c60492083c1af0176267c118899d05d6144c0d7899d0eda17441be87430e8a1a1434b81ad12aa0cfc0d988cb113a068c2ed83870d461bc43408875133609943ef8317062a25944b880f90e4a177c08340f98b920dd438780cf125502ee0d681af12aa0cfc0d988cb0462176c393831b01762674175851301f21c7c091825d04ae09944b2896d1336196c52f41238e4e1c7c28982eb0ed617240d183750fbe21d437786bd0eca189c08ac6930e4503e60d781ad016e17241ba8c9301f21d8414c81ad035e25542cd876b0366232c0d181151336099423987df0fd621d439786f0822b06b40d789550b361dac0d988cb0346176c1c386810c7e1d4c4478893112a443c3ef86f104ae1cbc4b688410cba11a44c940f98ed606bc0d988cb016e06b40d185db0d7a1bbc434887511161f7c12e825704ca25944b6899b14be196c31f874f053103de34780df05261b7423540bb8e4e08c405d871f016e324c0d781b3119606b407b899b0c6618d4205896501f22cac00d8019131a186c4b040f98366176c2e881b101f2186c1f390cd007503e60d9837d070e06c4021803d0402248a07bc1af0366232c0d886170c2a25840218019165502ee39385d70b920e0c1ba80bb0eca1d8437e86270d0a1c8a05dc31b0ed606b40d78955067e06cc4658231016e068c2ed838703621af436986d112ee045407982df177a1d54340899b04ca1f8c56c82ba816f17240d681af06ea06c437f80bb0ec2056436986d1022a02dc0918307046203dc09c899912ee03e45d040f7835a06c408a89c913d603dc5d04123835a06c408a85d106fa1bfc3a189d7157a2adc54680f917621ca43798bb6816f1bfc2e483750ec21af43b185d106fa1d0c0d681a3036214b429d8535060a165408f876b016e04ec38089c513aa1424404881b09b502de3b581ad036204540d981a3035e2524463897312fa03cc16f83450a12136c5d8883510621cb43d987e30ffa02dc0914305835a06bc3824159817617441be86ff0e8606b40d78159060a1c160a0813d0e0a256a182c6ff0b920dd43b086bd0ec606cc0d78703060a1c0409d88c708e611a44c0865912f50c1618285948e5706cc0d688cf04ca2762381c1ad035e276c09d8982823f06b40d7811e8e0306cc0d688cf08e611a44ec865913a116560d681af0362240409d8906860b14d429681a3031d0c0e03b815b0241056637f85c906ea02ec3b086bd0ec617441be8743035a06bc0ac8303060a1c042ca899d027227ca2cac2310d7a06cc0d181af0eda0bac28986ef10d221c443a8ad910aa1f7c381818f0e5604e42cc85950302232c4c989990576095c33286dd12d11cae31f81b3035a2354564825713e2196c4dd47038c7e06cc0d6870302722354564846913e219644f347038c7e06cc0d788cb159211a44cd865913251c0618385d106fa1bfc3a181ad035e0dac4cf872b18750dae09c857913e908c60d681af0362242c09c8904831f1db417585132221056631f81b3035a068c0d781b113ae23a455e897f124e2aec3b5857905d6144c377887110e621545648ab90cb22ab42cc8469108102ee2e8837d0dfe1d0c0d981ad034606bc2ed81b105321da40ac870113ae23a455e897f124e166c2bc818f0e060974132826104ae1cc455c8a070462297c30b86190cba2aec5548aad0a26006c2388093102a0dac3c0815b01751c0e0d7897f0ba20df437f8743157a15e419381ad13ae166c1a581b1124e06cc474876903461c0c3ef88750f1e2ae442d8abb0c2a2aa423885110fd5216e2e8837d0dfe1d0c55e81b1124e144c34c86f08f1f068c3ef885b03662b244744703835a275c2cd81b1124e06cc474876903460b9c1758a071576185c55c84730c3612d455488590a2221020c7c5d106fa1bfc3a181ad035e0a640ac870112fe2af419389d70b360d2c0d988e90ed2176c1c3863f0d022ae4321826508e608c40d88927036623a40d689d703460e1c1ba8249049a022c0c78a8d03a2281c00c82e7017f02fc3c0878e831f03cc16f88bb031d05660d681af0e0e1c0c0ac4701835a06bc380811f823e27724d3c41d00222bf42018a7506ee0ea24c5c2ed05b52626269892e92df2a2c03e44ad895a38fc2578f72866f160419b44ad895a12c471b496b81b60c24148495f8bc6001a49ac59d09f924b617b8521026524ae3b086a30ec924a608685a9033909c613880d2898b130c262807c924b45341bf8a6e92330f0c23b913c922b100c23a8404921f15f4213452f810a01fc2be852e921b0dec1b9814d062523be1eb83c291c300048a548d98b5e1d8245fc2a70d121ae23dec39301ba1ef42ab88838bca1292211c0110845205e06d829105da0a4a3ddc41d07fd1ed63158a108ee70d340e288830385157e23a869108da1a444d187730945123625c911e87e712bc24843ab8c52))) (q (q (ReplayFast.packedGroup 6 0x2744073872b0b1627542ca80bf0e06144c17581b3119e06bc4a4889f0b920df42ed85d106ea03e43b287630d7a1b5c377887301ca27341dc8a9d0c56033c3a2872281f302ec39581ad13b2018c2ca80bf0e06144c17581af129215bc0d988cf113e02dc31f85f9020e2b2408f885910a20c9c0599165022a0e8c34b869b0d3a18cc31a89d3137e273c07c840881cf176c1c386590d0102fe09181ad0176227c03181af01ce048405f858b0b1e27540708298824706b405d889f016e06bc1be85d10ed21dac5878299067e2772090c1ad017606bc44f80630b2a1434284851113a627544e680e10532019430a872b035a276407381b3119e0e1c1ba861b1352006417380c10f2a02cc3ec885903ca12d40e3863f0c8609244da4065835a06cc46781af1292176c2e8805b00ca10444e740e7835a06cc467847308e2276430a89cc817f018c0d681af017625242b781b3119e16540d188410ffe16fc44387dd21ce442c2d887b3017e276430b86151352273413082e702b102fe03181ad035e02ec4a4856f0366233c2ca80b70bae0e0c1be85db0ba219cc13280bf0d2e1d1437e811f0bf60e8c3198635139e102407389d301f226fc1718b0502b2016c20889cc81f306b40d988cf07060df407c805b0182006415681b7135103e61be85db0ba20e1c1118429036e0e7c31040e7835a06cc46781af12920df41c380e30d4a05ac4df805b044606d40db89a900320b9c0f340bf835a06bc4a4837d0ba2039c4ee87450d56274c07184b70bde2e52044c0890ea502ee09f8063835a06bc03189d701f22ae405d834b068e0a641828a4a817706bc031897f035a275c45585db070e03e455c8681020e18ec19385790c7e06c449380bb1576144c17580bf036623a405b81a302420a642cd87531126225442087df08d2095c556865d149504862ed83870d0206cc47481ad13ae068c182865914962ab412b859908d21faa08ac84f0de1041e1be85d10e861a8c3a240f98362018c49380bb1576144c17580bf035e25fc0d988e9035a275c0d1837d0ba20e1c1328473020e18ec3a1874501f2045418f832302ba05845408a1f2196006415d8a0681f322ac0d689d7035e0d2c07c8298822b045423982650fd60db40af816301662a3c03b817d024104561328114820f099428982eb064e041c08ac187030a06041b680b3151e0c0a083c3270af211cc132851305d61fac2df818302fe16c403b815b028d02ee05f8063115606c449381af12fe06cc47481ad13ae02dc2eb838303460df42e8811501760b9c16f82e3140e2a34540861704262ae414c84730b36041c3a286fd0c3618ec35e8aa90af2144423241078362249c0d7897f035a275c0d186970d5e1ab455a863b0ae6143450b40bf80c622ac0d689d7016e06bc1be85db0ba20e1c3b787690ed62c3c55c82990c761c3c34086570b8d02ee0318123022a02ec0d88927035e25fc0d988e9035a275c05b81a306fa17441c3836d22462e9c0598a8f01ca45943ec8aa9020e281c00c8575156a02fc3a2863b0c2a15e41d181e7157206d423986350182287c02d8222820f018c09181150176041a091c8ab035a275c0d7834b068a0a641098a8c822b06bc031897f035a275c1be85d1063e0c9c540846b0c75041e0d88927035e25fc0d988e903460db4072861b1551039654780b30a22056205fc6970d5618ec2bc8732817706cc474826104ca281c30b8ab880c702dc0d981ad034606bc11880bb02720c6445188d500c616cc2dd85b70a1a1424288851313d227ac4f089f3017e038414c80e5020e1f7c1308265135e18644f84107835a0b9c30d89ae81cb175c1c181ad112a22243a886bd0dfa1a5c355831681c3175c2e4838306ea1b4449586fc817f06b445181af06760d044e482130531018e0d680bb027206cc46a88a3063208c405b8383034606bc1be80e5135e006413082e7022a0a6405f89f10ede11cc083833b1392084c4f980632196030407087951386443c3ec86f105d21a5c548406385ce098400c81ad035e0df41c3805b00c6056c204812504461ebc0da87db05d1041e173826100320db409180b3020d02fe0d981ad11aa068c2ed83870d02196418289e7015626ec23486a1067a2c1c05f411584620b9c0d981ad0272235413080190632068c2ed83870ed20d0409187df06da056c44a80b3018216d4239875313e218fc34040e5835a02ec09c81b311aa228c11880b7034606bc1be85d101ca04541b282df05d60b8c4e489f31386185c4f8847304260a6420586bd0daa27ac2c98751112621041b5846b8d5a1d12205c1ad035e04e44518213053206cc46a84730632175c0d1849914160dac4fa871f0d2e328c3998885110e2154420874d1591084e2eb85c906ea1b4c4958a0a822b02ec09c81ad114602dc0d78213067a0cec1a089bb13920a640e8830513e2102c4fa846b0cc214b42e48375022a1d82296c75509b718bc649446b870e0dd4124440b86fa17443a1833f81f21d12182c5db070e196c3404213817604e407281b3035a235405b81a3035e0df42ed85d1070e084c12b8265137627c42ea86810c3218fc32e865b13c2279c14c8a2908e2165c3a1875306d620f2109c0bb027203940d981ad11aa0c6411881a3174e0db410980b302b22784182861b13e50c5e39989f4860b02ec09c81ad0462) (ReplayFast.packedGroup 6 0x16143a1415b872243fa0acc2ab037d051e166814715c604920a3c2cd01ae04940a0c293027f0ca4156413d88ee0ea209dc4c1094204e6000911e824b035c14741238ace17042b2412189b20ed208fc68f05a20a3a08ac6890d6d041e133824681f311dc20040e78e2e03962d0876281c317e487840c18e1a43c205fc687134902ee300829a816f1a3427784a4816711441d540958e921b2a047c5db0ba20e4c1c78424803306b40d7815311a206b40d7815300322f645e3808f00922cda047c1b3035e0eb4047408980922f1a033c6f30c390196379861e80c721841db4019836606b40d780b700c601940a0813d118a02544ab826508e602ec00c863f00ce0a641a0808880cf006431f80bb035e018c0328141036606b409e88c5012a255c239876f1136068c1be85d1017e17e45648859108215b42b4895b12a21d0c3a2870f0ae100660d681af00c601940a0813d113617241ba80670bbe006405980cf0ec902ce00c869700ce177c05d81af00c601940a081b3035a04f4462809512ae11cc132876f036223fc05b81a306fa174414c8a2906821d0c4ad856d06361ccc44388890bfe17f442087df184e31ac284851105ce0b7c237401980ce02ec0d7806300ca05040d981ad027a231404a895708e609943b781b111fe02dc2eb838306fa17443a2801912b60a642b6831b068202cc28985fb0dfa2562033c0bb035e018c0328141036606b409e88c5012a255c23982650ede226c0d888ff016e175c1c1837d0bb61744033874512b615b418d801905321c7c1a08c93193618cc320894d129e02cc28685090a22144c4a88953129625641cf86fd0d9a10941fb85ea816706b40d881af11fe175c0d187fd0fd6222c16f82eb0ea2251c4ac86bd141500660d7806300ca05040d6813d016625142e8837d0e8a256c18d856d017606cc462809512ae11cc132876f036223fc05b85c90346176c1c383750eca1d8c05f868b0e461ffc40a862b22ca1e0439a86330c6a253420484270436016c0db80c1003224fa059c065035a018c0a0813d035e17441be874512b60c6c2b680bb0366231404a895708e609943b7889b036223fc2e481a306ea0b8c05987650d7a02fc40487eb221e0cec33789470426256205fc1af035a226c0d888ff0a12144c4a980e112b102ce0318065028206b40d7813d0ba20df43a2895b012a255c05b871f09b5019e05d81af00c601940a081b3035a04f4462809512ae11cc132876f113606c447f80b703461a5c033895b0ada0c6c399888710821434284851312a2254c4ac86af01c2251414c82e30b79019e34b80bb035e018c0328141036606b409e88c5012a255c239876f036223fc0d180670d5a1ac44ac895105d6144c2b487e680cf17441be8743017606bc0318065028206cc0d6813d118a02544ab82650ede06c447f80b70346176c1c38375128a0c5417180bf053228a41a0862b06da1f7c05988950ea6190c4a1824d011601dc02d8427043e25340338408817f06bc0d685d106fa1d0c342889b0e1e17aa05dc06300ca05040d781ad027a226c2e483750b16163c29985310b1a254c14c894f01f206bc0318065027a05040d6858d129e163c14c889b06fa174433180bb06360c544ad89450a961d1205dc06500c6050409e81ad035e163c14c858d129e19944a1833d0c7e06c447f889b0b16254c070895905d606cc462809512ae11cc13281a321c902560318065027a05040d681af0bb60e1c34080950b1e163414c8659129d02560318065028204f405d8095035a06bc44d85db070e1a04083895b063615b43b581b3118a06c447f80b70bae0e0c0d188411012221c3ee88130e661a5c05f894b00360f3c1cb80e512b2185c37e804316561d5438f40e58d2e06b40d785d70ba21a6c2678950817f1a5c0d681af1136176c1c38681020e256c0d988c5036223fc1c1837d0c2a18644ac893f0d3a006413082e91522251205dc1ad036206bc47f85110a26252c30a8958812b01940d68063028204f40d7889b0bb60e1c340810712b60c6c3b5863f036623140d888ff016e068c2da846908e2253c4a580e70cba185414c894312b20d0412b82eb1471019603180b7036606b40d181af06fa176c2e883870b2a02ec44f8949119e048c05f870305d601942da847308d211c44ec89d1139a1a04073865d0b9e18fc14c89b5023e0d2412b8327147101960318595017e1c0c28982eb024606b40d780bb129215bc0d988cf016e068c2ed838700ca0a642c788410b7e224c2d887b3012a1a0431f875306ce056408a89cd003218644d4409580c6165405f87030a26068c0d681af017625242b7812300ca0a642c7884110b221cc17581b3119e276437885ed0ff501960318595017e1c0c0d681af017625242b785c903460dd407280650eca1af40c740658246018c2ca80bf0e06144c0d681af017625242b781a301ca16fc3d985b1108221cc17581b3119e227c09289d102420c1408389b50de2047c12b80950d36056405e89d300ca2732090c1ad017618fc09180630b2a02fc3818513035e25242b781a301ca210442c8120824b18fc09180630b2a02fc3818513035a06bc05d89490ade068c072884110b2039c090c9d90e5612d208ac7b30b6204ea07cc7650ec61b6c36b80f90c5617aa07cc5c90bb611642778c6e81cb02ec0d680630b1a)) (q (ReplayFast.packedGroup 6 0x134c58048c78d062322462c5ef1ca522ee2f985ef203122ae2f78fda914717fc377489f8d061bcc35948898c521a02442c0250bee17bc2f986cd01b600042578f2b0b660f244448eee90eb21d42f78885095e1cba442c5ef10ea1b3401280db1e5617cc00085b307922214444cccf11223d0a442c5f70bde036c77746cd81ae1b3243ac025110a21d4444889d073642cc29d80531cb522760128875000222242f985ef0bee2272444c5ef1cd121d62f78874910b17cc2f785f7000212bc4448885113b16cc029889b879222567af8cf311224062442c5ef01ae2212448c201149d22262f7802500a63fea012c48900491c263a48708910f135c444472f81b638ba1d5c295089500962fe88870bde0eac2fb85f31122224c2f78e53095e001400090031ebe40643828105149e407467981dd0cf2046c411878b009a009439789969127036c787489180aa036c2f78f0e8e5f400c2268e0c8757221c02b805301e20eac2f785f30bee036c0008f411c5e3d0c7778893149e1ca40ee8f01045e013c0e588910fa60f043c6872e8757036c2f7800507563cca449c5f70bde3bbc0828cce91233ccc2268de2911f295404a488b8b4e1d7231dc6830de618ea444c2b5099d221e2f780d70d9a22160298eb68e6b015439a487581ae3892439c0531eb921a62f78df490c317dc2f785f31f351d3e002874e90b717bc7ce48598bee3d5242ac5ef1c7921460268dea909f17bc420c0571f1120f60268f00906b18ac31744cf8a6e025432b84928303046c07e410583020d241008105099d20c60f781c08d4318a4350444b8d06112a414c5ef1f11206e2f98f8c902b17cc6fc48138092348a404c5ef1f551ffe2fb8f5e8fd717bc3f5463b8c0e18ea3fdc5f31c411f762f787dc8fd717cc73b47e7809e386a3efc5f31e251f762f98f428fb317bc35147c98bde17cc76b47b38092352a3d7c5ef1d5114e629c8fd08f2b169c3b1474b8c4e1d2a225c6f308961ad42c284c68f1f036c77f478581b6378239ac05701ae1cd21d5c60307551e0e06b8e228ef7036c6e5477187ba1be430e46df8bca177c37991150e1e1ad2321c6430dbd1db637980670c4609dc4b340d18b0e03423b5c5cd0b8a11f42b083fe83db1e0c0f6476780ae01446ff475381b63c123a8c0db1df91d3e313912e8e9b1a0c22544db8c564402225c6f30d6d0eae2258629075644f42f584db0b92175c57a473581b63a0a357c0d70d5d1cce06d8e288e63036c789472f878e2372396c6f30dbd1cae34990ea830308041ef8181099d1ca600081ef03b209fc0e147278de607140aec6b702ba1ad238bc33f00fa1c362a283fe8e0b18ac85841818302188a0f6c98f143207b457881d90386099c1aa8ae3006d1c0e22a82128e03113410946ef947607bc0e18a5103811b8e15a81cc8c771b9436f863b22791b761a987648db71154121832313651b5e06d8f0c875718a41d546d18c561d2a366c0db1d151ab606b86ac8d5f036c74346ad81b639fa355c66b1e651aa608d80ec8d4b015402990068d47015402990028d430eac225869d80be101234dc453088a01f2337c4f508a644f2335c05500ae3c3a332c55b0805198e06d8f088cb71f4c0e6465986721c7232bd0af10c918be53a844d121218ba321c6e50c770d64488463587ba18ce27183c28c5f287420245dd896212422cbc0d70b2d16ee06f85ba8bab036c71645cf81be036c79845c783ee211211bc7c9046d16f606b8eb48b77035c06d8e888b6f16b40ce45b58eaa1c922d9c535211229c22d8c4b114e1166e2ad84048b2f036c7424595818601fa2c9c4e70575163e1e483b28b1b07843f1458b8186000412c815f82be00fa2bac5c10b9a11622b9c1d10a6314c401d456f845e0f2433b456d859e1b922b4ccc900a633aa2b3c4d5076d159671880531ca9157e26a90bf14e1152e1ad819c8a6b13541da453389a60eda298c12b025e149401f452d8a2a131a288c5c10b9613f2286c07f0106162489b45098b3e2b2a283c4f10785139619f807d087e100226dc405080216742be8560899f00041ef8040899b06bc0d9807e8997145426744b78f3a03b225ac2d122a512661ae86e0867f106419f448d889213a4142448b87920ed2239c1f703b111c61a6834f11e511be20289150ee111ae2e085c3099d119e2e685d3099d1196178812e883f1284252857b099d104626e83dd034510361ae8762881715fc39f440981be0b3c14743cf83ee01021d5c44b080a249420043a3859e036c147438381be0a3a1b5c3dd09ca0f0a1b2c57b0b06100a036c3b700da124a1a5c55505c6157c202434987be0f0a1a3c4f907850d0626685cb09950cfe20f807c867b170c2b0433b869a2b5a191c6030cd50c6e1e88890827b11d409e413b8d0e04ea18cc62709150966004825880cf17ec03340658bf6019218bc69515c10c561f2848c860b036420640618d120182181c2670ba90bae2fd846685d3035c3c242e38c56141a16fc68b21d10aee345876685331a2437142658c06280a08fc0d7023d039e1a980e684630d5c49442238c1644f2109c5fd11a507961af88d8836f0d7c41441a38c160f0a0c7c78314a5061e1c78a2c830b1464354418381be1dea0c0c2ff0bb905fe1a98a2e8073149401c416b8d2a28aa0b1c69513f50586151828c82bf0bec097415d8672) (q (ReplayFast.packedGroup 6 0x6241c686a7121223ac35d82e3189210ac294877f18a106260478c4d0312012c5a34189836606bc472408f811e0e3445e82e70112011c047c38d117a023c1738b3700a62d0a047c8bd071a18ac1c98a1d0802023c0458189225e2472047ca1d011e0df42fb84cc91e3002c4e5438d923e0e344784a078bf61ba248fcc2b071b01240d681af071a017c0298a1f166d0e3602f838c899b2d8458d8909099a2fca3e5ca1d0f951a9e174891f05d2281c5d581b3035e0eb45d28a1d0d4d287e06d8150940f0ba45034a1d801e023a50bc0dd0aae285a1c5c3c7071521de253838a8fab077c3bec8770399196e3c6865a870f1f540e7437d836606bc004808085d30ba43be43758bf21caa174c05f003206b40d7837d06ea0e4c17480d702a20c4c349862b080a06242f542e9836606b41c38375014a029c22882e9049128661c988ed8c52180486f44cd8bae176c1d788ec811f06cc0d784cd011e0202476c3ed11d9285e0d681af02a10e961d284a2942317fc8784a099796235e0298c2a868f0f541a346518c021b84328861c83ab07bc2ff81d4917b06b40d7805f11a2235c45e46c5844a1b1246bc24f07191df60d681af00be234406a815080f701ec003469d8bb6174421241898b92176c2fe85f908c1023e3be839703122824047807b053a1a721c6c0190bae17240d6837d0bb60dd41c6469d8d3a001c0128b77009e30da34ec3970312235c228869c91af06cc0d6838706ea235a3bec77d00f6023c39480069413175c2e481ad06fa176c1ba83f90c5600641c6c31301b60e32503c05717412816347828e94070d4c1894a018d1228c24ffc583099122a60f5829f1152070a4fec5a509fd27ee30490dc822b0a9c08a49958d2a037c1a8899493eb146c09749f38eea0ed23fac013136a1fd40e245a18b420c5a4f8c317136214542d285028e831d043a285410b0a26c24f7c503083d27b60ec826903b507c60f8823903ad1d963a08a37138a1d0a2b5c7650ad6169c18b49e785ee0e0a28dc51b0a421282454c001115207624f0c27501a527762ff81da93b714542c2807c93b3189c4b349d786aa0d3c1b8836f055a1a24149419b86ae044c0cd471986161c624eac26b0cd9274e00581c093a30d3416d407380e610a24c6c689054e26324e7c26f158d27362c384c89393135c24749c7866627da4e2c4bf1305270e34485e3000a2a824e0c22f0395212611c8848937f00142f4828f05220bbc0d549bb8d120a424dcc3e10c4126de4db8ef51dda14dc77549b7a20e14f429d8f8692df25bc23044cb899626c24dac013038514e629c8fd71dfe14f47e445398a7214ec29b8efc8a7314e478249b18d2a037c251446f86ca11ba4d7c4790cba2b0a1fac57d07ea158a4d6c29f05820e0a4d5c57d0ac526a615381be934b037c27982d1022d262e0b5898b02c5267e87a80fe867b15ec19e84c8933b1fdc2b0499b857e0bdc08749998a0213fc28b83c0932f036c0a7899586ae0a4a2dbc0a50b6e02a21c1c6950705264e3478292931f1a3c349875e931b1dcc14849838d0e128a4c0c35504da00da181c1ef037e0c0c51d497f8d0e1304250497d8bc2177c20184a3094a160c237c51508dd25ee2bd85150b3a01f24b6c96d223d25de48a9141080925ce17682f30d6925c62fb8fa286ff0dfc20d8177080925b688e837f094525a688f83a90a2a26c24b2c3d9148218724b0c41d0751256e2f78daa92b3084c6694957946e1ae24a9c5fd0c5d25460228d64929f01e4509476d8bf61db2480c00f12011dae23b876a8ee3000456d46d187261b42382c3930e0904162fe81048e5317fc39446ab8bfa1dc2351c6a30d550d2e315834a91ff182447f46358bfa18d2204c68d0811253634389b686d717f41b543498bfa0d221a3c607068d21ae004886a8ed317bc0278df48c971dbc3b4864a929737bc4a4c04f1eb1251e2fb8f4a928b17bc66e49438bde386226dc39309b524fe13783398672087a494c42907fd249e029804d1bfd24962f7904c9247120c52f489d8906145c1f6489b8bfe084c1a483df03ee1694311851909fd22561c985ff0c5644ba442c2010016070a43ac003114521c61c980068fb7113489e40258fb600942f786cc8fb717bc3ed47ff81ae3a5a3edc053004a1f6606b8eb68e5f035c75846ef8bde1ffa332c0531eb1166e2f78f7c8a2710ac03140258a2600944424513804a17bc39742e78c56199212ac62b0b35009643a80250c561f620f3c5ef1ff5009601285f70bde17cc02981e704aa12bc2d983c90002225212ac00510ea1a4c2f585f30002395c1538a4f0c221adc253889c83cf000471e84af113616ca012c0250bde079c2578e6883cf009443a85f70be6001400086ef004a17dc2f785f31246135c24788230f4641f442e80531f820ad446181cd01fa1b2417382550a261bc443887db03ce046c726492390ea249449146ef838e17fc89786ee924b00144884923804a17bc82749118bf644020d4c6c9078e1bac31141a7834e06a4075450f838607140ee82090a1e072a239c5ff08e5241e3a4822f0c9d241628a86e49203070c0e281eb042923fe16a823f03b523a60258d888ddf3f147c08c670ddd234e23f88d2881b076c37086e50b4e1032471c53708661dfa46cc3c70a69235631188d384ee1a02467c5ef1fbd02ee31480ba9193) (ReplayFast.packedGroup 6 0x23e2608687074e023c88f432d86c61de41968178957718a457e4ab989020ea250ec0d714392ade00985d0956b11343904ab189a6123a556c48f09a20d223d0c00b222d1e263c487a08b7f2fac5f385be955717bc2f98d0a85a708fc16949fb859e27ea554c0df0031139e3c3810f09ce04ca551c037042a07ec0e04a858d220e545424aa185b607a401b4a9d80ae384a522c5f31e0d27ae80685ed202122a615e88a8903b174c40e4905a27a239c4f549018c0e13bc38ac4a50cbf128489e89190b3e15ec545807c86db1794303913d0dd216ac1a9865f0e290c7612d831d06d923662cf847500f9224e29186fc8fb300341a488df0b22084c28a85830b4a04f403e469f87aa17f427783c28a9f1bcc341874d0b0a1ad2077c54f203203bc7d58001112503be06f900d004a3fb43ec80ef09a213544468ffa81df000406f900d004a3fb4077901b0bf6153c3ec84a7091e208c842869f055e1a3c46c84c90b060ea41e383d51539236628f89048d3f037c80684a7091e208c3d187d901fa0464411907d01be40340128fed0fb200040e681dd1ca6046c67983e7008103be06f900d004a3fb42a790190fb2129c15a84d705e2123c112882310421e8c83e885d0f3a29140e686c90d9605ec0ee87470bea1a7c7af89b5016a0a0c13f829f01b6394c1b08f0f042a03bc6c748938ba217d47af454f8a9e037c806472d8bf61cb22a7c893004a3fb448087d9004a3fb400084a709aa123c411908500aa400c0238d8f11b225821cfc62b098a0e7c2a78402953f011c6c74a9d8a6a3fea480c9011ff5040e1c783e7001a237c081800693cf27d4290846513cd2a6e1b7837b048d04c630081308717004c41981c1052a077435488dd094e0e2a54cc557083a105c20d84b900fa2a44549c5a90b5a1ef2548c15702a20cb4509428184fa0a0450a4a8f8c160762546c0a5134e02b2541c15106a20552540c555094511be18b846f136129d616688f286cf036c1488817005d0d7e1af836694db09dc177803682631d543138668806b00d4098466186ba198412443278af20c9c0b441a38ba614640d1846094cb0dbc1bd824c94c30f54390888d06d6169421f84c500fa106c1d34a5386ba1d82528c4bd1361292e2f88f2a948317c47994a3d8be23d0a51cc5f11ab527562fa8db485fb42b414482fd10fa2232378c51700f9006600c8a0084f309e44ea42e585ca1bc2518c1d10c4116be55182da86a30d440d043678b5e06721b1c8e1056d08b61b383630459149e2c1847d00f909c6240827085ff149c17f86fc945f28c45178ffb04223622518cf7d1ad2083c7ac4a2f841a082c6d54a2d88ea4482515c68d09d61292514c6892031288e194834f006d28762ff82cd142f1a241e288750bd5282625c807c9103177c440487f90fe18824f5d0870d4e1eea4f4c3770805276e31489cb883a0eea4e1c2b509b203f24d3c47b13c1245635d891509e21a842268449093e0d9434d49938a4611dc03e498d89ea44f24c0c191021d1dbe7528ead09a63a9a131c76f04c61f8a4bec5f71ec925ee2f88ed8833f11d4041419b8336067a4b7c96f1ebd21be4378f5092ef014c6c7496f8bde3d5a4b6c96d0422082c787496d9ab608346a949698bee40aa4aac5ef1acd24ce17b812a850b167c142491f8c16088c48c859f00f906be08881170a4206ba48ec9a509e60ba40a683169217168c2d483169213421c57e84a70a2524060008721111a02c409e85a5098916d634586270b6923e61f083a891ef16941d484750f9523ae2fb85f11e3d142625085090949239634384c10fe90e961d484210749235e79985f11dd523462f78f92919717dc7f548c1879216ca3fac7f5094122f686381ca9147000c2f540198032263243ac01913851fd600c896c8f9700644b4477f8032276a3b9c019130111be00c846e8e2f00644bb46bb803225f2353c01912f51a7600c87f486ff00641bf469b803225ba2edc01910e9175e00c89008ba3006445145c980321c5a272c0190d350d2e00c834a867f006419f44cd80321392262c0190989131e00c89a6842b006410a433b80320cea1e7c0190ee50f1600c8aaa8637006418d43bb8032288a017c019005d0ec600c83c4874b00641d8438980320e221c2c019070905de00c81768433006410c437780320dda113c019044d01f600c807c806f006401b438d882e10021bec019077e25ec20242f1918643bc247410388e60f3c08182f114c10ba6168899284e301d41384287832a2a9a0d9c1910f0e06c608881af85e204ca0d6c42b0acd017e30490de803300640d681af00be287a044c3bb0751006600c81b3035e23441d6808881c70034438408981c602220c4c5fd21e102260448b3681c7014c0238b42811f00041d2401b894e16ca00cc08f0032176c2e887cb0851006600c8529035a06bc46b8a1f17950066047869d0032314450b8a08803300642e885db011e016c21440198bb617440478425168e017c2448019035e06b44aa81b11216175c2e88b8d098e038c4f44019836206cc02f84890bae06bc2e88b8d098e006446088cb01c623da00cc019011a2db200cc05f00320e4c24486a705d2175c2e481b3035a176c0d88909189213f426a88f9126627ac0798a99050e105459083ed00362b32047c08f06fa2db41c6818905ce01345e5437d811e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16e42bc87810fc6078c00f80af00ee0974053863d1c35078e3f1829503ba098c18e81e3136a18f459742298f1608a4057808d014e036c6f241ad904642140d642b9838e26cc1208b3d0bae0ace02b8dea8563395402b8e6e852f013c02b80491675094e6e78051008a2d0c72741e1904642140d680211046421426a87a30f16078408d80fd01f6094c14b80970acd0a5e01280010ba209c66f6825b8be23852129c2af014e02bc114c01f03ba258a0f0c025034f2cdc2f88e5e82d3090c056416580a638aa05ec025017904260b28ef88133015c02a80db1e0d008601080250132036c71580531c95026601084d5004a042425384ab096212a404c80bd817a05960298fa28133208c3d184d5023603f407d8345034a4214410879d004a0ed44e183b7079602642cc8165052a03a409b818d13ca05a20b2c1a5004a05943fe89e5031a014c7f9874d1fe1059662e874d18b1042641187a3023603f407d8345034a4214410879d01d61aa409b82dd017a0ed41db83cd079602642cc818d021227940b281698ffa036c5e640bd81b63be2010c823210a00842b3405990421e7441187a3023603ac35480fd01f60c7c1a2818d04a605a2010c4d510461e8c3c5842b00b2012c02b805507e20144216843103c2390408d80fd01f60d140c687c10f8a27948738781034e0f1c46e802104c202f20d3c11b10421e74000911f0752129c07586a9034e0b7418f832702d216e43f18229014e37fa114c11b10421e74412881910461e2c00b80af04e2007c1c5825b03c6098c31e8f5083c3208c8428001076a0f1c12a911f05620acc2538733021320843ce882320fa1e8c3c5811b01d61aa40d380fb063e06343e089e521ce05a42dc87e303c2072c12b801e80b3016421584d510421e7441187a3210a000411483b5078e0f2c88f84a704aa0acc04c8297023603ac07d8599026e042204cd07d0f46025c04c80fb003a072a14bc82309aa42141da83c7002e1dec0238b4484ab41f43d180fd003a0732114c42b09aa08a47228e490c522bf469680491c8108a641187a30f16046c07e80fb0b32025c114843d079611a40104229868a20843ce8823210a000440f840f031a04dc07584a713f101662158823210a1354410879d10ba1e8c00b800120f610ec21c842f0a6a0f1c1e6911f094e163402c8229023603ac35480fd01f60b7414b8345026e1d440c687c3221e1fcc17282b90d8e1d4c2f882551e0108a600083a91c8a2cfc6e64059904641f40ef89c10396089411480ad1b9e20843ce88230f461e2c08d80eb01f6007c09b805d017a01643c9458d8002208c8428535078e447c25384d520f620843ce907d0f4629742df8b45023603ac35481a701fa03ec16e831f056604dc0c687c113ca439c02c8169138216e42c64b45802e1dec0298e4f00022d0e4b08d2e8ef700041d4877b0baa2cfe05680a712c2105c55245bf8002208c8428535078e447c25383cd09aa012402387330092208c410879d0f461e2c08d80eb0d5203f407d805d02ca0a54159801f031a077420789b50b7d2976000911f094e20843ce88230f162d0c6e68b3f1bd2046c07586a900ba297400f4b4380020ea4410879d10461e2c00b80ad014e09ac240827101a62584722838b1e992ce60008b3707522cfc05680a704721204069896116712d062f68f8c967f000459e89611a3a2adc68d4b3d9be22adc7014b3b9ba2258468b4b398e5238ea59bc0010ba238da212c481084e1094037911e966b0d6c1aa810e966701447ad4b318be23832597cf991f1210cc7be4b2d88f2117a595c2110416405a594c517090a01f2593ce61045e392a58ec0a708ae2c72271c4e300f92c9612480a8922f245c7cc4b2386f60922590c2690c411dbe3b78b211f8e13547ea4b2189ae13647df4b1f8bea41824d1c38513452c76223807c8dbb169c36e402f869e00ba58dce5100ae39aa57ac60709de0ef2535caef0a9a01f2503c0df05a20ba427980e7140d102620482cf0c122bd2503c695140d1c3e2ce85030b96158a1b6c39105a21a3c174860706da17aa16ac2d5058a00da358c2a1054a00da2b5c009222d03de2ac8aaf10720c448a986b114d61c7c1ac862701ee15aa060c70f0181264e27784490c0e264c1e14b198d1a12923d7c7af1d462c5e19288df07ce23c4442820100ea298c0214b15818616da589c48507512c46134835503a20922587c60b03ad2c362ab8aff07fe1794224843f0946129454185150b0e01f2355c5fd07aa187435586f505f91ce639c8426958f0f54563454b814e152c0544b0b87220e4c04f845a948f00ac52347138e2628da4a7c333129d2c2606d8018960f036434a82cd160b2bd41474b038b8a174c27e4b0182ee0ea257dc41700f90e7e3158afd12c2421c23b839e95f31bcc2ef80670c4609de13b820495ef0e0c57acae302d524a62a485c50b8224a2579c5490b8a170418b85a51251260e2608982871b10fc1c643538dca1b841a9879495c727b40ed8ae314452bc61c0887d0bbe220413b862295df12942518aed89d22bae25e807c866f17b467a408181020cdc0414ae98bee334a56dc5f119e52b662f086b685e3135c178498d8c0e263256bc477090a029a566d11f00ce11fc2624ac988821002563c3c311ef23dc1e049fd878627f41e04abd802225821d2c0110749) (ReplayFast.packedGroup 6 0x15b41ff420f871a15b41fe420d841a36ec1058f92841b083c1068d6c907f09bc41f4a9982ee2af2044c089150300444384a7987b215b403e83ff067e11b406e89fe94ef003c438498d81ba2632203c44d080d0f8e00683e3019200f2537ced11a0a046c7384a5d80fa295625e84228f1306043c488dc948f21943d38180945b0f441d3847511cd138e27a84e2944f17f41ea857894470f54047437f845e230a05fc0bf06fe023a1cfc011073d27fe2a580d3154a0dcc53c49f988362bea07cc0f9074d279e15b87b1014e09ac56f49e5860a13c42f0913c82cf0c1c0b3499b81ae06443bc814f05160ccc56844a98c16128425484a4925f0604616892e91df17f448c88ef0785265e30480b709de12a4250498d8aae1aea4b1c5ef1ddd25862f88f0e929f124c6168180923b3c8c2f68f1e82cf14ec0b3421185260ca4147420d842208346c6456d8a9215b2461c2b5123a230a48fc2b50dc6247652a86ca922b17bc2f685f11ee524167f588f78bde4032477c3dd00f907a60f481eb006d15ce15e857285ff0f5412e41158d120a9c08a8a0105221d3437d89d084771a241e2823b057a0b1c01b86b105220cbc35c41138dfa0bfc28c811291db1a1439d86b491b717d47b448d9a23e27fc1d448d581b635540298d8691a7037c1a548d18a3e060a40fc5a5014d2066148829313160bb41b782ac8ffb152429f8a0903051b660e7842b0db11fce27484bf00f91f8e35880d08e831a4c14987230e3e189c53b471981be1d0419a87188f8f0004188883905ce156c4a781548f8b2a441d347c38c72289c89e47c1936203740b189c702a91eb6004887082e705cc2c089c48acf159c147479385ea288a3c5c2f702651afe015848501a5081617782048b7f17942ef82c303ea1bdc37281a50c46164628b84fc898f0dcc2df40d18e321afc15e80368113000420e9087157a131c1ff859101122a2c1e8844d0892034403e44c7898e177c1fd89048f0b134c4314781808e014c6b2477ba10e2af457e836586ca14743a9c44f00f91d460298f648e5b011c6ba4713804a2342361c5ef1d31137e25d84df093918ce06e86331dcd1a9e4688f6c8cdf216c7ba45b9809e37b218dc5b900020f044c6831b00fa1fdc1ff463d9ee617b47b7463380a63d5a1e9c3d309ba0f0a2d3c5a70255180e77280571dd5175e02980491aad175620e8a728b7f09d42db45b987a618ca2d3c2fb15c9166606b8eae8b1b188c469861c8af3235430e456d8a7e01f2072c6f3063e1b941ac80e48acf2b8c14945658cfa438a085c3570215081613481d104091436133826b0a1903f607e90db039d149e16c8116895315ec545891e88870a441e78a0480cb1bcc2fd80650c46120c1f6443d801a23bc1eb88f6886304f4473442d8afe1d12207c0d91229101e06e8b0c8347148c0d143f585de2a821f8c69513cd06ce06a81b286fb11341be42878b8a0a1a1b6c0d706d90f2e06e8a9881770e4c05d43a38c1215b21c5c0d713350da61868996868b11f452343278b5a2c2a18fc6830e590c763488a8085d3035c48e42e58bfe268216ec57d14590ae600285ea8563180c22142978b3e0fd20f6c00b03d9098e34783a284bb11545374255865e1c4a129c57d11b108b628e85268453035c17441e38bfe236a0f0c6070cdd06b61168368834f1bcc34186b3066a1d320d2c6e50b4e1b820c6c037042a07ec05a4169800204de2fe8ac681ff0ea42fd8acd00ce1bcc2e288d481df3ed42f88f4880b3000405680a700b22ae455240eb96061a9a04bd08504aa0ed2046c6e90dc2144458185a900bb146403e40219046421426a87a3004a1224010817b01fe03ec08d81ad00ba025c04680ef1a5a03ac15a85fb1a7503be02480470e6503ae15780f1075e000469683b5056a0f1c69d80db0d1e0d7c3748b030b521f2a04bc1ad00ba208c3d184d5004205ec07d811b210a00940008535078e174404b8d2b013317c469b4097800201247258e35223e01de2f880ee80bb009441184d50f4600840bd80ff01f60174046811b0002025c03b8abb09aa208c3d1802102f603ec08d809900ae01543994099904613543d1802102f603ec08d8e4f00a6175204bc11b09aa41f4842907b0a6a0f1c00e89611c8a2704727408d8236421483e80051c860ed415a801d1cca072c04c8e5d11da2c9a02ec8230f461354010817b01f6046c01281a710461e8c26a802102f603ec08d80ff055e421402e83b480ef0ac42b2814b0f750176411908500020f1c4b0805d056241ec7368ab70be238ea02ec00113660172010c4d5104642143d6802080b32b5c55340218002078401081ad00b201dc02e81e10002258402d8021035a01640e38823210a135400b8025011605a4158907b1cda17c459c407780020ea400b8077015a029c2408aa480ef000402ec29704a5016641184d510421e743d1878b0002046c07e80fb055e1b0c1e3911f00b2129c07581370bfe07640ee801f015e023402e80a701b6346202cc05b10461e8c26a811b01fa0abc07d88210f3a1e2c000911f07522584253840701d61aa409b829500b218140b481d903b6077400f808d057217c43c280571c19016608d88210f3a03ac354831f10461e8c26a80fd05ba03ec09b8345034a0abc41288190f1642141d7822920f60edc04b8439031a01643e289e50f8e)) (q (ReplayFast.packedGroup 6 0x18ac5c6801106ca1efc3354b8d827a23aa5c4cf090d423c425bfc7c7027a2dfc5c48b8b8092353a5c4c7c716fe04f47724b87809235a240ac8151bd92dfe3e38b7e970b01243cb4b838be23b2a5c0c5f11ff52dfe09e8b7f1473012451c47c781b61f1a5bfc13d12c12df606a81b896f7013c6a94b798bea357a5a5cb4b009e01246904b4b9c1201146c347c787261f1c00347818092346209ec13d16961e04315840296ef1b0c749413d80a604f44b74b758b363da24aec95d1be92dce6f786a11bed2dc67ac86a11ec101b6857880f09a601b23c0c13d0f012dae0238d64969704f402680531bd52bf62fb8afc8a43030c2904afd8be240d23bdc5f70be23b0a09ecb6b0c562dc40088afd027a1dec5a58b6a96e317dc0298b5a96c717dc5b14b6f8bee2db62f8903c96d7014c5b4c04716cf17c46c74b658be2394a5b1c5f5206d2d862f8900c90db2ac44368a4296bf17c46e247178bea40422c1c4170b06155438b4b5d8be2406a5adc5f11fd92d462f88d24969718ac1bb8b4a969f17c467e4b4b8bee013412d4b478be232e2581c5f519fd2bc62fb85f51c2d291e0238053009a347a201c41d15921dea1bbc011083a2bf42018377075127a62fa85f120991e5e2f88daa86cb0d943cb8011083a27a457e43658f2e421c57e813d06c928f62fb8a3c948317c470c4a3d8be24092511c5f1209502fe05f8ab893b3079c7f34943928638424d7c5f70bea409a4d5c30b006d2626006829c92cb012c02b8d52927b0b3c24581d90002186c46c48d78d06235a488c6fd14160be414748d78de60a2243bc1690915210e57889d88fe708e449e47e383ee078c1ef8213135e188236dc25d0db61864422415f81ae1a4c166815f10851f2e50d8f10847709943e5841101be2bac3f9823a8f971a1c17044c380fa0f641e141398272130c2c5404187ce01023b1c7d907aa030239fc68f06a60a4a360c22905a20d4a357c4f30e7d197e260808f02760e9c2ce89aa852f0f542608a230e420a5c1d3443388661172301c6030cbe0072335c5f5147919862f88f3a8cbf17c433544f9945a0e221bfc74906fd139679d85ed1e790f0e27283c289eb258c773440d89e20c1406c865e803b235c5a380130ba200721d1c8210f3a1aa216ac6f30d0618241678a1d0746069458185910ca215e2144c609081907ce37986830c122234144896505d613d40f982d5098a069a25bca4701290a263908b0f135e0a2224cd1050fc50b5630482d5006e1264479448b8d1e0b3c2b3443189a6122a011c6b1137500765a7801d11ae080425b401d999613e40118f33086200745a388d700261a0c153872680473ccc218801d11ae2d1c1c78f0b1dfa0c6479a89c10fa61e34407804f1bc2244400984b701fe07ec1e383d500463c9c05783b50766134421580a90cc20c7a27cc1dd1e6610c425bcb4711ae0a9c4da44318bda3cda17ac00d0c0e0f5c17a4041801a010409388d885eb0f0c21884f50f9503062fd838f0d061bcc0678af90c460dc417782f5034a1b8432888c701821d8a1b6c6f316a9025e27c836c803b00745208f391dfa2d1c1f388df0fb2129c79384d31562018c411907d10ba025c74382b50dc60bc436486cb03ba191c3758b510c45025e5a3800d096d007679c88d719961abc79b8efd14822d1c5a58f2709a600744c48e87056a025c3608823078e21dc2474989968e004c5a384b7871e424200ecb4b1e4e29042698b4703ba26d47168295096226244318821003a12da357cb470026332c77e8a410032293c71686af03ba2d6626b82b503022d5e86d86e284ef188c13b861c96ab1bdc1564b538c6a112a5a8c5f91e6926960f782a7155226a40b1800f100228ea39fc3170306281c16889a505be1cfa44ec5ff03de187c44e87ee853b0e5414e4a4194822d3e79b85ed1e6529065208b4f1dd5270e08d89c2969f3cc45548013168f2d1c78d44e589ca0f025a6c0df0d2a13c432f8304960b1a545824acb88d62b2a5a5cb471e362d260098136968f17bc79943cf87060f3c0b149978d1a265a09ad07b086604d23dac5411389057e571828e807b057c01e45218a42147401e47178d2210a421384c1097218ac38b87b48dcf1b9c01b4b45892a14b25a1c4f101b2127a59fc5f1202d01762ce805c8de316743784b3d9f16015c7b04b3b832a029a59cc04f1a492cde2e9812e95a72b4c0ab44e589ba1392597c5ab0eb92c9e02b9058961711e4334419b80aa402a088c19b0221236e46d902695ff0d3c12448fd8f6223f43eb473f92162b2a205c73f081629421e8c3d1087e2c2a550caa115fd2c8e1a78b2306252c4e1aa866c910703744418afe929b13044a68177074d2c0625e8b2716022b1c5898080960312f45804b278aae2c0618b8b010f752c361f083a68ea711043a94b0b8802177c1e04afb890e02a2203c55715fe0ffc3f6840695d71a5406f84a895cb147428b818295b3046400f44c98b82170c26449a38a7e29421dec4bd15da268c5358509077906c60d881169577178456c8abb0d652b7e2be8583093d282618b81830a9a2822566c275090201bc01480d2958f12e42b64abb866a1d0a55cc4c10d0e12724c9c6070d1a264c3214aa18bca128a1fec51515d5083e10784e909ba27e421f83b915da0e9a107c4e909ba27e410785df11ce13a426e89f9071b) (ReplayFast.packedGroup 6 0x56e20385570952056c25184e907ee08b43bb46558bee19525f8c3d90ad92dc60278b7097df01347784bed80a63b9a5f5c0531de92fa60278f6697cf224c30f4be5809e01347834be3931637c25e7c993178a264c4b447e5810601fc23e87e49743014c0268e0a9627264c5d08b12978b20a47b54ba1809e2f7a589ce130bde386a4c5c04f1eb518e606f86950526262c31c8b12968b2d141a682db06f20c4a40cc0df0d2a20625a2c28f04220ab41b88312965b17b47da4acb862e2b2c0c147458e8a1c7a582cf1308bf17b47874337866e33ca158c2b108bd2c0667e85ed19fd2bc65b68f7495df037c34a8a01054e058c1a68aee93272c044c98af11603170c58047fb8ff638542f68e168ff717bc3fd4af180a22c041588af0960301445e24af180ae2e8470649159d1e17cc74247c98f922452577c2db06f21d944b94a0b9d6e17b475d49cf9cbe17b473149159d8a17b476148ef8386273c0e242b18d0e0ac2159c051056519be5b7866e90ef194c027896e90ab215471b46538bee17c432942b18bfa0ac2329c04f1fd90bf617e833487a717bc83642fd85fa06241ea865314410ac614b83d30561205657888148b8721dc446441b8b96170c26e88ee81630bf4058888d0cf6282a19ac915066a106c7b743358be617dc7cd4281857a0b1c0688037066a0a02576c04b00a2015c68f4a8780a2015c70442b1856225c2535c2bd058e212c19d803705460a42516c52502211e860078018820b04143d049e5809a180a4c9c5fd0e9522760c7889c91571a844c940e58bf60392393c6830e4d21de10788aa8b0f17042c346c18d1e1b02373c60b10ed16fe17786e68a1b004458042c5858a16fa263c269098d0c6e303831a86f70dec28644438d1e110a207c40f13c919462f286508c33170430c476381ae2f3a1dec16907791c660f9876288171c6420542fd8bfa0bf207cc41701f1282e25c8aec81a3441406840738b1201ca0d1c5c303450fc606f83f0850b167414249018d1a240207bc0db01ed0d96008836492cb01544b247e38bfe1f8a245c609091515ee2bd8b448d5f0ba435748838aae220a3a5c3950e951f361ca87cc89bf1a3426f40eb892a03aa1e8c41707a11e4e1348792864f11ec193424f836a093a4b8c0dd1459239e343894d0e2a130e26e84c291571a7c2fe88e688bf17f422f47b7965a1c82355c5fd05fa289c4b383810df909960b4869f0bfa1aac17e82970d0e0994516477f91563ee2334c8091f4519764b88f468cab17c481f46259fe217b47f644118bde3812191c5f70be23ed211dc5fd01be2c14208899715d61a5411d8a0b0645161e06f85430b0e26c230cc57f0efe26c2191c3230772186432e86248c330ee430586190ca6056a30cc8810cd10c8e30583c1064618640ad865503ad0c8e30587b7064529463168974945b29ac2a18aee917322e46fa4a0b8dfa282c0fa8a8e929b03744a645878b0e2a0a4a6c543138924ee2a18a5088bf223439084c109d228b422f48e78e4213a4543893b08be11e44a682fc905b030c3eb45838d26160a222c44511cd148606b8e9c87b70004290401f8236007a1dfc3db077d162e26b86e321de20b21f1c3e300f91486290858a8d9b17c43664be181b61a425efcbcb1fd11b7602986028233046407e424f849e036c36e4bdd8bea398a261c5fd09d2130a5ecc05712d10d8e1b1858706590e26381821307be0e225eac05716b7200c2a049e780ae17c44f34843809236d2127c24f108617c402b8b5a979f200c38d4b5b827a279e0248bd89087093c4018bcf0e4717c41f5c04b1b1d0bb60c889e6849f2f542fb805716b508d6061800922a620e4176831110d614c41f583e903221de43eb8235049d1c6e188883903222b54199824e8dbb04f4301805500a62e92348c0550c0515060248dae8787014c0238d8a876317f43da83b107850e2622285fd0d220f0c27783890a8227142c286dd1086220236ec71b0dba1c8a5edc5f1209d2f664018db097af17c42fb903897ab04f44b4c5f112d12f4e008813685c31a1417041318cfa04c25e8c4d309aa3b1a07fc3e701fd2f3e09e8ba481ff003407f4bcd9fe6200c6ca4bcb8bde400a5e4c5f709392df62fb8d9a8cb30e3c5be45b58c4e1a2c3aa86590b692f1e1c781b8978b015c7068bc38bde38225e0c05716612efe2fa8e0e94ff17c42fa90688e8317c42fa901881ef29fc2ac80f706221c643a04bbd878e03025ddce1d0bda386a5dcc5ef1c192ede2fa85f7205d19fe2fb902c89f317dc67d41af835e12821dec5fd0d22062434f83d50c4e13e426084b905fa0ef433f89670e412ed62fa8ec4976717dc7604bb18bee39725d7c5f51da116d63aa868b0c4e16d4216c42d0e392eb62f790629757189c0704ba98bde3faa259c5fb09652e9e2fb9028974b17c48014ba38be217d48324ba18bda383a5cfc5f10bea38825cec5f704b52e6e2fb8fe8973317dc8114583941e0a422aac5f51c3912762f88d9e883717d481d42e38d221554315800105c610142c1841b093a05dc88f4b978bde3e625cac0491ad92e4e0248d54972317f43684b8f809e374a09ec7c702792e3615b807906c52dfe027825a8cd717dc5ad413d96fe04f4315866b171e2e342018ee6971f2dfc31583770cd604f47738b8d827a19ac4b147bf895e389a335cb7f027a))) (q (q (ReplayFast.packedGroup 6 0xf2c31c469b883a1434843465d90a23b92324cdfd0e9237ea31cc75307fd13ce06f869509e6281c25245c38022012c6c245a180ae3eaa176c3d905d913c60258057195d0836401820c89d3015c7ae44c7882a130e0248d6a893f17dc7ad4455809617dc20dc5ef1add0ec60258d64849700e43eb913d014e06544cc423b80a63d6a01cc24b0071083e2f985f71f1903d61f78690811f17c47a640398072037c480403981ea083c01c82ff011d03d606f84e901ea0e441d8867504760664804423b8762037c07a83910cea08ea1d8c0f515e2216c07a85f715e10c0e15785668477015c0258d9481eb08ec0e383030072037c1c880f50cea1a542fe84e90e2a130c1d8841b0be636d40249006883717cc02b804b1b25101e4b283c3003908ee01c80df072203d433a86950bfa106c27487150bd6130c2e6823b077f0e2402b804b1af10ec606f84bf02290e266bf80491f4d0c0e07a80df072219d427482fd85fa366c0248fe885fb015c203423b915207bc51d8849134a1bf430f823f006e0a8c1814213855e12da0b8c9691ed50416150828e81eb037c34a8039072204140e385fd0e2a130c1d880f508aa09740b883bf066903d605883b101ea13a408285f70c921a5406f85fd0e2a13442e1417f856a12da07ac0390d2a037c2fe8715098613a408281c707220bf40bf80df020a13a417e869501ea17f438a84d101620f7c10981df0476168217ec24f1ed6015c7ab423b856a1b8c20787d30fa21e9c3cd8181012a399a109c05719f505fe22a825d02e20efc17e41718b9a186406f821312ea271425f866b1322185431c817f062609143364105820a05c42fe823b07120efc2f985f71ea50e2627486dc84770414274849f02e31974082c0f5076200e434a80df0bfa1c5426185cd0c3213442748567055e0b1c3e18389047619ac2638171091a04120b8c0df0a860c240b88154898f0d24263840f160613c45da84b717b919ae34a84bf054a1ae2263cff51c963fbc75784b719d50ec601c80df07620cd21c4c5fd0ace0af42df803704722c3a1a4ccd51ee23ddc74984b71c6d084e06f8695168a2062080c239098e2c3a07ac0df007215ac07a84e90e060d2426883890202084c1ef85c30c93015c74b45c38b86178602b8f8a8b8717f41bf80530be6180c1df8fa08aab35dc1bf8d7087bf3dc47bb837f1d25084e6b2804b1eb504061a480df0072084c215838909a20f7c38185f709d204042aa85a180ae3b022aac4f106fe103a278c057206504062fe85f71fde3fd47578749056a247c04a81dd10be18842bb86730c9103d606f856b09d203d42788101009617dc7a6410189d217f47d18f490bea3ee41df86dc81eb0f7c10983490bfa00e457b81f703c6040407a44f19ac617dc6bd449b94d2367a1dec81b1ed50a5e2f78f76811f0ef401c841b0bfa11141ea888d09e20a5c4b8849b011d141e02a8f06852f0a5c278c039083617f422286ab0e4113a601c841b0bfa11344a987db1442084c2f284e914f113be2f78ce689bb222c597913c893f015c7d941f983f2274a246c057087f014c00e440f80ae40b2206cfe9080f012c6c343bf81ba239c01c419980ae01246db41058be617dc7b140f58142010a05bc053016319ac4b74039807202c420683bf0d420ebc2038de5009e2e22058c105081a0efc1078407016202dc6f385f31bbd02de0828407016210341df820f122a13bc05b840d077e1a842668199081e013c77b80f51e2902c605b84ef15de02c2207c04f1e2d103601c83bf041e02dc02680b109de041420640b7816e0efa206caef0ff5044645d8624820b0efc06f86a10162182c575899715ee22a40f78a3b134a29943b9887d0c3d00e61df840f01b213c405885fd020a0dac20689190a0e12342b68111168624b401c81c2881f155c3f6840e880f0efc3508557080e263406e84dd0f7a2b7c24f843f08921a6a26ec3bf01ba2634203855709ba13a4541858900fa10fc23e83c08a3701145bd44ef97220efe58980b100260a72182c22d056317cc2f7905c84cb01146d8422da05617b481741a1a0c217b482f415b80162aa2058c15b034202c40ad89931be20ac42aa40b182b60684132815b132608b4132815b13261af41588305016200440228d6a85630ef4158426582b60684127815b060a0994446867b09ba13a403e893b13c90c162e1815a841f0f4410787fd062d08b634f8f8e83431a842e1415b82b622e45ce815b979e056c5e7822d034202dc3a88ef283432f3c0ad81a0849717f45a641a1979e1a840cc822d09de068412580df07222ddc1df8006849704f435e84cd01ea2fba0d0cbcf027a08b45f441998d2a06644ca8a930aae0c140d040f5856a03c40e380df0d2a08cc3a490a911861f3c268887b062e060c294870b06020a44531824b123603d44de44ef845a21bc5e780df15d61374274851b066a01f42b689c4845b17dc5e78be502b702dc2fe8b4d0d42037c34a8557080e056c4d8831709ba13a4541822d067e16344e387c112221bec147830d05b502de5c885fd01be13bc05b81830a7e22ac57a8ab317e1146e21f83d90eed133644585a10eb911be2ab846e877f000420685df0bc21aec2a4853f000213c4088851b0ada133400a843f077d103600084f1081a246428391450bca11242078557145a15b2254c5f71f65) (ReplayFast.packedGroup 6 0xb9e289852701ce1eb402f8d651eae38d425782e708f1144e2898527827a04fa289c05f01ce0f7c073852701ce14cc3d6804f009234ac6ba8d1b095e134c289890083a71ac40e9455b8322049a299c2cd08e50b9e43887ad075e3d94269848f1046421442e85331bd6064409382e7055e0b147b345278f5a1d42093c10f022e049c013881f09f500b6016810e85cf0b9c2ad8a9087bf1eb440c40e781ce0b5e02f891681cf039c126c05f0161039e02b805f01ce0b5c5f6824d0fa10ed60578a66849b09340298e7f0f7e230216bc0e700be12343e8824d17da0f24029813d1c4e04fc25787ec849b014c66140e780be039c7b58f8719b2013c6f8824d1d2e0f7c460424d80be039c7b58cd907923e1c1268cd907920ed2126c19109a2134c12687871f1e3d3415782d7045e19dc21588fc876b0ed44068827091e0f7e2578e3a849b134426985271f1d039e02f824d01ce1a9a1b6c5fb0d1e0e1c1578a050e7e08441b640e78ade1f1c74984d501ce3d241ef822f1eea3dbc2afce9319aa38dc2fd811b0bda03f47b984ad855e206a073cf771d26135466a83af091614047ba87491c6e0d2408d82af01ce10ac597855f126e12b449981d281cf3a4c66a8e3702363dbc2f68f730d120f140e98293080a24cc07389368adf251436188c1095e2152126c7c700be15bc2dc824d11ce230c2c7880b009e15dc433813f1bf520660248d668adf1f1c02f83af0ebe241c445813f0856113c40c8915055e220466d856f1e9d220648883b70b1e2202488c80d1022209c8649077122124560c88a490f0d24467198f55095e2ac240ccf491eee08bc40c490787260adc02f80149203064405687d704d6092418683551335239e21d886891af013c39648c3809e32fa455c7690b71222e1c982b7032202b43eb806b018a2bfc0a74819903205d47ba488189a6337a40ccf6d09a63dd23e1c07d15ae0e9c129c48104a61f5a1fec3e107f9017e02f88191eb62f843e1417f89b205fa3e1c8190f8503ae07585030b520542433cde9120e37f242fc803050d216e2ff8b0690a318b40e4484989d601f217cc2f9055912d625a813e9033015c02f88191083036c246481b8de61cfa40cc05f0eb91f0e02f8f5b0eeb012c4018d648ebb200c26144e989d23e1a37cc23b00391b060278df08d5b0abc11289dc8c93210402b8b408c13015c7c34521894e421a1a8c5d307ca0c0e37c857885b30b6446b42c589a6025213bc5ed1ea1098e06e85571305059e6ec8dfd0c92059a119cf5f037317b47b1405f875e0d44119805f0d1e182416781c90e0a0b5414486f51279017e02f823306a206e42ff870504c61f443ae9087094e2af41e3801117d616cc13b84d30e92059c356887084ef148443842638bfe1c143e886fb0eba2fac269874902ce2e2a0dcc05f04660d447728f651eba134c2ff87050d81017e1198351071e0ebc06d87c703721a3c167826300be0b1446b8140837308cc1c780db037209341a8827706063e5474d801b0aa90c0e13b8233071e036c0dc87c7049a0d441818f971d3e196400dcabd210e0f1c00d430381b62a0413b877506a208cc13b8b9501b60e3c0dc824d0f86134c2ff87fd009235bc18185ed0d1235ca181ccab060612da3fec0491a811f0e0248d74849b17fc06d82c3059a28743cd81db13da299412682ad061a0a2a3cdc0db0ebf0b0c1668191152e1e1a13bc3af04661f1c1c780db03720d447b08e351eca3d747b38cd30e92134c7af85ed1ec61a2450e85011d2212dc08d82af051e0a4c499830d0ebe24da119c35104661e6c2fd8705027e09dc3a88abd210e0f1c25387d10b661cde0298e7e84ef03fc09f8ee51eba09dc7b38e9119a614ec01087368f370d44119879b0f862af484383c7094e1fb63e887850e151f460298eec8f870d4411987510f373b947b28f5d027a134c360cf670642208c8428047148635941e38abc84670d4406d87c7046609dc540855501fe1b040248d628d831b043bac0491a5503fe2fd800d07ce0c9407f858d0dea2362360c22f027e1a3c2fd8b95009232ac6b78d410236135407e85ed055e35cc14986f306a509de09f85fb0d1e38d47af8f5d1d2213542f68f630de6041407f873f04ee334c15783c703021dd429a413f8bf61b0408f82290dee1bcc09f423381b62a041198f610aab01246b8423386a2036c3e3879b0466155432cc0491aed15563e3865900921552365c4d906fd15566b18d6d1a82134c2aa4659809e1d2402486591ac635b468d84d30d961ef66b786d98bda35ca119c7c701b63d1c7af8e351ece3d743a484d30bda3d8c1198deb01c6334c365817f1d211b2e09282af0d962194433880f21921b641db412583221a2406d81250f0e043c1508a94846710ec11981748f373d943b9c049100635d238ac04f1bf50d461d783510d361c523aec0531de11c5638a875180a62e2a396c0491a351c566b28479808e3b921a8c69b01be11bc2ab86bb13620c5c4c187c1097a0f2c184817907fe05442d2846102ee0d4423c84f3110114ce21d85328e17014c77947038e92059a2c3c0df131a155c35d869b160e26c418b87c10b0e0f2c184817907fe169454146fb8e5a3bca082c2c10209139e8a984b5055e3a5c26a83868717036c08f82d103220e2c27346e3954a1f5a35dc55713620c5c28a84bd0d3f)) (q (ReplayFast.packedGroup 6 0x3a444438f65009635942b5801119a63d5c25783f30be620847b1879d0c6a0eac35440979ece14dc71a83ef01b6025c7b287751eae0fcc412887b029a08aa0b3c0570249053618081910ef2053c142843c824b0dc41c8814900b2049471a8f671e8e3d6c22681671d2205347b286070fb60f0412580b0829b113426b82b5096e2562092c3710722052406d8059034604941118607029a38ec7a6822f009235ac2b5801119b23dac08d824d09a218ec107424d8be603f42568f8c829b0784347860701e20e440a480db089a1f6c1e08517049621bc1178049049a106c00a85c9067e031c56b83ff0152064c0a6814506ce0212126c3910292113430387db0782092c26880db1ede359c3d6855e84970f441d0870d09c5088e11182310ee619ba118c4d706fd088e7a68ab510dd04961b880db024a025c111412580b20dc40928f8f02ce3a72092c0db024a088e5bb88030ff904961b880590346088c0b38e3b1e9a3dac11784af046204941de42318e920e44135842b0c9e21348578aac824b38ec7b584af024a0abc1b581cf03661f4c268883682cf11340b3422386e2016406d8391178e200c111816706d9088e226875c83473e447cf80491aee022414b416781b6222c480405980b20acc02c83ef02ce1a42048c3070121059e02c83710c16036c245802d00ae3d9c7488f650a6e135c24984cf10462094157885d10f6159c36387090d121a647b1406b8c16088c1438998805b0e440a480db0ebe0b340c8802d151d016602c806b02ce27946f8416780d601641b881a302ce05a416b4167804a035c5f686e702cd068e03580590cba0dc402c81a3091601ac0b38371091608c20b3c089171e1bec26b804f02cd01ae02c8be3049601ac058424b81b60dc40d1848b00d608c644d848b0e2a0dc41188689009e2052118c60b16ee135c2b382af0ed20d220d1c60b059a29d455f847113ae0a2a035c1a306e101661b8806b0462009402c8f911eb6180c4db87ff1ed60c1c37380911f1d016606b860b0fb611341268999049616a402c82d6849b11343bb860b0c5e17943ed82cf11fe2a3c3ca861b20e9092e30587db09a2113401289990b5201641268f7680b311341be808900b108c637c81018916182c438862f0fb611342f287770ace145c166823109fe0404481859d068a0ffa035c02b1f2238ec7ad80db09163e3c305806b1ed60ef425786890ace0abc1668e9709ae272404ac657012901ae06d875c8057036c24583910292182c31787db089a17943bb824b0ace145c01582cd09fe15440ca828700d605421b8c05f16ea017c1b8463381b621c21b8cf5906e2036c304c0531dd116e61a5862b08060b8a2c7d1252239163602b8bc4801b0034472423b8c06015411d458180ae3de22b9c6651dd1108e211889f034e1d0a21ec5810ab90f5e02b8f5886fb0f5c21e88fb07a20df22b7cdeb008a02246b245458112235a1a3c3d1068e1c820d1c3d107aa05a44468721144e11242b781a309fe01f44fc81f30a8a0e9c4e68a828adf0f441a3ca61068e0dac355426b81aa0adc3d887d704d6009c59a824886fb177c1be45338dc61ec21b8c803170d0afe1b882be8a4f1304273c983034e28dc44f441988322b221d2c68d002203743fa84b9074a2c642a68a5d0843108447c43a589d60ff41d244c78f4a060225ac4e10f8512961f086f0857f0e0415f81d288f3237c02c439b8bf618821b6c7b10fae0a1c55285cd0aba0cb2173c0551eb5017e033805f05ce18cc058805301ba258a173c0670e26017c03382d701b62fb216bcf57004a3d72126cf750e063b9a033c05f00ce245a073c395000e039c1b64067849a015c0334119854a2b52033c1191052019c3b4811880f326c44f1831680cf017c033811905ae0b9c2ab8317136214541cd8557062e26c428a8695075e1af44f883df01d60ffc03c887087bf155c25184a50a2a140c2d28928873719bc5158335070f155c4c6894d0de61d4c03e83ff08fa163216bc38705ae019c1ca84c686c70e541b184a2870f0b5c3d688d705ae1eb4033875106db0e542ab819115220d8c55042d7823220a408c806700be1da41ca909105ae039c173c05312c50b5e1ca8015212109662ff86d081cf0e542ab80e711c10466033805f1ed604641ca84b51ed63a4c1a582591eee3d243658053045e3dd477385571ede26c418b8a2b09a214540248d6706da0cfc1e383ff0eda261a12cce9308123dd426c84091eea014c773898d15ee0abc1a4423594560cfa08cc05f00ce0e5402980490b723b9c6b381910aae0544073cb8d02de220c1ff84e10ea5019e16b805f0d4e0b9c073805f049a015c1ef853308f201242938049009e13542f98f4d1f1a35ac2468df1045e0e1c7c786f30232454c273883905960f1c152823514da019a08cc00912be0db439f83c7055e046412c4387845e135415a82f107360e1a20dc415083511e602484788a67012402785271be235ac061847303c600242b945278f5a106a1efc3df0a27015c7b544b5882a206223cce970f5a3502173c2e71eba18241738f5d01ce1eb45ca42e785ce144c293805f1eae38d42578479096a3d92293c0551dc911e626984788a27015c1734479891e25e441142e781ce017c1738f6b1eb611e425a86dc88f3123471d8f8f09a612bc031842b087601246f8882d1ad5) (q (ReplayFast.packedGroup 6 0x12c6c885f710063fba105c5f71fea012c4018d9683b7055426a90052012402c7278cef0e9212dc08d82af0bfe169c0ed8567126e08fc4c741559d663af475f84331d710216042824303c604b407a815517aa075a0f8c0570a810556042812d01ea015c4f389b3058e1d7c1578bb3050a088402485f11b61021604280f5025a015c0aa41d796c60656142809c82ab01246d78803174d051e3af82cd0ab605244af85e910ea051a042c12d01ea122c1268501049a02145e381f708e60af4109408580ae021204ec2ab03e221d2042c24d050a17fc10581d7047e2ecc0248223055e159c0ec85e903ea001c01b8015061205b41458155029e0cc40ca809d010a15f42ae422389aa169c5be822103a624842fa8a6e84430af419d8223006d075e24585ff13ba075c4d082af06760b1c01185bf04422ebc111c16d02aa053c294817b0345082e142838f10060aac105422182ce2ebc26a8199009236cc65a84b71a65084e106805700922df2106c0c3001214c2105c04913a900ee06180090075059e0248db8825b03d4274805f01ea04b47b38f5b0a6e38d44d982af0486078c669814d0f363a420a6c4d5129d04b602f80f513660b1c302824313420a14011833510060492093cd8f008e3c3a07ac48b10e2092c07a8371024e044e2f88ffb00a63caa07ac12710e2092c02f80f50a02044c57e8393024e03d42808113025a1054438824b0726017c1098bd6825b21c4125822b00bd044e438824b0bfe200c0718113043a0832089c0e3100621c412585ff0b4e017c10e812d0be208740b384d3029a2a7c3818112829b3a2c4b68e2f0446333a089cedb1a1e39e46e3811b0416244a07ac5ff024e21c412582c301ea0b3450e84730ace044c00a85e5083215e4309814c81eb0b0c14285ff024e200c07182cd13ba159c11f85e5006e03d422780a30441059e7a280532035049e438824b02ce0dc41c98285024e26bc155c5ff12ea07c41e2412790e2092c0b383711446122c0b385ff024e2f1c2d3880310e2092c1b88501043a28bc5c185f1209e340473484d7044507c616382bd0045049e2458871059a0644093875e835313640d4812082cf122c126850110e2092c02f816703e22bf2142c5ff0fe5008e19d8022830327cc0c041f189160934280816710e2092c02f8bd709160934280816710e2092c02f839303e21054109c5ff091617c42fb866f066a33f472f903f1d86134c4ba8213078907c62ff8871002a078c23981f1047e0af419d8023066909ae5f3862082cf09342ff88710496017c2458803178e08740b3820d025b17fc09642238236244a096c5f114fe39d48358dc11daa34241a884d3165604b20b3c803043a2f1c12685ff10e2092c2458167041b017c2f88ba31da6403473990671a0e0d4426c820d025b046c096891282cf200c438824b00be17c40b38e53009234da0b3c5f10bea2f1c401824d0bfe0e4c0b382ab0aa214a42f885ff091617941fc8567055e0a142f8826b04460f841d384a709221ecc41184d50f4621740c082c51a19059e2f885f5100617fc1c98167055728444ba8a29052f01246e141678be22f1c401824d0bfe122c43885e50ace0abc0b3844f08820fdc1118285a03a33cc75b82972035088e2f885f504d60a141118d0b20da0a5e26a84b6850b13141d383c70f66135429a8049101a131c65c426b8092371a0b3c5ff04960ffc1d0816714b628c2126c2cd08e61d7a125c60508a2090c0b38a728477174c1f480c908ca010a115c5f1016217dc0248d9e844717d42f88ed6841f174c37a81e187ca15e20e7c8890c4103d620284010afa15842d180f4836306c452b8a590c8218da0d8c2250c6e191c3228ace83570aac35c41a389aa267a0b3c0a9159a075a0afc157035605420a6c76b07d903d62e2844f154d025e2e085cb09f606c202cc63f00be016401c809701ee15ca04bc059007218fc02f894b00b200e431f805f1eb2182431f805f00b200e47ac809700ae03d20a0c88f039d03d602c80390c7e017c7a5822f1c721a5406f83951ef2039c2ab898d1d2a0c5c4d884d10a2a01246b4841519ae046c07e82af056a0e0c14982111f0628ac1a9838716a9025e31f805f00b200e47ac8f850b0218fc02f8059007210247c18a7b1c721a5406f858701ce155c4c68e9507be0c5c57b800909a20abc25b8cd680b301644b780970b1a016602c809701ea2ccc6f540f580b2025c02b86c080b318fc1b880f505ea18fc1b880f500b205343498607088a0f5444680c102d2289c37b86d502820a3a07ac63f06e217f431f837101ea18fc02c80970ec608ea0a6c0970c7e016434983710c16057c373814d0c160f54508888d0e4227f42d287b71589053631f805906e2182c0af80f4824b015c26140f5888a0f5444685790a3227f204bc63f027a016204ac4d7012a0c8202cc0590d4e016404b88731dd9025e02c8f5d01b6200c5ca405980b20acc04b80b1012e3d6c02c856f06e1025e02c88ab00b21b042a2837080b3025c07a809700b20dc40928f5b156a25ba092c371029a068c0788125041e181c0f0844502ce1b72107c20f04621c2a107cf551dc6024629d8090829b05340d1c05309e9059e226837d011227fa0a6c73706e2014c1a38602824b3e440448658812f0dc402c839101b6052409281671c6a3d9c7a38537012e) (ReplayFast.packedGroup 6 0x8e03b85f703b201ac011860b106a07d47f68057205507d62f8807683b301ac0b4806b0dce008c03586db0c16111414283d5111a1c845138967093221fa03bc02300d6182c41a86db00b22cf2035c07700461a4c035820b201a2eac5d4406b80ee01aa089ca15051901de011821300ee0014423407780ee044c5c08213004a01dc089802303b2001434985ff0bd62f6c16a81f511b5076603b821301ae044c01185ff0e0a088426b81d913d1088602b8ec8842701dc0118113050a12644f44077804601dc0028847004601dc105811301621a4c2ff82b904260b540fa421396ba134c0ec87408417008c03b85ff0e0a21020fac2cf0bfe035c000820f127a23644fd81a50b21076614285ff0d26084c11f86b103ea076415782bd041507d634981d103ea26ac14642138d26277417282af058e09fc105c0370e7623b435c86eb094e22c436440778046082c03b869317560cd2105c20b0226008c03b87408417044c011820b03ae18ac24586930bfe0a141408566841701dc01141138046044c105800500b2211c7bf420b9eb2160404283708227008c02f86050226017c058838f0e55044e011805f0c0a1a4c31382b90226017c04286488227017c30286930c4e0ae403bc285093101ae0358b6100ee044a0edc8950e81075e2fa85f100ae41720a6c5f1028f17d414b413597023d62090c5f1203101de01188951745008e03b814d026a1b6c0a388cb029a01dc01180db03ae17bc09041d780a63c720a6c02302d204d20a3c0591f2904d603b8147026a21040114147804601dc04a806b16c2014c011807701b60254330806a8243014c79d411380ae1fa2062c5f1009236ea05bc0591ee101de01180b700ee00940628147016103160128bed05ad02de06d802280ef01dc0b4802280ef008c06d80770c06015401180db00ee02dc2468ff6816f02dc03b8be1004502de03b80b70046036c00e853b018a12345d240c58046036c03b801d01ae0dc412189b3055e0b1c06240b7804601dc5f080db091a402a03bc023012a0dc403b80db016e23aa07ac0db149501de03b8023012a0dc406d811280ef008c04a80f506e2036c06b814d0806421c55e85df0bca129c1e381d700ee065433c8823210a014c75c812116b906562d98e8c80ef129c2d986cd00ee14ec18388c912f505361b880db029a2da44b0414d80a6036c51c40f5804602541b8814d0046025407a819506e1075e16782890c3607620cacabd078e421c25380d7032903d6011809506e203d40b341d380ee421a0d1c52b221906562d985f11db505ee26984d51a99059e2f8901c8297012424e41238be2352a085c5f11b8104060248da681eb01242f88dc6812b090c30289b30166114431480ad02961fe40854085849621c2035c05f1ef500b62cf8286805723fc14282eb034e00da011c085004600ac58d80850c161b6c24584dd0056008c0168f5d202a403c80990010e9201ac30181230a7a02543f18eb519e2169c08d8938812b182c53a82cd05a608e40e9871680d700ac800804b01ea3632016c0850db6008c016802b164d00b6042802b00460164246805700562d6c0eb4023810a00ac01186030c161b6c080848d00aa122c8029009201617d480386890ace0abc16680951d65008e042802b0916040436d860b005a008c0358e591c9e395472d8e2309ae133c15785f50ace1a2472b406b805605ea011c085005a040436d802300d6082c0ed81670bee17d40ca8ff082cf122c30583971006068c0b3804b1b21068e0258bcc82cf135c26785f5055e012c50b8d9280d700b4305848b09ba00ac75990052012402c26b85f70e923fa44018bc700d6169c6778453023612dc49b82af077213fc47985cb1516028c2ae87c48047021408086db00ae1f8c01581a302ce008c27c8221042619fa110c02b09160a1404e8b1e8427182c26b84b7055e285c5db40238056068c0b3860b1006008c245860b009206646d984d7096e0abc2b3868913a9008e2fa80231a09068e016860b0bea3b44011c6890ace0af4163802282cf17dc819880302cd05ee0bd8057176105ee401815580ae012469941478be2014c78f4101810a1b6c02c8f610bc200ae015810081eb200c0eb4085828e021407a8ff71eb217dc7f3880311d105362f89050828f03d4042858100ae17dc8118803025b01246d4408589160214096813596c23d72042c08501ea04b409a8603028e01542fb81031fd1051e07a8085025a180c02a90092016007467784d30642208c1e19085100610c47f44135825a03d404282e71dc904b607a80850919031671d8e97029a33640238b151ad502162458085018a2f1c09680f5028e075c5e385c702aa2e6c10588e3042503162458135108a07744d982af010a04b407a875f018a40048098e5119e23ad426c878900960f246c688031fd503164d982c7055e181412189a1108a088c115824d0a6e068c0bd80ad014a269c0628220849b135416382af1cb633e44978023204108ae26a82c7055e393c677892f200e008e1428022844726cc163875f0c0a090c4d08eb31d7a3afc22e85f50bee10ac75d8eaf10be02a40118a2504f104d62458134842717dc7f741db809617dc6a188031d5d04d6042812d01ea1d7c28081db2002404c8078e51202a33c475a84d90e9212dc356813483b705540ed820b11c6))))) (q (q (q (ReplayFast.packedGroup 6 0x101a0acc0530be613fa034c09500720ed429e8d531e123c1c66387df0792025406f869514020a9c0b982af02c60d34189832b065e05640d586b503ba129c30d81cd0efa1f4c057880500d20e7229ec3b5012a00e429e80471b1114f61da809501be1a541ca81c70a7a15142a883c9080e01340238d9314020a9c1578163069a0c4c195832f02b206ac0ee84bf09761df41598753015e2c8c0544551812a011c6574545812a011c6c3453d8be60ed404a84c6876b025401c85d70a7a025402985f30a8a0f2406f81c70aa218fc117804f0092357c68c8a01054e0abc0b190770cee0d341898b230fa610ac195815901521e341da4551812a01242038d5f051635722a2c095009232a229ec05309ff02545c94321948a3c4a04ac3210a7a003c1e7829f0546063421084fb01290c86007853d064213fc55485418d4617b43528f128a7b13fc0078aa9022113fe00780df10e213fa298c34f09e9073e2ef81ce8643003c06f869506421fd2295c0df0d2a148e16584f088d711ac01c870f1595146e818902d0d9640ca235c9b108d601e227fc00f09fe2aa402b83048a1b00e44f744ff801e0f3c14f82a3031a108404a848d09f7265406f830d0a9a055a27cc67b137113d601b821503f10dae02b836a89e30c3414944c7898e361a13cc2791d5d13a605281910a61138e2788cee89bb012465844d780a61e02267c5ed1cd9132e02480571b6a0df62f6837c8637113418d887081ab035443844278d0a130447289df223e0364171825f08fa243c21387391572172c35986f30a05131e0238f06898701240298d54851718a414540e58d061bcc2fd84c30b96174c18185170852039432183fe8987112c0dd8064895b01246cc449d80262392248c001069511ce024895a88e3012465b44658092014c69444538092014c6ac444f80ae01246cd444980ae210a222d0450bda40fa220c4830c3d10f6137862b072617ac10f893f107e23b4367871c88371d6420d4433927e231a218c0451c1110b65e8849284f3009475a424d84f2093220dc42d0e49065e1228197014910661f48924880b0fa481343d38be60f4a201c04f0ff510063aa868b0c4e283c2da81c487ef249481343e98be617b481243e591763fc21e8c61f1246188a1e2c13706cb0d947fd43c38bda411a1dec62b13950ee66c985ed1b1d0ec682d85ed20ad0eae80f85ed20350e8680385ed20050dae1b59046870f3cbc2f68f2a85e33b34178905486ff0a3c4e8829086fb012402b8db086ef0144706436d80ae1f9a126caed049a382a020c20100810dae2f6904886cb17b47fe40e18c5203821b1c5ed1da10b9606d82e4841f17ec10743038ba60c0a04ac01101290d4e06a836286930e3c19640e58d060392169c03913f9013602682d284a7174c1294347973e257203cc03900f10d1639e866a867f2f5c48b4321883a143218dc3d106350c1e01c89f084f3013c13c40e781aa039a082c68302090136026851a85eb01545d042eb8b9a1862039c48100e50b5602f8f7e847f3d3c011c02300c503e607c823f1bd50a2e34382d4847f03e411f8df305161a1c01c8def00be0e5402b8df1056718a485e423f81f222e407c823f1bde017c6f5828b056637c431480bb1bf6134c484872c851703e44ae423f81f237ac1d7805916e608fa07cc0f912920a2c07c805100b22dc47c5428b8d420a2a172c3110b050b661c982d78c52096e2fc897481f3014407c413b89a20c7a07cc8771316096c02f40bf872a18a434690ec80bb0e5434384c1017e17ac07c89a30ada2aec291805d02750b561ca90bc856f18a4237425b84b60ada169ca471bb90ae628182978ba62b9446641f389960c5a031c2b900c60a5c15c806310d20ae40318ded03e6017c6f5862906ee235a15cc87705720b4c031828a85a707cc031825b00bd0ae603182b7809e2542144c4d50641099606e887083b72044415886c80c7076c0318bc083b7018c15c828903b617c42fb8e1b04c638520edc063051207cc0ed85f10bee38542f88e1b0be2387c1c780491a4a2af48438011078e129c15b85b31bad076e598806380a2013c15c8063051217c42fb8fed04c603744018264834f1bcc34386b3034e1d92031c04f00a217c480680b10be2018c801862906ee01146c740638572076c2f881f32006405c03184d309aa406c16c8eb680c710ec0318045094e421c6c741db8be2076c80142b9973e013c3a0428985720a2415c8053166104761c9860502390b0e30286290f990ae6026804f12c10aae2ef8364851317c46f141f383e60a241458297847e37aa145c05113150a260f9828900b22dc2144c05916e5096e314837683e707cc12d8a4085031304843425b83e617c40278ffa849710742ab888314aa2a643dd41f383e6092c12d827917a617dc54e427980ae204a12dc1f3049609e42fb808904b509e60248b508497013c0f9c24b03e617dc7048e0b026e004457641f38bee096c350860b00720f441ea888d068e15e428c89fd03e62efa125c0b1049604dc0088051049b01146c5424b8c1600e435083d107aa223439083470af2112428c84ff03e61d0211fc0571be108ae3918ba4844717d42f88dc2844317bc6e3421380ae0ec2105c3950d0e43e20fac6050e95025618a8a5c810b025404241d981ce0f7a03bc05311d501ae1fc8b0d0ad9) (ReplayFast.packedGroup 6 0x1f4c8578049091e355c26a8d3e82b300940ac436b87921e121b2c7dd12390cde1f985dd085a409a0acc04911a9045608a815882e71fac4e741598092126c0b98158822b007408a82098092014c1dc41ab87f21fdc2c783a8808300740208689054e06ac0078871149e07140ae80d7042e08b410482ef8bfa1c9c30d82d28413082415ac2a7110908b62e5851f0e8622fa104c069001e293c1538689038a05740ee8b0910e21c9c30d8abd040f014c78e8f29199a16ec56e8f3e835701a4116801d00821a240d582b108a6000450082a713760d3418082af0d120ad411790770f9e1f841048206856b01a45d642b187260aca116c04100d206ac00980491b3906ae0348b0908a50106020801d001e18cc034805309c904560098632808301a402080491b7d0106024806906c9007602081151796007408a81ab0082009400c800f0bde0faa0d5c04100d223dc08a401d80820074088411580d2010400e8feb1fd20444153840d001e00645278b090b320774783858b0e4e3fca020c01d00d208b402b82b5008239ac0128019001e0552020c01d045a015c15a8041001e00640128336808300741168057056a0a9c3448041004a12bc00c8a0113760d3408a89a905de06ac2464115809208b4153801d00ae0ad401289bb14020d34195831300d2071c12681151a8e06444008497014904560128019001632d450082a713760d3407888c1022a36a42fe82b0866f0f2c00c42b58092366c0078b09087d0ac6545844b08bd082610489a905de06aa116c0570562007402b822c8343036c20a412d853e07fc0e1401d80d2004c00e812d0342006452782a703ba076c7fc8ff70cc61cbc2c587271ffd076e009816900310686096801d00260f12096c01307862d2400e836a8097015c096404180d207c200ec01303420e6c0208019149e2c2406b804b20160074759828900420804677404b8026293c15381dd0032035c58481db00961c9c3c187330b1639620edc0131121012e0ee80130e4e01546638e8316b23c52020c1a1009601a487b81db00822c5a0edc013071e42441cd81a100960cdc50580130a820ad40ed83aa87370684009806920020e6c00c83b180aa1b5a1cdc1a106c701a44f541a180260f0c1d8804b00ae0e6c009838f2122123458b83f706c6036c00981a1056a41840edc1db0f52270a15ac0db00261a3c22181bb053e148c0c641a189aa004c1d1892f052a0ad422181a086c70d8c76743f79a0a17b468143e99cfa17b473c43e59dc217b476d43df9a2a17b468743cb80a6173a1d8c01307620f0e584848c876301a402b83b08097004c0258b09080d012e265804a874712c41d185b0877313fc6af439b899e39c21b2c5ed1b750ba6419883f1369099600988ef066602520a8c4c904be447204ac9f714264472034c09500d2054418885590f8107ce0d589a882a305440ad82e882a31a5406f815103e600e403481bb0eca0d9445f826486cb054401c81f313b2054401c81f300d2025406f869506ca0e6c027894287370d4c0c8857b035d0df656a819115cd0d9634a8069037602544fb80df0eca071c1748a01054e231c1b4845e85d300e40a881f304cb0fa401c83f683e701a4009826500262aa40a8803906ca004c554809502a200e422480570785054603480df0d2a054400987f5097a07cc2ab83cb062e0ea40bb83fe83e707cc0a88013012a2aa4025c3b900960e820f9c15100262aa404a8449012a0df20a8c69500d206ec04a80df007214f423d8557062e26c4579876513ee05440f983df05d20e6c1f241f38aae26c418b846f0c52037c34a803901ce043450081f308ce11b423083fe85d31a5403481bb01be1d942ab831705d20e6e50082a70daa1ad2174c0690aae037c34a809513621f0418684a7062e1454268846f0c52263401c81f308ce11b41ff842b076e18cc403880b00161e742bb83ed001601a417489ad0d2a06ac2bc839b030a19cc1c18545052a344473d86a91db911ee29e847b0a9a0f9434a8069037602544a6817915520da406f8551057e06ac4d4912d092e215c12645518d2a01a40dd8095129a05e41b480df14020a9c0e3845e8a9b14f423d806907ca0a9c2ad447b8abe15442b08069054e058c18686950376025455480df0072071c2b58567057e0d4c0c88037035615341ce89a908b211ec89680a48ad702541264567854e058c18680df14021a540dd845e8ac3154404a80690abe0a9c0b1830d02b6037c5008aa90d2a06ec01c83950bf21d944b988bf006e06ac25d867d1352188489683ed0b8a11dc495866c8abf154415380690ab71a540dd80df0eca231a2a8c0950a7a11222a2c22f0c9914f634b8111009202540b9445f8b7e0b6c0df8381043d06ee151896a835706ec0fd896b006d05ce34b85f3093501a60d5806900262aa404a845f02e63c4a22fc1ab012a13fc024845e89ff17b46ad41ab835601a40098aa9012a011c0298d928643012469e41ab8bda0254023897682b317bc6e1406980d2056c0ac8321012a0564034815b03560ed60238d92835717cc04a84c702b301a40ad809500a605640b9c0491abd01a604a806903560ed478385f302e63c4a1dac1ab00d202541da804702e6364a1dac1ab012a17cc26341ab80a601a40ac804903550e760fd89a9092e44b405441ab812a357c0b9caa90922)) (q (ReplayFast.packedGroup 6 0x71c00e8003030e01040348061054e20ec3498013169220cc4da8019025a07740bf8215061e0a6415781cd0fa6203c857802f011240244368ff68113203c02a87351e121f2c78a402fa002403c8098ff9143616f2001c0410222071c00e8041011201a42a08013025a000c34981bb005e065407285df026200da044c08900820442044c01d000601040348013041e022446c83d50742004c1c79091002604b4001820f02b22592020c04102ca0072020c48d003a025402080010026003c0a8871b0805054600e81c7091a214c8a9883906222b4c14f835705b5010604a801d000604b402080d701ca214c01b81310bbe0654246404180ae0c140e3801d012a01a4246802f825a000c34981bb22a60c440ca82db06ae177c020826502a200bc0a9404186e6454c1ab80db025a1a4c1b4815f02de154c020415982b20b2c0c68215054620ca04ac095091905663498159061605820acc5fb0d26063418787570dd2144449a8744812b015c04a80130609025600e800300ae01a41828089a2a60b0406d81db0d2606ec01b81fb0382085418885fb012a05440c5802f8a8e0102001c3750112000c0ac81b3025a00bc478416590761232030c2a7118e1d342a785fb02b2059439d85710e221b7c030852d006e07ec4da41878bf206aa020c04100fa061c0f0413183f60704139826a81131a4c1ba8003000a04b44298131011200da098c5f903f6159433e88930c4100be200830f005e0854098821883b70c3c1659102836717ec34983750c4e1d54001800502b2283c0968853061e09f401b82df0dc207ec33e85190c4244ec33341ab8d26189c3a788a300310656349915306222a24172417f94fa20fc1b785af05190226187808882cb1a4c18782cb0519056600180050885039618782c9105d0226313841a810f07fc0df40418ba60f8446c401d810e0ad404382a70d12010400e8069011203940078871149e071406b81dd042e0574116872705de186c55e8279020200947289015201e33c4809817f1ff104067f58e4b19d62d647f940e5810e0a9c0208069038e0404072816502b2079c5a98087004a280415389bb069a1a24020801d0726071c2f78d8f008e01147878e0d03761134176845e82cb039402081c7010e0404153801d00d2361c7f38b53086217f422687db14420f6426382870a662662072c041038e021c0808089003a01a41d7815902ca03940b9c8c5095e17bc679836b203505960348041010e0a9c0e3810102b20ebc044801d1c963fd47f78ceb01ca3fcc269817f0b323abc50089bb055e0c04162814111922194112853b101e3c1c1db842b0f622d2a072c2a701c905660e3808702020104095c06912090396072872682030a9c34489b505d220cc21981ff053229f41b785ae8113007416c8087808204440208089003a003c8438abd078e129c043839321220f142d98a0a8113010408880410112036c09385ed1b26011c3984089803a004c438408786c6010600e80870d120a9c080800f038a0574527804100322c2409580890c362af40b2412b856a021a044c00f03ba0094393861b157a014c2cb8cc916b23c92043c01d00820404043812b0112040408ac00f222d0226080801d0082021c095801d02020e4c20a801d0082040404481150fd6040400e80410112045404389ce822b021c08a812b81b6028208ac08707260454257800f1556106446090910f9104560438445001e0e4c580812d212204ac20287c90236003c09680690682135408a9041045e014c11880fd06ca410c157868f03760a4c1868aa2822b135408d84b1074624bc4988295055e281428040a180a60d92044c01d008204040438173010e286404484af15560f4c1b584188113021c50c800f025a01a41a08393009e2c043fd9091016604ac28087c90a520cdc41187a3080a046c26a89c3126212c48214087811210740078069210e2af428e89cd010e085c1dd81ab0f7610ac1d691250b0a17342f283c70992129c4ed82ab0726118406190910142027c27e88030c6604b40c6811507d210ac1e381b3045e05643278747032a070c287861b0602190c14683e507be0bc415784d50301056602981588367414c8378d131dbe00842d8411580a6045411781590c9e1d1c0ca850f0e0e29320cac28304fe0d820acc84d101e0ecc1c34115832a3cb2080c1db022a04040248220822b010400e81b303b604540ac80010562087a176c2ed14410ac61538a01055e01a402485fd0d42013c2f78d251b8211343ed822f144213441ee81410896371210fc0490002280415389bb069a1a8434481c700a6013c6aa8d21037611341ce8a210d7e2c920d9c1b3064206cc0ed811500820074034816505b2039410f80491a61087e0008a01055e012469c821f1a75059600c8b09004a05920d9c1db022a1a24020801d072601a40d983390002002c15880e514020abc024804f1b4e05ec6d6433983b601040ac81148367076c08a8041003a01a40ac800100160b64072804f14020abc1c9804904de17bc6d5817b895e014c19c90770fa642bc1f9848f156214a4268817b1a4e358419685cb03650ce665d836b1b9109be6cc8da11b4a087e11784d30281039600580e482b3056400c41db822a0a9c020801303b620cc4da80191612077413780d7043e0ce4174860d117e0abc2538053039a) (ReplayFast.packedGroup 6 0x93c5ec8393003e2bf40338027082a01b42f88bd7045e014c5b784d319fa077c4e088bd0fa610ac3c686551e3e05040c887d7055e043c0578ad880db093c5eb8b6f0ef608c432a4027849e01b44388049000636946d38da104de134c1178053055e05d46aa8981002a10ac01387d680db093c0248da51b4e36841188d4480cf000c1c982d70669007e5ec824f0006286457e813f0d1e0e4c04580030296105419f822f169e077c4e080530fa61f3c407878d0f3e1e9c85785770c961dec0ef85f10bea016c12784d5117a10e42178535003e29c4249865518a60f340d14065805a000c033812b072618a412d863c805b00bc0328073100600b40628b8500920264071824f00ee042c1178b5f09a6088c3448b4703be17c40e580951b8e1f4c15f814100da0abc2ef8053051e08441a88d5b02660df203bc2230d120382016cbc702aa07c4127838f00ae06642468049196a00b40ef8b591a8d00b60c8802c80e7200c1c780730d120564021402d812e0cb4016855c80e7000c02487bc80cb0e3c017868f00e6056440180490f2e038c0a680bb000604f403280770092048c0248003038e02ac0ef810b13821f4c4078bbd0a69007e08d80fd055e0a3c00f80fb052a03b407484ab035902ae0248b4680cb1a3c08f82d1045201941528a030626142c318878a80ef000c0e380491a6a32dc6a48dbd03be27043e9878d177a2372039c9e71006010a032cbc7071500be06f80bf005e019408080e5020a01dc1ca8415038e11bc4c6855701ce18a418b89b1060e0ffc03c84bb0fe2242c27d80eb00e602ac52d8b2104910416072868703b2130a072c101147a12342278101049e039408280570a363b02082c94d072a105434382bf032206bc26884ed09c204cc03e8981018e0abc3eb86c5014903961ca844f082a04040728b6d00ae33ec72e8ec103be2d5c4e14101872a000c03382d7025503961ca84150d0e25340c881af09da138403e80c71639032603e80c9163901964c184c101ca093c032805d0bbe18a41a8806a80cb093c4bf89830b3a13442608803001a1a1c0018101043a01942b1865f0e1e172c1a2857f078e1ee415f85f10d6604cc37586150a160c4c3b0803702d608f413d82af0cda02bc3ea842b1a021eac686410192fe260c2ce84c110061a1c1ca81010ac6197c2bf86b30c1e2942080c4c1129a0a5c2ce807d0a06094c58640e58006200c343839502b20492032c97f130616744018687129a019415c40bf820202fc34a839502b21a540a98112819f12e41d340bf83ae000c3244065978e0d4c0c8802d0a8606bc24a84b48087000c092402f81be0574082802f02a21a341ca8065082a2bcc05f84f313ea130c4a685570a561f0426f83090ea601f401b83ff019211f405482690085019608283950006071c03280bf09e6057c07280530ad23c847158e8513821f4c3c680ce82bf2bcc26181050006071c237894d0aae137c3a9807d07fe11f457c4159800605620aec02f02a204020acc2b306e10546001813d1346054402e81590002277c1fc84171572137c424415982a21304001813d09cd0186008806082a7268c2ab84a309721a7a0a8c003017e0dc435d81138d3601240298b78805f00bc127839500060c641b8402f822600bc1ca80df02a500be0a88113005e0e5400181c701be1abc0828065081e27043e9878d00ae3b0467d8e5d019f23741e38af9019d054e20a844e82a3000c017811301be019c02b8bb680cf019c7b44113805e044a093c5f50891044e3468850805f00bc09381128257000c2894127824e130400081a6824f004400181d7024900be01781138006015c0b8402f805e0e94246402f805e113a032c1dd09662b94032410180060cd2017c6af01be1a3400188e5062a1fd425e802f0202044c03e84eb1412101a089c6010cf60f8422384f90c3a0814369866c82030c9412f8100805f037c300868d0706084417c802e82030fc425e84b907c503964a6855701ca137c31c40e58aae037426f823481b306f40ae40a18bde384a04acd4b16b23712044c21503f20922043c6f30bf61a142c987550576019437084d103ba1e62040c057177101ee0618457167501a6154808680c3421c25c824b134610743a987bb158e031c0404041872a2c5c478832501b201ea017c68d0392194437281a507f9007602784d680070074001862b005e0b84034801d000600bc044809500c2010415387c7110a0284072800f098e05cc0f340e580d2006452780d704f200940ee810081430074001802f011202540958041803a000c315802f05c20074001802f01120254050804101ca00040078a01055e00741c982a7009e22143e3846500a601242eb817b1aa903960018089003a00bc04a82a7038e028444280410f8e1a4c00c8a4f038a04b406b802503ba05fc10a830f051a0abc0e687d300a615a43d38e2b1e323c944e18e84808300bc1538089003a000c0508885012a1f1c072800f008103960348019149e077410340a1803a00bc0348060812b0a9c3158693073e20cc4da82e9127e10f40894089803a061c017c02f0222000c00e83bd0f8e00bc58281270bda0ed2017c003005e00743e380a0808301a400e80030f8e114a017c003003a0ef43e38208800701040178bdf003a000c0348041005e241441d8507004a00640078964805f))) (q (q (ReplayFast.packedGroup 6 0x30c0518083114e005c1ad88a101e6226412280af07262cdc22c40178186028c041808b072201fc1ca80e5007e000c03d876f0a02016c00b909d114a02e431f803c80f7028c03f80cb0186045c052819300f5045e06580c30146020c01f85e907220e4c2f1824506ba02bc37482010aea05dc43541079616116a082c5ef1f81028e01f8009042a13d415181c481131c940ab853880ff032c0618089032e00fc004821509ea01fc0e24089819602bc01e83930722032c0578575018600fc1ca80e5000a002405180890106045c0bb820110d5022601f839501ca0222078c03f072a039454d853081970e4c1ca80e5007e000c06240b9872a0e44280876f112e229c12b80b9068608dc3c840a387220e4c1ad8327014616b4083819f08b500f61c8839304a2030c2ba8009014a16b422c85d308ea11dc2318857007902be1ca80e50012030c84e80a706b609241bd87d7015d02360468fbd086e3f0a046c43b086a3f3203dc3950bd20e442f180c3162a0294041835f011900fe03d803e8193007c05840bb8bee08fa03fc3330b2900fe1c9803f0c0601541c9839501ca01fc7a6408386aa0d5c052407f872a03941c78393095100fe1ca80e5007e01ec07c838f064501ee00f80ba807f01ec1c0803f0186002410184e880f700fc06180a5032600142f4800900f60a4440b803702da0cc42ca407b807e030c05280090612050c10d8594807f00fc1c08379043617a4078839501ca0e04123824900f6030c40b8009010601fc2c48143019204a401d8793137d00fe2f480f1072a0394004803f048e00dc184816d06ce165201fc38f0726002413480cb04ce1f9401f40f186aa0412072c5e301c900b6016806301f6018c0f789b50ff500b601680f100c622a415382a302360b1c16783f5006e048e2ff813104d609b451a411b80c60a9c08d80130ff5046e03182a7054622a407e80630bfe07bc418813103aa09ac01b82411586248c080c5d30dfa1fba016c02d130a018a016c063059a375c08082a7005904061668dd700c617bc6ea81ef136903ee15381ef0e5228ec0df87a1100226ea07ac0f5022610447008e0501f617c407c8b09020103ee0088d1d009237fa076c683118e153c4b588390e85028608d80dd093a028402b8bc28143046c06e80a0805b17b4089400d824a003401680fd00c50036091800d022603b4016c02d01f5003609180df02b6003409d41238256048a092c125022504ee5ce80f882731a5406f84c112fe260c1f086b305d61bc2095c03900c622a409285ff03de09ac09387ef15ca120c55b83ec824f21f446886fc824b047c091c0fb003e000c59880f8823f2694031411b800603ec2e8800f0039044e3fd83470006004c2e88e0682170c3c18581e8820b036c27840fb81f60374080c9271bb503ee6ff87671c0603ec54080491a3903ee6ff83950092347433a832301f103b60c78062810303b40318ab701f6020454380fb81f603b40318e1b02021ca4050c49d0141040607d8bba81fb0b3c4c240fb84b203b606f80ec81eb17b470240ed81da0d2c3b38e0281db000c12780f881d70214031404d956e018a00ec01d009903a60248ef681cf0bdc17d81c281cb07b401140c58ece3e9c0278e02817f008c7a340bb871e02c205bc01f02cd02be1c08269041902ae51f8fd88133339c2f68ce8812b011c6c040878bea01de2f88fda80cf17c47e0402f80ce00bc00f8a19174901b600180b080cf000c00f80b1005e007c033872300da01dc039c5f106ed01b639180110842093c00181c70e8217c40608423098a3fec1e384a70eb604ec4314067803e00bc03380df0761019e12787410be2149c806402f8d1e007c001802f1eb60e4c033402f805e007c0368073000603e4058807780120e3c5e388df07ce42441ed407380063d6403686010d1e334c039875517563d5c1e485f31ec61bcc043831f0dc23a4426882af030238d2039c0031ece14dc4b78003038e0e3c00890911ebe17b47488f63177a42ca036c003042500be00f802e80cf0acc7ad402f80063d7400180df150a02c47af85270371007e01785f7005e007c033806d17a62dfa036c01f005e019c036839103421c04246406d97a62dfc5e9800300a617f42f88bd90d4211343ed83c119fa0cfc72f8f1f0a2e0f1c1ec81df138217243e984f70f1a23743bd4067803e00bc03387d90295019e033804900060e440298d55002a0522033c5f100ce012459c406780ce093c390844d024e17f41c88a5080cf1a8417f824c8087002420a9091027100be00f8003005e1a8403386a1000603e42268721016d00be001801f005e010c033c059172d010e00183910086016405b8f8b00220524348402f8006213c00180f9003e097402b83d51ed5007e00f85f7005e007c032c0030b3500be00f85f7000600bc1c9801f00be18a412d8860805f007c2fb8003109e007e00f802f003e013c00180f900ca036c2f880531bc5019600180f90be201244018d24805f013c0018270804f013c013402d800617d407c40278006290407c401f804e007c017802d00a6036c475402d805a014c07a402d80a600b442080db00921b342f8801b1ab500b602980db0cc1009e00f802f0006036c5f680db091a000c1b880db000a000409e81590baa02cc2288689133a0cf42d18478803f00bc0168065147a) (ReplayFast.packedGroup 6 0x1a5406a820501e6038c2bc40f380722b941f68477090a02a206ac26b020a188a05ac5ff0072063c0f780fb04d6049c02687ef016a120c57283ec806b00e401a8fc30006035416a4035807200d40798003022900d601a80030072045606a8370806b00e47e085ed0069030e08a80c280d700ac035413392161bb403c413180561d02040c0811fed04be3a08232825701246c0403d805617b401e412999a217c467341258006020a08dc00b015d045e0018116811b02347d140a18142015c08d8123805602c208dc003134a045e07283be814300ac5ef802b014225a45e240a1822e0db402780a0822f045c02840f3805603ca08bc2431475045601c870f060d043e485819c82130de4194832f118e039a083c02b1739035601c89e9005628f205cc6870172035425f895681c717142e980e282030e3c080410589061a02080c013000d013602681ef0bfe09ac491810114bd01360268a3312461fba00cc013003103ce01c80f1820a3ec2074c0710bea09da047c28b06690006000808e80bb000402e40e780020dfa019c0010065039600087a0812f000404b40e38002143204ec0010139037e0008a6a81bb00045e340db80021cfa06bc0010931035600087b481a3000410840cd800229da065c00101a1031600084428187000428440bd8002038a00cc001003102e600089c4816f000433a40af800221c2051c001083d001e000800681370004148409580021a1c25d86b70a321282026c1eb0bfe0132049c0951e01006e00d88cf007e3eea044c1ef02450046008842080a700ac20540518006005a004c001001100fe0008802804b008c7a5401b9b0a01247d740059f4600ac038400181be000404d800501b6014c77b803f004a00140298fa501b63bdc06b8ea101260144023801b1af1014e00280db00a6022406b800501b6014c7408093004a0144246801b1df5024e00280bd00a100960288025000a036c0b4810880a3001406f809300a2014c3c7405181be014204dc5d10045024e06f80051f5201463948022800b037c00f800516c2024a002c093003e036c4b0801f012600145b440438bd61a243a04021849e059a002c00301b6026c301809b0126093c00f819b0122000409b853b0136024c048801f038e035c00280551d6601442fa82892166401c17a8021078e010c677409b8126024400f81d28127024400f800301b603e402c8ee51ec22dac2ea82e68123007c036408f81061e84046c0491af502260748d508103015c474406b80060ab202ec0690d120c340f98018807700ac01d85ed1c8d0136519861e8057130402e82a5030600ac37f8687009a172c28c87430d65014600b801f1fed0136026805100ba0a8426089b10306167406f898900561bfc34380390a0604cc28586b100d605ac486810e80d701742608183009a01444d8859d0072140c01586ff00d6037c40182a515a209f4086814f080d017626089b10d0e1ae412a8162809b037c24e84c11362060c01586ff0072122c0318285143a027438782c30099014606f849d131203043798138809b00ac37f805d00d6177c1a8402b8d0e130401c804d00a2020404480df13061284401849d0b3a00ac3878503129a0a5a015c02b00c5022606f804d00ba098c4d1808100a21a1c2608983094212741fc854907f6018c1d38b290a95020650e805080d71304035805c80a302240268051002e098c1408f05008e3612028c089009a170c044804d11ca037402a8f04809b0224046808f009a02340288080811f130418e828105c501360268016811b0234008829c811b13043438039084e00044c184a10f6a129401c84270002260c2dc84c1155e004c30187b5074e109416e80a9007e08e424c40898072000c044824f150a0dc2044c0b7003e000c7b3408380e201fe2f98b2c80f717b4038407790f23f0203ac5f300e31dfc01dc0351fc201dc7a98fad0076276c02d403b9b0601247d64035806a1dfc01d8fad00ea005c1de807080eb015c7d6403b9f5a00ec7e9877f007a016a01dcfad0076016e02b8016807701d402d80f5091218fc7d6803b1d561dfc009831b1f8a083c46c8049078e360c29085b280771dfc7d6801301aa00ea03ac39300ea1dfc009909080eb3f8c7f28fad1d5602447818633001e01c60248d8280b7013c7d6403f80aa005a01ac0351fb500f67d680491b06092c01dc0531e0500d62f88f52802f0e2400b8fcb006a1e84047403581b612347d34033822a0efa00bcfcf0bda3f2a004c009000e00241c9839501ca00fc001801703fa039c01d80c4802f00fc001839501ca0e442f383930bc601fc051807b0a021dbc00b80f5006606dc1ad803504a216b408340358722179c1c985e3116619c40464033807e000c1ca80e5002e03d41c8807f00f61dbc28080a30f5e00141c78009114205f401e88b30136024c452889701e20d5445380f3113200d401988ad03860704531807100ea22d40a788af07323be201ec03f002e0e441c98009007a116c56080cd082500f61c88393002e20741ca807f00f61404072803f00061dbc45080a30f5e00142f485e70b3e16ac45b8089069a229c079812f1131005e1c8807f072a039401f800300f61dbc28080a3000a17a42f38393002e09141ae835b069e02bc01e859f011222da01ec39100fe0e54072803f000601ec3b785010f5e)) (q (ReplayFast.packedGroup 6 0x400780230026005402480108027004c5c080168027015c00940178026003c1eb40138026000400780170046019a009c00f00263de401f8b98802b35f400a80131b51005602b8d88801f0054007804b000600fc07885db016d00560f38fe7007e0204007c01513b20054001800f1f490056080801480372114027802c802f000401240158726005405b84ac802b0e4c05b84728027000c0088027002601947b483710baa2e1a009c0490be236ac2fb803f20490046001813480170abc32d88dc8013002c00f80030022004c004849f00061152008c01f0006004400480148023007c27180dd05f9002e008800b002e007c001897c802f0e4c00b811b19ee02dc0248cbc802f000401188588017004400b801b003a002c00080230be617dc03882d900bd002e00d8029015e002c27740298726022c14280af031e261405b82af005233040248ca6805307bc2ff84d3072e12bc5588823210a21740d486c90dd61fbc44e8095078e1afc292851d006223d4506893108d20984282401d80020e4c00e8ce519e2008c05b8470803b0004057800b0175006e00083930036338c6768023016e0124659401b800202bc0058023128d005e008801f00061bba009c01f00062ba2008c0110006007c00980dd002b2b6c6694013812200460008011017a02bc005802301dd00460008393002233846758023016e1372008c00f0252003c00c8098801f0004011800d802602ba003c00101fa008a002c00101f6008a000c0050be2000400280070bea041c0894007800a001c006802b0ca500360279018800f17d4002c00101f2000c00380f5009e000c0038fab0bde17b40024001802200340008003001e17bc7ab802b037100462f8800e801b003c2f88049000200440078003001a2552008c001001e0034015804900061b62007c001000600340078d6f00923d7a007c00f0262003c0368000801f0124007800d1791003e006802b028d000600680010056001c0084001801a001c0468001000e003c00b8a73001a02cc29f8429090211fc2a488d308a218a400a80010152294c85b40158002001c00780170c520e54300829b00e9003e003800107de0284041400d801a00040508007001e000c02880710bda001c2d0400f801a0004050800701d2003400080a1003e04ba006c0010baa0334047400780021a5406b800d01be000400682b7014203dc06b82bd08120e5403188450486001c00781e5002a02a43368029090e278401f8334802b0004031824303c600042048605160e035c15e800d00c621141218395000e003c48580790a86111c03e8ae5058e04cc0b18227028a0adc04f852f0bb2033c00a400f815a0294223802904ea278419d8770801b035c16380010c0a2c1c204810f001a03ac0318243001e02b434a80c2801f07d4000400d81ae0af416380010c0a2c1c204800f02c61a7400d800d010a2114050810b08d5006e045811f001e00043028b070d2a035c16382bd02c61a74204801b01960474235401b90960002007c0d7058e0af4151803708120a9c0444001800205ac1c1800f0bfe2b8a007c0010706003c01582a701920074007c00f0122020a007c001070600d4007829f00be006c01a80010706003c14f808700bd003e00780010d2a03441c1806b002e01c42f685a0801f003c001801f024600d400780030036017a007c00f009e03d400e807100fe17b403086bb012500760008383006a00ac1538038801f3eac01e8668800301bc00e8001006a003c01cc32300bd007600080c9001f00d4000805f0056003c00dc01f0e81003e01a800100be00ac0378086800301bc0078003000200ac008c0710bda04ac7d5400f800601bc0008013079e00ec151827d025a00ac038831500a60abc01a818d0022010416482cb06b2003c00d85ed1d523f7467384d9096e3f62007c3850e3d00060378001022e0492000c695000601bc01a800f0072039455482a702b612440b184cd069a027403481bf00ba039c5888313065e1ad4308861b0c2e1f34055801d15c20fec0d8866900020f246568047198900760868a8d003902761538163069a2aa424880e50d2a036419582f3062602e4073855702f20c5c0868a1e807301bc092400f8d2a000c03785fb05820b2c27984db014601c404e803904022c440fd8037054606ec062810f001e2a3400685ed107900e601c86230c3e0f44572848311e20fb2051c695054e03b40b181090625027634681850dea028a04ac18f0fde03541f6406f8072216c20482c7057a02d40318285006e034c0b180cb026601bc015820b013a0d1404a862d015e1d4c00a80a7015a031c0e883ed039d01be20482bd016a01ba069c2c7057a102405a8063050a00dc152806f866a102415e8127016a018c14282c710b61a542ff810301a500d6037803501af17fc57b406f806a102403740d583de17fc22087ee80df00d415e80b500c601bc0818335013b07dc0818009058e0af4142803710b6082c358834501ae08ec04a862d15e601f2037c035058e0af405a8063050a00dc42d80d50056082c04e86b1068a035c08780950c5a02bc3a98015014e031c037838c81ab00d415e80b500c60a14163885b0d2a17fc09380e301a7284401f80d5040a03cc06985b70d7603dc31640f387c218744b38afa81c700d415e80b500c60a1442d85ff024e) (q (ReplayFast.packedGroup 4 0x7bc00d4017800e22a40f78985037e0b1c1518089006d002600b80130006002402880cd0119005e00280130006016c00980cd000a000c2f7812a80270004005802310dd002e00f80048013015c002c0090dde0012004c005072e002407d81108013000c4048005800200140058f5d00063ea455b8fea800b002c00280091f46000c7ab4009800a002400b800b00b10026000838f0016005c05f80f91ec20bfc2fc872b1c6a003c7b3802f1eca002426980191eb6250422e8055104610ac77287a30026270c748401980160e3c314825b0465005e001801900e2000c87d40058002008c55b80050c4900560008ab70045002e0da80b1001600543a0400b8016005c115400b871e002c2fc86290085002e59f801716ce008400580bd000200740da80230022003c1c7801716ca2b6c0ef85f1008a406c706804716b23c3c75b8191012e17d41968121145214a446483010232026a005c7410be200040da80ff049e04fc7298eb7001633ca00ec00116c1002e00081b5004600440ef824f0de603042fd83c70016036a00bc1b5007e02c200ac689036a0f5438c85fd002a2984070830305a500563448189049e18b417f80731749004e00080dd007e14cc2e685c50aba0d22008c011007e0c8a008c5f11b0217c40248faa801f0004007802300ee) (ReplayFast.packedGroup 2 0x2c0008011000500060028001004500160da8003800a001c004800f000603e401f805905fe1552001c007001a001c004800f000600540194009800e0404002801f000e005402d8005003e017c0038015071e18a47a8825b00f5001e009800901f6001c00b804d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32337 : (runProg 6 (evenMask 217) (s32337,get4 s32337 0) p32337).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 58] [63] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h67 h74 h85 h89 h116 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s32337 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R Z7660 u85 85),(R u65 Z21 65)⟩,⟨(R u116 Z1031 116),Z5353,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z1920 u69 69),Z6386,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u113 Z2612 113),Z7097,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z295 u69 69),Z3875,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u89 Z1284 89),Z5603,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u112 Z2071 112),Z6640,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2890 u118 118),Z7294,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z539,Z4910,Z539,Z539⟩,⟨Z1466,Z5871,Z1466,Z1466⟩,⟨Z2239,(R Z6851 u118 118),Z2239,Z2239⟩,⟨Z3108,(R Z7418 u118 118),Z3108,Z3108⟩⟩,⟨⟨Z737,Z5144,Z737,Z737⟩,⟨(R u96 Z1652 96),Z6164,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2378 112),(R Z6966 u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3335,Z7536,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3697,(R Z7686 u85 85),(R (R Z163 u2 2) u3 3)⟩,⟨(R (R Z1146 u85 85) u118 118),Z5463,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z1963,Z6436,Z1963,Z1963⟩,⟨(R u116 (R Z2677 u114 114) 116),(R Z7164 u118 118),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩⟩,⟨⟨Z336,Z4232,Z336,Z336⟩,⟨(R u89 Z1337 89),Z5701,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2133,Z6708,Z2133,Z2133⟩,⟨Z2962,(R Z7320 u85 85),Z2962,Z2962⟩⟩,⟨⟨Z588,Z4996,Z588,Z588⟩,⟨(R u32 Z1532 32),Z5990,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2281 112),Z6891,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3155,Z7449,Z3155,Z3155⟩⟩,⟨⟨Z775,Z5186,Z775,Z775⟩,⟨Z1751,(R Z6246 u85 85),Z1751,Z1751⟩,⟨(R u112 Z2430 112),Z6997,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3422,Z7565,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3762,Z7763,(R Z191 u67 67)⟩,⟨Z1192,Z5524,Z1192,Z1192⟩,⟨Z2007,(R Z6484 u85 85),Z2007,Z2007⟩,⟨Z2795,(R (R Z7215 u74 74) u85 85),Z2795,Z2795⟩⟩,⟨⟨Z379,Z4746,Z379,Z379⟩,⟨(R u89 Z1390 89),Z5748,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2170,(R (R Z6752 u74 74) u85 85),Z2170,Z2170⟩,⟨Z3006,Z7354,Z3006,Z3006⟩⟩,⟨⟨Z634,Z5058,Z634,Z634⟩,⟨(R u32 Z1576 32),Z6052,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2327,Z6918,Z2327,Z2327⟩,⟨(R Z3206 u118 118),(R Z7479 u118 118),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5237,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R Z1814 u67 67),Z6294,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u112 Z2472 112),(R Z7027 u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3462,(R Z7600 u118 118),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u5 Z256 5),Z3854,Z7815,(R u5 Z256 5)⟩,⟨(R u32 Z1218 32),Z5560,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2028,Z6572,Z2028,Z2028⟩,⟨Z2828,(R Z7253 u74 74),Z2828,Z2828⟩⟩,⟨⟨Z471,Z4819,Z471,Z471⟩,⟨(R u32 Z1420 32),Z5830,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2219,Z6808,Z2219,Z2219⟩,⟨Z3047,Z7396,Z3047,Z3047⟩⟩,⟨⟨Z679,Z5083,Z679,Z679⟩,⟨Z1624,Z6114,Z1624,Z1624⟩,⟨Z2344,Z6944,Z2344,Z2344⟩,⟨Z3260,(R Z7508 u85 85),Z3260,Z3260⟩⟩,⟨⟨Z995,Z5272,Z995,Z995⟩,⟨(R u116 Z1856 116),Z6344,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u113 Z2512 113),Z7074,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3521,Z7627,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3644,(R Z7665 u85 85),(R u65 Z62 65)⟩,⟨Z1095,Z5375,Z1095,Z1095⟩,⟨Z1930,Z6396,Z1930,Z1930⟩,⟨(R u113 Z2616 113),(R Z7108 u85 85),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z299,Z3879,Z299,Z299⟩,⟨(R u89 Z1293 89),Z5649,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨Z2083,(R Z6674 u118 118),Z2083,Z2083⟩,⟨(R u113 (R u89 Z2928 89) 113),Z7300,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z548,Z4927,Z548,Z548⟩,⟨(R u89 Z1498 89),(R Z5887 u74 74),(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2249 48),(R Z6874 u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7425 u85 85),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z746,Z5148,Z746,Z746⟩,⟨(R u96 Z1656 96),(R Z6178 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2389 112),(R Z6973 u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3351,(R Z7541 u118 118),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z179,Z3704,Z7741,Z179⟩,⟨Z1155,Z5479,Z1155,Z1155⟩,⟨(R Z1976 u118 118),Z6448,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u113 Z2719 113),(R (R Z7190 u74 74) u85 85),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4512,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1348,Z5712,Z1348,Z1348⟩,⟨Z2140,Z6716,Z2140,Z2140⟩,⟨Z2979,(R Z7327 u118 118),Z2979,Z2979⟩⟩,⟨⟨Z611,Z5014,Z611,Z611⟩,⟨(R u96 Z1546 96),Z6020,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2295,(R Z6902 u74 74),Z2295,Z2295⟩,⟨Z3163,Z7454,Z3163,Z3163⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5197,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1761 u114 114),Z6260,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u112 Z2434 112),Z7001,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3430,(R Z7571 u85 85),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z3821,Z7773,(R u5 (R u1 Z200 1) 5)⟩,⟨(R Z1196 u85 85),Z5536,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2014,Z6534,Z2014,Z2014⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z7223 u74 74),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z386,Z4758,Z386,Z386⟩,⟨(R u89 Z1398 89),Z5764,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R Z2185 u74 74),Z6783,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7362,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z651,Z5062,Z651,Z651⟩,⟨(R u32 Z1581 32),Z6064,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2332,Z6925,Z2332,Z2332⟩,⟨Z3222,Z7491,Z3222,Z3222⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5253,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1822,(R Z6304 u85 85),Z1822,Z1822⟩,⟨(R u112 Z2476 112),Z7032,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3467,Z7605,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z267,Z3858,(R Z7843 u118 118),Z267⟩,⟨(R u96 Z1232 96),Z5565,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2039 48),Z6596,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2835,(R (R Z7260 u74 74) u118 118),Z2835,Z2835⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4854,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1431 32),Z5837,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2226,Z6815,Z2226,Z2226⟩,⟨Z3051,Z7402,Z3051,Z3051⟩⟩,⟨⟨Z695,Z5103,Z695,Z695⟩,⟨(R u32 Z1633 32),(R Z6122 u85 85),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2349 48),Z6950,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7522,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1016,Z5293,Z1016,Z1016⟩,⟨(R u116 Z1863 116),(R Z6354 u85 85),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u113 Z2518 113),Z7082,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3533,(R Z7644 u85 85),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3651,(R Z7670 u85 85),(R u65 Z68 65)⟩,⟨Z1114,Z5417,Z1114,Z1114⟩,⟨Z1943,(R Z6404 u85 85),Z1943,Z1943⟩,⟨(R u116 Z2663 116),Z7128,(R u116 Z2663 116),(R u116 Z2663 116)⟩⟩,⟨⟨Z308,Z3884,Z308,Z308⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5679,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6684 u118 118),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2936 113),(R Z7308 u85 85),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z560 u67 67),Z4957,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u89 Z1511 89),Z5954,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u48 Z2260 48),Z6878,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3140,(R Z7430 u85 85),Z3140,Z3140⟩⟩,⟨⟨Z761,Z5164,Z761,Z761⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6198 u74 74),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2405 48),(R Z6978 u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3392,Z7545,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z183,Z3716,Z7746,Z183⟩,⟨Z1164,Z5493,Z1164,Z1164⟩,⟨Z1988,(R Z6460 u85 85),Z1988,Z1988⟩,⟨(R u50 Z2746 50),(R Z7198 u74 74),(R u50 Z2746 50),(R u50 Z2746 50)⟩⟩,⟨⟨Z356,Z4620,Z356,Z356⟩,⟨Z1368,Z5730,Z1368,Z1368⟩,⟨Z2146,Z6721,Z2146,Z2146⟩,⟨Z2991,(R Z7334 u85 85),Z2991,Z2991⟩⟩,⟨⟨Z616,Z5036,Z616,Z616⟩,⟨(R u96 Z1556 96),(R Z6036 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2308,(R Z6908 u74 74),Z2308,Z2308⟩,⟨Z3179,Z7461,Z3179,Z3179⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5211,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6274 u118 118),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2456 48),(R Z7011 u118 118),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3437,Z7588,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z3827,(R Z7790 u118 118),(R u5 (R u1 Z207 1) 5)⟩,⟨(R Z1200 u85 85),Z5540,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2019,Z6542,Z2019,Z2019⟩,⟨Z2815,(R (R Z7231 u74 74) u85 85),Z2815,Z2815⟩⟩,⟨⟨Z404,Z4774,Z404,Z404⟩,⟨(R u89 Z1402 89),Z5788,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2189,Z6793,Z2189,Z2189⟩,⟨Z3031,Z7374,Z3031,Z3031⟩⟩,⟨⟨(R Z666 u69 69),Z5066,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1601 96),Z6076,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2336,Z6933,Z2336,Z2336⟩,⟨Z3234,(R Z7496 u118 118),Z3234,Z3234⟩⟩,⟨⟨Z967,Z5260,Z967,Z967⟩,⟨Z1845,Z6318,Z1845,Z1845⟩,⟨(R u112 Z2480 112),(R Z7045 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3503,Z7611,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z287,Z3862,Z287,Z287⟩,⟨(R u96 Z1241 96),Z5576,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2048 48),Z6604,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2839,(R Z7269 u74 74),Z2839,Z2839⟩⟩,⟨⟨Z512,Z4863,Z512,Z512⟩,⟨(R u96 Z1445 96),Z5859,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2230,(R Z6822 u85 85),Z2230,Z2230⟩,⟨(R Z3078 u52 52),Z7407,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z707,Z5122,Z707,Z707⟩,⟨(R u96 Z1644 96),Z6136,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2360 48),Z6955,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7527,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1021,Z5303,Z1021,Z1021⟩,⟨(R u5 Z1875 5),Z6364,(R u5 Z1875 5),(R u5 Z1875 5)⟩,⟨(R u50 (R u49 Z2529 49) 50),Z7087,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3572,(R Z7649 u85 85),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3672,(R (R Z7679 u85 85) u118 118),Z158⟩,⟨(R Z1142 u85 85),Z5430,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1954,Z6416,Z1954,Z1954⟩,⟨(R u116 Z2673 116),(R Z7140 u118 118),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨(R u5 Z316 5),Z4100,(R u5 Z316 5),(R u5 Z316 5)⟩,⟨(R Z1329 u25 25),Z5693,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2116,Z6696,Z2116,Z2116⟩,⟨(R u50 Z2957 50),(R Z7315 u118 118),(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z565,Z4972,Z565,Z565⟩,⟨(R u32 Z1522 32),Z5966,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2274 112),Z6886,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3151,Z7444,Z3151,Z3151⟩⟩,⟨⟨Z771,Z5178,Z771,Z771⟩,⟨Z1723,(R Z6224 u74 74),Z1723,Z1723⟩,⟨(R u48 Z2410 48),Z6992,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3397,(R Z7557 u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z187,Z3758,(R Z7759 u118 118),Z187⟩,⟨Z1180,Z5505,Z1180,Z1180⟩,⟨Z1994,(R Z6468 u85 85),Z1994,Z1994⟩,⟨(R u50 Z2752 50),(R Z7206 u74 74),(R u50 Z2752 50),(R u50 Z2752 50)⟩⟩,⟨⟨Z374,Z4720,Z374,Z374⟩,⟨(R Z1382 u25 25),Z5743,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2164,(R Z6726 u118 118),Z2164,Z2164⟩,⟨(R Z2997 u114 114),(R Z7339 u85 85),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z621,Z5050,Z621,Z621⟩,⟨(R u96 Z1560 96),Z6044,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2313,(R Z6913 u74 74),Z2313,Z2313⟩,⟨Z3190,Z7466,Z3190,Z3190⟩⟩,⟨⟨Z921,Z5228,Z921,Z921⟩,⟨Z1796,Z6286,Z1796,Z1796⟩,⟨(R u48 Z2463 48),Z7015,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3454,Z7594,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u5 Z218 5),Z3831,Z7799,(R u5 Z218 5)⟩,⟨(R u32 Z1210 32),Z5550,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2024,Z6559,Z2024,Z2024⟩,⟨Z2821,(R (R Z7236 u74 74) u85 85),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z447 65),Z4792,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1406,Z5813,Z1406,Z1406⟩,⟨Z2209,Z6798,Z2209,Z2209⟩,⟨Z3041,(R Z7390 u118 118),Z3041,Z3041⟩⟩,⟨⟨Z671,Z5070,Z671,Z671⟩,⟨(R u96 Z1605 96),Z6094,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2340,Z6939,Z2340,Z2340⟩,⟨Z3252,(R Z7503 u85 85),Z3252,Z3252⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5264,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u116 Z1850 116),(R Z6330 u118 118),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2484 112),Z7068,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3510,(R Z7623 u118 118),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z291,Z3868,Z291,Z291⟩,⟨(R u96 Z1247 96),Z5583,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2064 112),Z6624,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2866 u52 52),(R (R Z7286 u74 74) u118 118),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z531,Z4889,Z531,Z531⟩,⟨(R u96 Z1452 96),Z5865,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2235,(R Z6828 u85 85),Z2235,Z2235⟩,⟨(R u116 Z3092 116),Z7413,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R Z723 u74 74),Z5137,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1648 96),Z6144,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2364 48),(R Z6959 u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3322,Z7531,Z3322,Z3322⟩⟩,⟨⟨Z1027,Z5309,Z1027,Z1027⟩,⟨Z1905,Z6372,Z1905,Z1905⟩,⟨(R u116 (R u113 Z2602 113) 116),Z7092,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,⟨Z3615,(R Z7653 u85 85),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R (R Z7662 u85 85) u118 118),(R u65 Z23 65)⟩,⟨(R u116 Z1034 116),Z5362,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R Z1922 u69 69),Z6388,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u113 Z2613 113),Z7099,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z296 u69 69),Z3876,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u89 Z1286 89),Z5610,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R u112 Z2073 112),Z6644,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2921 113),(R Z7295 u85 85),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z541,Z4911,Z541,Z541⟩,⟨Z1476,Z5872,Z1476,Z1476⟩,⟨Z2240,(R Z6858 u118 118),Z2240,Z2240⟩,⟨Z3109,Z7420,Z3109,Z3109⟩⟩,⟨⟨Z738,Z5145,Z738,Z738⟩,⟨(R u96 Z1653 96),Z6168,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2385 112),Z6968,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3337,Z7537,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3699,Z7733,(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1147 u118 118),Z5476,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1968,Z6440,Z1968,Z1968⟩,⟨(R u116 (R Z2678 u114 114) 116),(R (R Z7176 u74 74) u85 85),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩⟩,⟨⟨Z346,Z4236,Z346,Z346⟩,⟨(R u89 Z1338 89),Z5704,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2134,Z6710,Z2134,Z2134⟩,⟨(R u50 Z2964 50),Z7322,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z590,Z5001,Z590,Z590⟩,⟨(R u32 Z1533 32),Z5992,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2285 112),Z6893,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3156,Z7450,Z3156,Z3156⟩⟩,⟨⟨Z777,Z5189,Z777,Z777⟩,⟨Z1753,(R Z6248 u85 85),Z1753,Z1753⟩,⟨(R u112 Z2431 112),Z6998,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3424,(R Z7568 u85 85),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3763,Z7766,(R Z192 u67 67)⟩,⟨Z1193,Z5526,Z1193,Z1193⟩,⟨Z2009,(R Z6486 u85 85),Z2009,Z2009⟩,⟨Z2796,(R Z7217 u74 74),Z2796,Z2796⟩⟩,⟨⟨Z380,Z4750,Z380,Z380⟩,⟨Z1394,Z5749,Z1394,Z1394⟩,⟨Z2176,Z6779,Z2176,Z2176⟩,⟨Z3009,(R Z7357 u118 118),Z3009,Z3009⟩⟩,⟨⟨Z647,Z5059,Z647,Z647⟩,⟨(R u32 Z1577 32),(R Z6054 u85 85),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2328,(R Z6920 u85 85),Z2328,Z2328⟩,⟨(R Z3208 u118 118),(R Z7480 u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5242,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R Z1815 u67 67),Z6296,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u112 Z2473 112),(R Z7028 u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3463,Z7601,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z261,Z3855,(R Z7823 u118 118),Z261⟩,⟨(R u32 Z1219 32),Z5561,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2029,(R Z6584 u118 118),Z2029,Z2029⟩,⟨Z2830,(R Z7254 u74 74),Z2830,Z2830⟩⟩,⟨⟨Z472,Z4828,Z472,Z472⟩,⟨(R u32 Z1425 32),Z5831,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2223,Z6809,Z2223,Z2223⟩,⟨Z3048,Z7398,Z3048,Z3048⟩⟩,⟨⟨Z680,Z5092,Z680,Z680⟩,⟨(R u32 Z1627 32),Z6116,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2345,Z6946,Z2345,Z2345⟩,⟨Z3261,(R Z7509 u85 85),Z3261,Z3261⟩⟩,⟨⟨Z1001,Z5280,Z1001,Z1001⟩,⟨Z1857,Z6348,Z1857,Z1857⟩,⟨(R u113 Z2513 113),(R Z7077 u118 118),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3527,Z7630,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3645,(R Z7666 u85 85),(R u65 Z64 65)⟩,⟨Z1101,Z5389,Z1101,Z1101⟩,⟨Z1931,Z6398,Z1931,Z1931⟩,⟨(R u113 Z2617 113),(R Z7110 u85 85),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z300,Z3880,Z300,Z300⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5652,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R (R Z2104 u33 33) u57 57),(R Z6676 u118 118),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R u113 Z2930 113),(R Z7302 u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z550,Z4932,Z550,Z550⟩,⟨(R u89 Z1499 89),(R Z5934 u118 118),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2254 48),(R Z6875 u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7426 u85 85),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z747,Z5150,Z747,Z747⟩,⟨(R u96 Z1657 96),(R Z6180 u74 74),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2402 48),(R Z6974 u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3352,Z7542,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z180,Z3706,(R Z7743 u118 118),Z180⟩,⟨Z1159,Z5480,Z1159,Z1159⟩,⟨Z1977,(R Z6454 u85 85),Z1977,Z1977⟩,⟨(R u113 Z2724 113),(R Z7192 u74 74),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R Z350 u69 69),Z4536,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1351,Z5720,Z1351,Z1351⟩,⟨Z2143,Z6717,Z2143,Z2143⟩,⟨Z2984,Z7329,Z2984,Z2984⟩⟩,⟨⟨(R Z612 u74 74),Z5015,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1547 96),Z6026,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2301,(R Z6903 u74 74),Z2301,Z2301⟩,⟨Z3166,(R Z7456 u118 118),Z3166,Z3166⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5198,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1762 u114 114),Z6262,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u112 Z2435 112),(R Z7004 u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3433,(R (R Z7573 u85 85) u118 118),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z3823,(R Z7777 u118 118),(R u5 (R u1 Z201 1) 5)⟩,⟨(R Z1197 u85 85),Z5537,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2015,Z6536,Z2015,Z2015⟩,⟨(R (R Z2809 u51 51) u53 53),(R (R Z7228 u74 74) u85 85),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z391,Z4763,Z391,Z391⟩,⟨(R u89 Z1399 89),Z5767,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R Z2186 u74 74),Z6785,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7365 u118 118),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z657,Z5063,Z657,Z657⟩,⟨(R u32 Z1582 32),Z6066,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2333,(R Z6927 u118 118),Z2333,Z2333⟩,⟨Z3223,Z7492,Z3223,Z3223⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5257,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1825,Z6310,Z1825,Z1825⟩,⟨(R u112 Z2477 112),(R Z7038 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3498,(R Z7607 u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z284,Z3859,(R Z7844 u118 118),Z284⟩,⟨(R u96 Z1235 96),Z5573,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2044 48),Z6598,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2836,(R Z7265 u74 74),Z2836,Z2836⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4859,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1432 32),Z5849,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2227,(R Z6819 u85 85),Z2227,Z2227⟩,⟨Z3052,Z7403,Z3052,Z3052⟩⟩,⟨⟨Z697,Z5105,Z697,Z697⟩,⟨(R u32 Z1636 32),(R Z6124 u85 85),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2350 48),Z6951,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7523,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1017,Z5298,Z1017,Z1017⟩,⟨(R u116 Z1864 116),(R Z6355 u85 85),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u114 114),(R Z7083 u85 85),(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R u113 (R Z2521 u81 81) 113) u114 114)⟩,⟨Z3536,(R Z7645 u85 85),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3654,(R Z7671 u85 85),(R u65 Z71 65)⟩,⟨Z1121,Z5422,Z1121,Z1121⟩,⟨Z1946,Z6410,Z1946,Z1946⟩,⟨(R u116 Z2664 116),Z7129,(R u116 Z2664 116),(R u116 Z2664 116)⟩⟩,⟨⟨Z309,Z3885,Z309,Z309⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5681,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6686 u118 118),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u113 (R u89 Z2937 89) 113),Z7310,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨(R Z562 u67 67),Z4960,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R Z1516 u85 85),Z5956,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2261 48),Z6880,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3141,(R Z7431 u85 85),Z3141,Z3141⟩⟩,⟨⟨Z764,Z5167,Z764,Z764⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6208 u74 74),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2407 48),(R Z6979 u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3393,(R Z7547 u118 118),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z184,Z3719,Z7747,Z184⟩,⟨Z1167,Z5499,Z1167,Z1167⟩,⟨Z1989,(R Z6462 u85 85),Z1989,Z1989⟩,⟨Z2748,(R Z7202 u74 74),Z2748,Z2748⟩⟩,⟨⟨Z359,Z4628,Z359,Z359⟩,⟨Z1377,Z5731,Z1377,Z1377⟩,⟨Z2156,Z6722,Z2156,Z2156⟩,⟨(R Z2993 u114 114),(R Z7335 u85 85),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R Z617 u74 74),Z5042,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1557 96),Z6038,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2310,(R Z6909 u74 74),Z2310,Z2310⟩,⟨Z3181,(R Z7463 u118 118),Z3181,Z3181⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5217,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6276 u118 118),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2457 48),Z7012,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3439,Z7589,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z3828,Z7793,(R u5 (R u1 Z211 1) 5)⟩,⟨(R u32 Z1203 32),Z5541,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2021,(R Z6549 u118 118),Z2021,Z2021⟩,⟨Z2816,(R (R (R Z7233 u74 74) u85 85) u118 118),Z2816,Z2816⟩⟩,⟨⟨Z405,Z4778,Z405,Z405⟩,⟨Z1403,Z5801,Z1403,Z1403⟩,⟨Z2203,(R Z6794 u85 85),Z2203,Z2203⟩,⟨Z3032,(R Z7378 u118 118),Z3032,Z3032⟩⟩,⟨⟨(R Z668 u69 69),Z5067,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1602 96),(R Z6084 u118 118),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2337,(R Z6934 u85 85),Z2337,Z2337⟩,⟨Z3235,Z7498,Z3235,Z3235⟩⟩,⟨⟨Z980,Z5261,Z980,Z980⟩,⟨Z1846,Z6320,Z1846,Z1846⟩,⟨(R u112 Z2481 112),Z7054,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3505,Z7615,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z288,Z3863,Z288,Z288⟩,⟨(R u96 Z1242 96),Z5579,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2050 48),(R Z6612 u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2840,(R (R Z7273 u74 74) u118 118),Z2840,Z2840⟩⟩,⟨⟨Z518,Z4875,Z518,Z518⟩,⟨(R u96 Z1446 96),Z5861,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2231,(R (R Z6824 u85 85) u118 118),Z2231,Z2231⟩,⟨(R u116 Z3080 116),Z7409,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R Z719 u74 74),Z5127,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1645 96),Z6138,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2361 48),Z6956,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7528,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u116 Z1022 116),Z5304,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6366,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u50 (R u49 Z2530 49) 50),Z7088,(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,⟨Z3575,(R Z7650 u85 85),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3675,(R (R Z7680 u85 85) u118 118),Z159⟩,⟨(R (R Z1143 u85 85) u118 118),Z5453,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1955,Z6420,Z1955,Z1955⟩,⟨(R u116 Z2674 116),(R Z7147 u118 118),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z320,Z4124,Z320,Z320⟩,⟨(R Z1330 u25 25),Z5694,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2121,Z6698,Z2121,Z2121⟩,⟨Z2958,Z7316,Z2958,Z2958⟩⟩,⟨⟨Z567,Z4978,Z567,Z567⟩,⟨(R u32 Z1523 32),Z5974,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2275 112),Z6887,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3152,Z7445,Z3152,Z3152⟩⟩,⟨⟨Z772,Z5183,Z772,Z772⟩,⟨(R u50 Z1726 50),Z6236,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u48 Z2411 48),Z6993,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3399,(R Z7558 u118 118),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3759,(R Z7760 u118 118),(R Z188 u67 67)⟩,⟨Z1181,Z5508,Z1181,Z1181⟩,⟨Z1996,(R (R Z6474 u85 85) u118 118),Z1996,Z1996⟩,⟨Z2754,(R Z7207 u74 74),Z2754,Z2754⟩⟩,⟨⟨Z375,Z4732,Z375,Z375⟩,⟨(R Z1383 u25 25),Z5744,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2165,Z6727,Z2165,Z2165⟩,⟨(R Z2998 u114 114),(R Z7340 u85 85),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z622,Z5053,Z622,Z622⟩,⟨(R u32 Z1573 32),Z6046,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2314,(R Z6915 u74 74),Z2314,Z2314⟩,⟨Z3191,(R Z7469 u118 118),Z3191,Z3191⟩⟩,⟨⟨Z923,Z5230,Z923,Z923⟩,⟨Z1797,Z6288,Z1797,Z1797⟩,⟨(R u48 Z2466 48),(R Z7017 u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3455,Z7596,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z247,Z3832,Z7800,Z247⟩,⟨(R u32 Z1212 32),Z5557,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2025,Z6560,Z2025,Z2025⟩,⟨Z2822,(R (R Z7237 u74 74) u85 85),Z2822,Z2822⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z4803,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨Z1411,Z5815,Z1411,Z1411⟩,⟨Z2212,Z6799,Z2212,Z2212⟩,⟨Z3042,(R Z7391 u118 118),Z3042,Z3042⟩⟩,⟨⟨Z676,Z5071,Z676,Z676⟩,⟨(R u96 Z1606 96),Z6100,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2341,(R Z6941 u118 118),Z2341,Z2341⟩,⟨Z3254,(R Z7504 u85 85),Z3254,Z3254⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5265,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1851,(R Z6332 u118 118),Z1851,Z1851⟩,⟨(R u112 Z2485 112),Z7069,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3512,(R Z7624 u118 118),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z292,Z3869,Z292,Z292⟩,⟨Z1250,Z5585,Z1250,Z1250⟩,⟨(R u112 Z2065 112),Z6628,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u116 Z2872 116),(R Z7287 u74 74),(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4900,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1456 96),Z5866,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2236,Z6840,Z2236,Z2236⟩,⟨(R u116 Z3093 116),Z7414,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z724,Z5140,Z724,Z724⟩,⟨(R u96 Z1649 96),(R Z6152 u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2375 112),Z6961,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3328,Z7532,Z3328,Z3328⟩⟩,⟨⟨(R u116 Z1028 116),Z5312,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1911,Z6374,Z1911,Z1911⟩,⟨(R u116 (R u113 Z2603 113) 116),Z7093,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,⟨Z3616,(R (R Z7655 u85 85) u118 118),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3639,(R Z7663 u85 85),(R u65 Z32 65)⟩,⟨Z1036,Z5363,Z1036,Z1036⟩,⟨(R Z1923 u69 69),Z6390,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u113 Z2614 113),(R Z7102 u118 118),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z297 u69 69),Z3877,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u89 Z1287 89),Z5624,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u112 Z2074 112),Z6648,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2924 113),Z7297,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z542,Z4916,Z542,Z542⟩,⟨Z1482,Z5874,Z1482,Z1482⟩,⟨Z2241,Z6860,Z2241,Z2241⟩,⟨Z3115,Z7422,Z3115,Z3115⟩⟩,⟨⟨Z739,Z5146,Z739,Z739⟩,⟨(R u96 Z1654 96),(R Z6172 u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2386 112),Z6970,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3339,Z7538,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3701,(R Z7736 u118 118),(R (R Z165 u2 2) u3 3)⟩,⟨Z1148,Z5477,Z1148,Z1148⟩,⟨(R Z1971 u118 118),Z6444,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u116 (R Z2680 u114 114) 116),(R (R Z7183 u74 74) u118 118),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4400,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u89 Z1340 89),Z5706,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2135,Z6712,Z2135,Z2135⟩,⟨Z2965,Z7323,Z2965,Z2965⟩⟩,⟨⟨Z591,Z5002,Z591,Z591⟩,⟨(R u32 Z1534 32),Z5994,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2286 112),(R Z6896 u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3157,Z7451,Z3157,Z3157⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5192,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1756,Z6254,Z1756,Z1756⟩,⟨(R u112 Z2432 112),Z6999,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3427,(R Z7569 u85 85),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z3764,Z7767,(R u5 (R u1 Z195 1) 5)⟩,⟨Z1194,Z5529,Z1194,Z1194⟩,⟨Z2010,(R Z6488 u85 85),Z2010,Z2010⟩,⟨Z2797,(R Z7219 u74 74),Z2797,Z2797⟩⟩,⟨⟨Z382,Z4751,Z382,Z382⟩,⟨Z1395,Z5752,Z1395,Z1395⟩,⟨Z2179,Z6780,Z2179,Z2179⟩,⟨Z3018,Z7359,Z3018,Z3018⟩⟩,⟨⟨Z648,Z5060,Z648,Z648⟩,⟨(R u32 Z1578 32),(R Z6056 u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2330,Z6922,Z2330,Z2330⟩,⟨(R Z3210 u118 118),(R Z7481 u118 118),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5247,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R Z1817 u67 67),Z6300,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u112 Z2474 112),(R Z7029 u118 118),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3464,Z7602,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z262,Z3856,(R Z7824 u118 118),Z262⟩,⟨(R u32 Z1221 32),Z5563,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2035 48),Z6588,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2833,(R Z7255 u74 74),Z2833,Z2833⟩⟩,⟨⟨Z475,Z4839,Z475,Z475⟩,⟨(R u32 Z1426 32),Z5833,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2224,Z6811,Z2224,Z2224⟩,⟨Z3049,(R Z7399 u85 85),Z3049,Z3049⟩⟩,⟨⟨Z689,Z5097,Z689,Z689⟩,⟨(R u32 Z1628 32),Z6118,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2346,(R Z6947 u85 85),Z2346,Z2346⟩,⟨Z3262,(R Z7510 u85 85),Z3262,Z3262⟩⟩,⟨⟨(R Z1014 u52 52),Z5284,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 Z1858 116),Z6352,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u113 Z2515 113),Z7078,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3528,Z7631,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3647,(R (R Z7668 u85 85) u118 118),(R u65 Z65 65)⟩,⟨Z1102,Z5397,Z1102,Z1102⟩,⟨Z1934,Z6400,Z1934,Z1934⟩,⟨(R u116 Z2660 116),(R (R Z7113 u85 85) u118 118),(R u116 Z2660 116),(R u116 Z2660 116)⟩⟩,⟨⟨(R u5 Z302 5),Z3881,(R u5 Z302 5),(R u5 Z302 5)⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5658,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6678 u118 118),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u113 Z2933 113),Z7303,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z557,Z4942,Z557,Z557⟩,⟨(R u89 Z1504 89),Z5938,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2255 48),(R Z6876 u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3132,(R Z7427 u85 85),Z3132,Z3132⟩⟩,⟨⟨Z748,Z5152,Z748,Z748⟩,⟨(R u96 Z1658 96),(R Z6194 u74 74),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2403 48),(R Z6975 u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3357,Z7543,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z181,Z3708,Z7744,Z181⟩,⟨Z1160,Z5484,Z1160,Z1160⟩,⟨Z1978,(R Z6456 u85 85),Z1978,Z1978⟩,⟨(R (R Z2731 u85 85) u118 118),(R Z7194 u74 74),(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4568,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R Z1359 u74 74),Z5727,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2144,Z6718,Z2144,Z2144⟩,⟨Z2985,Z7330,Z2985,Z2985⟩⟩,⟨⟨(R Z613 u74 74),Z5016,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1548 96),Z6030,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2305,(R Z6904 u74 74),Z2305,Z2305⟩,⟨Z3167,Z7457,Z3167,Z3167⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5201,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1763 u114 114),Z6264,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u112 Z2436 112),Z7008,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3434,(R Z7575 u85 85),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z3824,(R Z7788 u118 118),(R u5 (R u1 Z205 1) 5)⟩,⟨(R Z1198 u85 85),Z5538,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2016,Z6538,Z2016,Z2016⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7229 u74 74) u85 85),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z392,Z4767,Z392,Z392⟩,⟨(R u89 Z1400 89),Z5774,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R Z2187 u74 74),Z6786,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3028,Z7369,Z3028,Z3028⟩⟩,⟨⟨Z660,Z5064,Z660,Z660⟩,⟨(R u96 Z1599 96),Z6070,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2334,Z6930,Z2334,Z2334⟩,⟨Z3228,Z7493,Z3228,Z3228⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5258,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1827,Z6311,Z1827,Z1827⟩,⟨(R u112 Z2478 112),(R Z7040 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3500,Z7608,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z285,Z3860,(R Z7846 u118 118),Z285⟩,⟨(R u96 Z1236 96),Z5574,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2045 48),Z6600,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2837,(R (R Z7267 u74 74) u118 118),Z2837,Z2837⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4861,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1440 96),Z5852,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2228,(R Z6820 u85 85),Z2228,Z2228⟩,⟨Z3075,Z7404,Z3075,Z3075⟩⟩,⟨⟨Z705,Z5110,Z705,Z705⟩,⟨(R u32 Z1642 32),Z6130,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2351 48),Z6952,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7524,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1018,Z5299,Z1018,Z1018⟩,⟨Z1866,(R Z6356 u85 85),Z1866,Z1866⟩,⟨(R u50 (R u49 Z2527 49) 50),Z7085,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3564,(R (R Z7647 u85 85) u118 118),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3656,(R Z7672 u85 85),(R Z87 u74 74)⟩,⟨Z1133,Z5423,Z1133,Z1133⟩,⟨Z1950,Z6412,Z1950,Z1950⟩,⟨(R u116 Z2671 116),(R Z7132 u118 118),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z310,Z3886,Z310,Z310⟩,⟨Z1307,Z5686,Z1307,Z1307⟩,⟨Z2110,(R Z6688 u118 118),Z2110,Z2110⟩,⟨(R u113 (R u89 Z2939 89) 113),Z7311,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨(R Z563 u67 67),Z4969,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1520 32),Z5958,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2269 112),Z6882,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3146,(R Z7432 u85 85),Z3146,Z3146⟩⟩,⟨⟨Z765,Z5173,Z765,Z765⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6214 u74 74) u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2408 48),(R Z6980 u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3394,Z7548,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z185,Z3724,(R Z7749 u118 118),Z185⟩,⟨Z1168,Z5501,Z1168,Z1168⟩,⟨Z1990,(R Z6464 u85 85),Z1990,Z1990⟩,⟨Z2749,(R (R Z7203 u74 74) u85 85),Z2749,Z2749⟩⟩,⟨⟨Z366,Z4652,Z366,Z366⟩,⟨Z1380,Z5733,Z1380,Z1380⟩,⟨Z2159,Z6723,Z2159,Z2159⟩,⟨(R Z2994 u114 114),(R Z7336 u85 85),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z618,Z5043,Z618,Z618⟩,⟨(R u96 Z1558 96),Z6040,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2311,(R Z6910 u74 74),Z2311,Z2311⟩,⟨Z3182,Z7464,Z3182,Z3182⟩⟩,⟨⟨Z883,Z5224,Z883,Z883⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6280,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2458 48),Z7013,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3451,(R Z7592 u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z3829,Z7796,(R u5 (R u1 Z212 1) 5)⟩,⟨(R u32 Z1206 32),Z5543,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2022,(R Z6552 u118 118),Z2022,Z2022⟩,⟨Z2817,(R (R Z7234 u74 74) u85 85),Z2817,Z2817⟩⟩,⟨⟨(R u65 Z443 65),Z4779,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1404,Z5807,Z1404,Z1404⟩,⟨Z2204,Z6796,Z2204,Z2204⟩,⟨Z3035,(R Z7388 u118 118),Z3035,Z3035⟩⟩,⟨⟨(R Z669 u69 69),Z5068,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1603 96),Z6090,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2338,Z6936,Z2338,Z2338⟩,⟨Z3248,Z7499,Z3248,Z3248⟩⟩,⟨⟨(R Z984 u81 81),Z5262,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u116 Z1847 116),Z6322,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u112 Z2482 112),Z7058,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3506,Z7616,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z289,Z3864,Z289,Z289⟩,⟨(R u96 Z1244 96),Z5580,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2058 112),Z6616,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2862 u52 52),(R (R Z7283 u74 74) u118 118),(R Z2862 u52 52),(R Z2862 u52 52)⟩⟩,⟨⟨Z519,Z4883,Z519,Z519⟩,⟨(R u96 Z1450 96),Z5862,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2232,(R Z6826 u85 85),Z2232,Z2232⟩,⟨(R u116 Z3086 116),Z7410,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R Z720 u74 74),Z5128,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1646 96),Z6140,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2362 48),Z6957,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7529,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u116 Z1024 116),Z5305,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1899,Z6368,Z1899,Z1899⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z7090 u118 118),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3613,(R Z7651 u85 85),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3677,(R (R Z7681 u85 85) u118 118),Z161⟩,⟨(R (R Z1144 u85 85) u118 118),Z5455,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1957,Z6424,Z1957,Z1957⟩,⟨(R u116 (R Z2675 u114 114) 116),Z7149,(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩⟩,⟨⟨Z334,Z4172,Z334,Z334⟩,⟨Z1333,Z5696,Z1333,Z1333⟩,⟨Z2130,Z6700,Z2130,Z2130⟩,⟨Z2959,Z7318,Z2959,Z2959⟩⟩,⟨⟨Z568,Z4981,Z568,Z568⟩,⟨(R u32 Z1530 32),Z5976,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2279 112),Z6888,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3153,Z7446,Z3153,Z3153⟩⟩,⟨⟨Z773,Z5184,Z773,Z773⟩,⟨(R (R Z1734 u2 2) u33 33),Z6238,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2428 112),Z6994,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3412,(R Z7559 u118 118),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3760,(R Z7761 u118 118),(R Z189 u67 67)⟩,⟨Z1184,Z5511,Z1184,Z1184⟩,⟨Z2001,(R (R Z6476 u85 85) u118 118),Z2001,Z2001⟩,⟨(R Z2758 u53 53),(R (R Z7210 u74 74) u118 118),(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨Z377,Z4741,Z377,Z377⟩,⟨(R u89 Z1388 89),Z5745,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2167,Z6729,Z2167,Z2167⟩,⟨Z2999,(R Z7341 u85 85),Z2999,Z2999⟩⟩,⟨⟨Z628,Z5056,Z628,Z628⟩,⟨(R u32 Z1574 32),Z6048,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2315,(R Z6916 u74 74),Z2315,Z2315⟩,⟨Z3203,Z7471,Z3203,Z3203⟩⟩,⟨⟨Z926,Z5234,Z926,Z926⟩,⟨Z1812,Z6290,Z1812,Z1812⟩,⟨(R u48 Z2467 48),Z7018,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3456,Z7597,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u5 Z249 5),Z3852,(R Z7809 u118 118),(R u5 Z249 5)⟩,⟨(R u32 Z1215 32),Z5558,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2026,Z6563,Z2026,Z2026⟩,⟨Z2823,(R Z7249 u74 74),Z2823,Z2823⟩⟩,⟨⟨(R u65 Z450 65),Z4804,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1414 32),Z5816,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2217,(R Z6801 u118 118),Z2217,Z2217⟩,⟨Z3044,Z7392,Z3044,Z3044⟩⟩,⟨⟨Z677,Z5072,Z677,Z677⟩,⟨(R u96 Z1607 96),Z6108,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2342,Z6942,Z2342,Z2342⟩,⟨Z3258,(R Z7505 u85 85),Z3258,Z3258⟩⟩,⟨⟨Z989,Z5266,Z989,Z989⟩,⟨(R u116 Z1852 116),Z6336,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u112 Z2487 112),(R Z7070 u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3514,(R Z7625 u118 118),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z293,Z3873,Z293,Z293⟩,⟨(R u89 Z1281 89),Z5586,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2067 112),(R Z6634 u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u116 Z2873 116),(R Z7291 u74 74),(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4903,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1457 96),Z5868,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2237,(R Z6843 u118 118),Z2237,Z2237⟩,⟨Z3101,Z7415,Z3101,Z3101⟩⟩,⟨⟨Z735,Z5142,Z735,Z735⟩,⟨(R u96 Z1650 96),Z6156,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2376 112),Z6962,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3331,(R Z7534 u118 118),Z3331,Z3331⟩⟩,⟨⟨Z1029,Z5333,Z1029,Z1029⟩,⟨Z1918,(R Z6382 u118 118),Z1918,Z1918⟩,⟨(R u116 (R u113 Z2604 113) 116),Z7094,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,⟨Z3617,(R Z7657 u85 85),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),Z3642,(R Z7664 u85 85),(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨(R (R Z1064 u17 17) u53 53),Z5368,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1924,Z6392,Z1924,Z1924⟩,⟨(R u113 Z2615 113),Z7104,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z298 u69 69),Z3878,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u89 Z1292 89),Z5642,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R u112 Z2076 112),Z6652,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2927 113),Z7299,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z545,Z4926,Z545,Z545⟩,⟨Z1486,Z5883,Z1486,Z1486⟩,⟨(R u48 Z2248 48),(R Z6864 u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3121,(R Z7424 u85 85),Z3121,Z3121⟩⟩,⟨⟨Z740,Z5147,Z740,Z740⟩,⟨(R u96 Z1655 96),(R Z6176 u74 74),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2387 112),(R Z6972 u85 85),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3341,Z7539,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z178,Z3703,Z7738,Z178⟩,⟨Z1149,Z5478,Z1149,Z1149⟩,⟨(R Z1974 u118 118),Z6446,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u113 Z2718 113),(R Z7188 u74 74),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4492,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u89 Z1342 89),Z5707,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2136,(R Z6714 u74 74),Z2136,Z2136⟩,⟨Z2978,Z7325,Z2978,Z2978⟩⟩,⟨⟨Z600,Z5007,Z600,Z600⟩,⟨(R u32 Z1535 32),(R Z6012 u118 118),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2287 112),Z6899,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3158,Z7453,Z3158,Z3158⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5194,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1759 u114 114),Z6256,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2433 112),Z7000,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3428,(R Z7570 u85 85),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z3813,(R Z7771 u118 118),(R u5 (R u1 Z199 1) 5)⟩,⟨(R Z1195 u85 85),Z5534,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2013,(R Z6492 u85 85),Z2013,Z2013⟩,⟨Z2807,(R (R Z7222 u74 74) u118 118),Z2807,Z2807⟩⟩,⟨⟨Z383,Z4757,Z383,Z383⟩,⟨(R u89 Z1397 89),Z5760,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R Z2184 u74 74),(R Z6781 u85 85),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7360,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z650,Z5061,Z650,Z650⟩,⟨(R u32 Z1580 32),Z6062,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2331,Z6924,Z2331,Z2331⟩,⟨Z3211,(R Z7489 u85 85),Z3211,Z3211⟩⟩,⟨⟨Z936,Z5252,Z936,Z936⟩,⟨Z1818,(R Z6302 u85 85),Z1818,Z1818⟩,⟨(R u112 Z2475 112),(R Z7030 u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3465,Z7603,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z263,Z3857,(R Z7825 u118 118),Z263⟩,⟨(R u96 Z1229 96),Z5564,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2038 48),Z6590,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2834,(R Z7256 u74 74),Z2834,Z2834⟩⟩,⟨⟨Z478,Z4848,Z478,Z478⟩,⟨(R u32 Z1430 32),Z5834,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2225,(R Z6813 u118 118),Z2225,Z2225⟩,⟨Z3050,Z7401,Z3050,Z3050⟩⟩,⟨⟨Z694,Z5101,Z694,Z694⟩,⟨(R u32 Z1629 32),Z6120,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2347,Z6949,Z2347,Z2347⟩,⟨Z3264,(R Z7511 u85 85),Z3264,Z3264⟩⟩,⟨⟨(R Z1015 u52 52),Z5287,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u116 Z1860 116),(R Z6353 u85 85),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u113 Z2516 113),Z7079,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3531,(R Z7643 u85 85),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3649,(R Z7669 u85 85),(R u65 Z67 65)⟩,⟨Z1105,Z5414,Z1105,Z1105⟩,⟨Z1937,(R Z6402 u85 85),Z1937,Z1937⟩,⟨(R u116 Z2662 116),(R Z7115 u85 85),(R u116 Z2662 116),(R u116 Z2662 116)⟩⟩,⟨⟨(R u5 Z303 5),Z3883,(R u5 Z303 5),(R u5 Z303 5)⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5671,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6680 u118 118),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u113 (R u89 Z2934 89) 113),Z7304,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨(R Z559 u67 67),Z4945,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u89 Z1505 89),Z5951,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2259 48),(R Z6877 u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3133,(R (R Z7429 u85 85) u118 118),Z3133,Z3133⟩⟩,⟨⟨Z749,Z5160,Z749,Z749⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6196 u74 74),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2404 48),(R (R Z6977 u85 85) u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3363,Z7544,Z3363,Z3363⟩⟩⟩,⟨⟨⟨Z182,Z3710,Z7745,Z182⟩,⟨Z1161,Z5487,Z1161,Z1161⟩,⟨Z1983,(R Z6458 u85 85),Z1983,Z1983⟩,⟨(R u50 Z2745 50),(R (R Z7197 u74 74) u118 118),(R u50 Z2745 50),(R u50 Z2745 50)⟩⟩,⟨⟨Z353,Z4600,Z353,Z353⟩,⟨Z1360,Z5728,Z1360,Z1360⟩,⟨Z2145,(R Z6719 u85 85),Z2145,Z2145⟩,⟨Z2988,(R Z7333 u85 85),Z2988,Z2988⟩⟩,⟨⟨(R Z614 u74 74),Z5028,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1549 96),(R Z6034 u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2306,(R (R Z6905 u74 74) u85 85),Z2306,Z2306⟩,⟨Z3175,Z7458,Z3175,Z3175⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5203,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1765,Z6268,Z1765,Z1765⟩,⟨(R u112 Z2437 112),Z7009,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3436,(R Z7577 u85 85),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z3826,(R Z7789 u118 118),(R u5 (R u1 Z206 1) 5)⟩,⟨Z1199,Z5539,Z1199,Z1199⟩,⟨Z2018,Z6540,Z2018,Z2018⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7230 u74 74) u85 85),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z403,Z4773,Z403,Z403⟩,⟨(R u89 Z1401 89),Z5785,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R Z2188 u74 74),(R Z6788 u118 118),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3030,(R Z7372 u118 118),Z3030,Z3030⟩⟩,⟨⟨(R Z665 u69 69),Z5065,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1600 96),Z6074,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2335,Z6932,Z2335,Z2335⟩,⟨Z3233,Z7494,Z3233,Z3233⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5259,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1844 u52 52),Z6316,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2479 112),(R (R Z7041 u74 74) u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3501,Z7609,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z286,Z3861,Z7850,Z286⟩,⟨(R u96 Z1238 96),Z5575,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2047 48),Z6602,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2838,(R Z7268 u74 74),Z2838,Z2838⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4862,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1444 96),Z5858,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2229,(R Z6821 u85 85),Z2229,Z2229⟩,⟨(R Z3077 u52 52),(R Z7406 u118 118),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z706,Z5117,Z706,Z706⟩,⟨(R u96 Z1643 96),Z6132,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2352 48),(R Z6954 u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7526 u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u116 Z1019 116),Z5302,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1871,Z6362,Z1871,Z1871⟩,⟨(R u50 (R u49 Z2528 49) 50),Z7086,(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,⟨Z3566,(R Z7648 u85 85),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3666,(R (R Z7678 u85 85) u118 118),Z141⟩,⟨Z1138,Z5427,Z1138,Z1138⟩,⟨Z1951,Z6414,Z1951,Z1951⟩,⟨(R u116 Z2672 116),Z7134,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨(R u5 Z315 5),Z4028,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨Z1327,Z5692,Z1327,Z1327⟩,⟨Z2113,Z6692,Z2113,Z2113⟩,⟨Z2946,Z7312,Z2946,Z2946⟩⟩,⟨⟨(R Z564 u67 67),Z4971,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1521 32),(R Z5964 u74 74),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2273 112),(R Z6884 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3147,(R Z7433 u85 85),Z3147,Z3147⟩⟩,⟨⟨Z767,Z5177,Z767,Z767⟩,⟨Z1712,(R (R Z6216 u74 74) u118 118),Z1712,Z1712⟩,⟨(R u48 Z2409 48),(R Z6981 u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3395,Z7551,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z186,Z3756,Z7751,Z186⟩,⟨Z1173,Z5502,Z1173,Z1173⟩,⟨Z1993,(R Z6466 u85 85),Z1993,Z1993⟩,⟨Z2750,(R Z7205 u74 74),Z2750,Z2750⟩⟩,⟨⟨Z372,Z4676,Z372,Z372⟩,⟨(R Z1381 u25 25),Z5738,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2162,Z6724,Z2162,Z2162⟩,⟨(R Z2996 u114 114),(R (R Z7338 u85 85) u118 118),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R u5 Z620 5),Z5046,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u96 Z1559 96),Z6042,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2312,(R (R Z6912 u74 74) u118 118),Z2312,Z2312⟩,⟨Z3184,Z7465,Z3184,Z3184⟩⟩,⟨⟨Z920,Z5227,Z920,Z920⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6282,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2461 48),Z7014,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3452,Z7593,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z3830,(R Z7798 u118 118),(R u5 (R u1 Z213 1) 5)⟩,⟨(R u32 Z1209 32),Z5547,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2023,Z6554,Z2023,Z2023⟩,⟨Z2818,(R (R Z7235 u74 74) u85 85),Z2818,Z2818⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z4785,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨Z1405,Z5809,Z1405,Z1405⟩,⟨Z2205,Z6797,Z2205,Z2205⟩,⟨Z3037,(R Z7389 u118 118),Z3037,Z3037⟩⟩,⟨⟨(R Z670 u69 69),Z5069,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1604 96),Z6092,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2339,Z6937,Z2339,Z2339⟩,⟨Z3250,(R Z7502 u85 85),Z3250,Z3250⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5263,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1848,Z6324,Z1848,Z1848⟩,⟨(R u112 Z2483 112),(R Z7063 u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3509,Z7617,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z290,Z3866,Z290,Z290⟩,⟨(R u96 Z1245 96),Z5582,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2061 112),Z6620,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2865 u52 52),(R (R Z7284 u74 74) u118 118),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z522,Z4884,Z522,Z522⟩,⟨(R u96 Z1451 96),Z5864,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2233,(R Z6827 u85 85),Z2233,Z2233⟩,⟨(R u116 Z3087 116),(R Z7411 u85 85),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z721,Z5133,Z721,Z721⟩,⟨(R u96 Z1647 96),Z6142,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2363 48),Z6958,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7530,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u116 Z1025 116),Z5306,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1900,Z6370,Z1900,Z1900⟩,⟨(R u50 (R u49 Z2532 49) 50),Z7091,(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,⟨Z3614,(R Z7652 u85 85),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3688,(R Z7685 u85 85),(R (R Z162 u2 2) u3 3)⟩,⟨(R (R Z1145 u85 85) u118 118),Z5459,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1959,(R Z6432 u118 118),Z1959,Z1959⟩,⟨(R u116 (R Z2676 u114 114) 116),(R Z7153 u118 118),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩⟩,⟨⟨Z335,Z4212,Z335,Z335⟩,⟨(R u89 Z1335 89),Z5697,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2131,Z6704,Z2131,Z2131⟩,⟨(R u50 Z2961 50),Z7319,(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨Z569,Z4992,Z569,Z569⟩,⟨(R u32 Z1531 32),(R Z5982 u85 85),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2280 112),(R Z6889 u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3154,(R Z7448 u118 118),Z3154,Z3154⟩⟩,⟨⟨Z774,Z5185,Z774,Z774⟩,⟨Z1749,Z6244,Z1749,Z1749⟩,⟨(R u112 Z2429 112),(R Z6996 u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3418,(R Z7560 u118 118),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3761,(R Z7762 u118 118),(R Z190 u67 67)⟩,⟨Z1191,Z5513,Z1191,Z1191⟩,⟨Z2004,(R Z6480 u85 85),Z2004,Z2004⟩,⟨Z2787,(R Z7212 u74 74),Z2787,Z2787⟩⟩,⟨⟨Z378,Z4745,Z378,Z378⟩,⟨(R u89 Z1389 89),Z5746,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2168,Z6734,Z2168,Z2168⟩,⟨Z3005,(R Z7342 u85 85),Z3005,Z3005⟩⟩,⟨⟨(R u5 Z633 5),Z5057,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u32 Z1575 32),Z6050,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2326,Z6917,Z2326,Z2326⟩,⟨(R Z3205 u118 118),Z7472,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5236,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R Z1813 u67 67),Z6292,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u48 Z2471 48),Z7019,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3460,Z7598,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u5 Z251 5),Z3853,(R Z7810 u118 118),(R u5 Z251 5)⟩,⟨(R u32 Z1216 32),Z5559,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2027,Z6570,Z2027,Z2027⟩,⟨Z2827,(R (R Z7252 u74 74) u118 118),Z2827,Z2827⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4812,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u32 Z1419 32),Z5827,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2218,Z6804,Z2218,Z2218⟩,⟨Z3046,Z7394,Z3046,Z3046⟩⟩,⟨⟨Z678,Z5078,Z678,Z678⟩,⟨(R u96 Z1608 96),Z6112,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2343,Z6943,Z2343,Z2343⟩,⟨Z3259,(R (R Z7507 u85 85) u118 118),Z3259,Z3259⟩⟩,⟨⟨Z992,Z5267,Z992,Z992⟩,⟨(R u116 Z1854 116),Z6340,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2511 113),Z7072,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3519,(R Z7626 u118 118),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3874,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u89 Z1283 89),Z5597,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R u112 Z2070 112),(R Z6636 u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u116 Z2885 116),Z7293,(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4904,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1458 96),Z5870,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2238,Z6845,Z2238,Z2238⟩,⟨Z3105,Z7416,Z3105,Z3105⟩⟩,⟨⟨Z736,Z5143,Z736,Z736⟩,⟨(R u96 Z1651 96),Z6162,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2377 112),Z6963,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3333,Z7535,Z3333,Z3333⟩⟩,⟨⟨(R u116 Z1030 116),Z5342,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R Z1919 u69 69),(R Z6384 u118 118),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R Z7095 u85 85),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,⟨Z3618,(R Z7658 u85 85),Z3618,Z3618⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32337 ok32337)
