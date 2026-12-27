import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s32334 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3359007) (lf 1106053) (lf 1106053)) (node (lf 8117288054694580748428) (lf 9150566931048665137180) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1548465) (lf 1062938032812687382) (lf 1548465) (lf 1548465)) (lf 8523603999)) (node (node (lf 1155085) (lf 3408225) (lf 1155085) (lf 1155085)) (node (lf 819750800968704134) (lf 8855364989270316662824) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 119310502125705) (lf 1044942876494856260) (lf 119310502125705) (lf 119310502125705)) (lf 1621357445551554600)) (node (node (lf 97316511015049) (lf 1135017070347386952) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879702695) (lf 9372026963314640552008) (lf 11879702695) (lf 11879702695)) (node (lf 100949364644900102929465358) (lf 107761669537806) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1974385)) (node (node (lf 7896026205551489900678) (lf 7895963151853741735960) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16711622837) (lf 1157516373094875148) (lf 16711622837) (lf 16711622837)) (node (lf 122609976533143) (lf 108862791794726) (lf 122609976533143) (lf 122609976533143)) (lf 1711438235534327868))) (node (node (node (lf 13221798021) (lf 3424553) (lf 13221798021) (lf 13221798021)) (node (lf 86441664369572614550798350) (lf 6862999530218191224862) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 178125984563269) (lf 1157552657918656538) (lf 178125984563269) (lf 178125984563269)) (lf 761937)) (node (node (lf 112711552835717) (lf 3244399) (lf 112711552835717) (lf 112711552835717)) (node (lf 128104447402149) (lf 9371765740242601426990) (lf 128104447402149) (lf 128104447402149)) (node (lf 50033081294923) (lf 137452510781514) (lf 50033081294923) (lf 50033081294923)) (lf 9150666052579047833768)) (node (node (lf 1243039680132481045) (lf 6198808649475800924176) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 3288703017) (lf 9372081009808703979598) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125265038) (lf 107762072190996) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 9445818463007429755056)) (node (node (lf 119309428007061) (lf 9372080980121890029592) (lf 119309428007061) (lf 119309428007061)) (node (lf 4094074925) (lf 725160913396727822) (lf 4094074925) (lf 4094074925)) (node (lf 16711885013) (lf 130855172161606) (lf 16711885013) (lf 16711885013)) (lf 17114587327))) (node (node (node (lf 40134926016521) (lf 3522881) (lf 40134926016521) (lf 40134926016521)) (node (lf 270365) (lf 8043681222930297585694) (lf 270365) (lf 270365)) (node (lf 47834058006599) (lf 17248337958) (lf 47834058006599) (lf 47834058006599)) (lf 9445732885817342951584)) (node (node (lf 5301854223) (lf 3187075) (lf 5301854223) (lf 5301854223)) (node (lf 12550791341) (lf 9372026952319524274228) (lf 12550791341) (lf 12550791341)) (node (lf 100344237589254090412032012) (lf 107761266884616) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 139104127590605)) (node (node (lf 117110136283269) (lf 7379481334988652527632) (lf 117110136283269) (lf 117110136283269)) (node (lf 1482805) (lf 141302814277665) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 111060741341206) (lf 14027432081) (lf 14027432081)) (lf 16711868599)) (node (node (lf 6107389979) (lf 9371657643955939688476) (lf 6107389979) (lf 6107389979)) (node (lf 4228341807) (lf 1157552657113350158) (lf 4228341807) (lf 4228341807)) (lf 1126021967399051466) (lf 3416479))) (node (node (node (lf 110511187435657) (lf 3162443) (lf 110511187435657) (lf 110511187435657)) (node (lf 99517145063557) (lf 8855220874082240544808) (lf 99517145063557) (lf 99517145063557)) (node (lf 1646665) (lf 17248600134) (lf 1646665) (lf 1646665)) (lf 1908967)) (node (node (lf 927837191354310790) (lf 878288799225069596) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 15906218149) (lf 8043708259921224646714) (lf 15906218149) (lf 15906218149)) (node (lf 130305886822541) (lf 7453223273088327909388) (lf 130305886822541) (lf 130305886822541)) (lf 1648379043718479918)) (node (node (lf 118207768879251) (lf 9372062961325334003728) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819292311) (lf 891801246032773128) (lf 12819292311) (lf 12819292311)) (node (lf 14564368533) (lf 8560172040397571784730) (lf 14564368533) (lf 14564368533)) (lf 2040025)) (node (node (lf 33537051025429) (lf 8043600157037493141532) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325151) (lf 1157554856539291668) (lf 17114325151) (lf 17114325151)) (lf 14832853205) (lf 3522833)))) (node (node (node (node (lf 1597575) (lf 3178789) (lf 1597575) (lf 1597575)) (node (lf 17044242358287) (lf 9372062967922403770396) (lf 17044242358287) (lf 17044242358287)) (node (lf 1515681) (lf 137449759227926) (lf 1515681) (lf 1515681)) (lf 14967070879)) (node (node (lf 3020136461) (lf 3514795) (lf 3020136461) (lf 3020136461)) (node (lf 1384489) (lf 9298275998224501112872) (lf 1384489) (lf 1384489)) (node (lf 128107668906181) (lf 137452108128324) (lf 128107668906181) (lf 128107668906181)) (lf 128108608430249)) (node (node (lf 7674638256168252850316) (lf 963886881576763476) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819226791) (lf 9298086866831360507980) (lf 12819226791) (lf 12819226791)) (node (lf 114912858267791) (lf 129751902421006) (lf 114912858267791) (lf 114912858267791)) (lf 111225898279995991999184944)) (node (node (lf 31337759301641) (lf 7379517368183718068248) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685107355) (lf 17248124940) (lf 12685107355) (lf 12685107355)) (node (lf 1777753) (lf 130853024677926) (lf 1777753) (lf 1777753)) (lf 16980599005))) (node (node (node (lf 11208302727) (lf 3457325) (lf 11208302727) (lf 11208302727)) (node (lf 105014032031887) (lf 7379517371482252951582) (lf 105014032031887) (lf 105014032031887)) (node (lf 125907840344261) (lf 137449759260698) (lf 125907840344261) (lf 125907840344261)) (lf 1827025)) (node (node (lf 918828891648401540) (lf 3441009) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318121808009) (lf 8855355985369596788782) (lf 97318121808009) (lf 97318121808009)) (node (lf 120410416455883) (lf 137454524047464) (lf 120410416455883) (lf 120410416455883)) (lf 68727060930605)) (node (node (lf 117108257235091) (lf 9371648630159615164432) (lf 117108257235091) (lf 117108257235091)) (node (lf 7583703081) (lf 9372026971011221946454) (lf 7583703081) (lf 7583703081)) (node (lf 5436448841) (lf 129752305074196) (lf 5436448841) (lf 5436448841)) (lf 16980418741)) (node (node (lf 7969822190145161576584) (lf 6641539521041959993372) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107757) (lf 725164211931660302) (lf 8389107757) (lf 8389107757)) (node (lf 16711884953) (lf 130855440597066) (lf 16711884953) (lf 16711884953)) (lf 1056893))) (node (node (node (lf 84122371432583) (lf 3227973) (lf 84122371432583) (lf 84122371432583)) (node (lf 1319069) (lf 8043708244528061857822) (lf 1319069) (lf 1319069)) (node (lf 118211393167559) (lf 909818394999078950) (lf 118211393167559) (lf 118211393167559)) (lf 15436906690)) (node (node (lf 96216999387271) (lf 3416479) (lf 96216999387271) (lf 96216999387271)) (node (lf 1523886) (lf 9371846809433940754486) (lf 1523886) (lf 1523886)) (node (lf 130306155323595) (lf 129751499767816) (lf 130306155323595) (lf 130306155323595)) (lf 1135039063399366860)) (node (node (lf 7822230218758660702340) (lf 9371765723749927010320) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12416622741) (lf 725157614459142152) (lf 12416622741) (lf 12416622741)) (node (lf 6107619413) (lf 16778444822) (lf 6107619413) (lf 6107619413)) (lf 139654621610198)) (node (node (lf 120407060603027) (lf 9371702679952213475356) (lf 120407060603027) (lf 120407060603027)) (node (lf 8523341879) (lf 725162013311025172) (lf 8523341879) (lf 8523341879)) (lf 1126021967331803290) (lf 3547567))) (node (node (node (lf 7379382255801213173892) (lf 3391821) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1026915284316102788) (lf 9371765736944066543656) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 57729796874311) (lf 17248632906) (lf 57729796874311) (lf 57729796874311)) (lf 16040911047)) (node (node (lf 44531361898509) (lf 981891931620196380) (lf 44531361898509) (lf 44531361898509)) (node (lf 97318390243469) (lf 9298140900131284402234) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707800064226900869260) (lf 111060070252556) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 132507192058031)) (node (node (lf 100615582834823) (lf 6862891440528599253016) (lf 100615582834823) (lf 100615582834823)) (node (lf 8120639543) (lf 1157554855733985288) (lf 8120639543) (lf 8120639543)) (node (lf 14295802005) (lf 8781397866791225835556) (lf 14295802005) (lf 14295802005)) (lf 140204713140443)) (node (node (lf 51129237020685) (lf 9150422815860589019164) (lf 51129237020685) (lf 51129237020685)) (node (lf 516145) (lf 738678859641421846) (lf 516145) (lf 516145)) (lf 14832804045) (lf 3326231)))) (node (node (node (node (lf 10000343173) (lf 3309861) (lf 10000343173) (lf 10000343173)) (node (lf 52228882915343) (lf 7379454321087469649950) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105505) (lf 10805788698) (lf 2105505) (lf 2105505)) (lf 17114587343)) (node (node (lf 42334217707533) (lf 3228009) (lf 42334217707533) (lf 42334217707533)) (node (lf 57727112241161) (lf 8043618180232095678508) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906121) (lf 1157552660871446598) (lf 128107668906121) (lf 128107668906121)) (lf 136905372803273)) (node (node (lf 10403094675) (lf 1144052856904466556) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 9372026965513663807564) (lf 16040583343) (lf 16040583343)) (node (lf 131406606491851) (lf 5682272796012252938260) (lf 131406606491851) (lf 131406606491851)) (lf 132507192107185)) (node (node (lf 84628054252200188107194376) (lf 7822320290746845429784) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16845889723) (lf 909815644810723340) (lf 16845889723) (lf 16845889723)) (node (lf 8120901705) (lf 111063828348996) (lf 8120901705) (lf 8120901705)) (lf 1720445434923434046))) (node (node (node (lf 13355835527) (lf 3391797) (lf 13355835527) (lf 13355835527)) (node (lf 122606218043535) (lf 7822257243650597011486) (lf 122606218043535) (lf 122606218043535)) (node (lf 117111747289221) (lf 882795697723179044) (lf 117111747289221) (lf 117111747289221)) (lf 1810641)) (node (node (lf 1171471) (lf 3252619) (lf 1171471) (lf 1171471)) (node (lf 128104447385737) (lf 9372026949020989390894) (lf 128104447385737) (lf 128104447385737)) (node (lf 119860593516738) (lf 76974940848136) (lf 119860593516738) (lf 119860593516738)) (lf 1639378441600868396)) (node (node (lf 99516339658901) (lf 7600770206279531741200) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702673) (lf 9298276037806919712880) (lf 11879702673) (lf 11879702673)) (node (lf 5436416017) (lf 1125984579304505366) (lf 5436416017) (lf 5436416017)) (lf 138555109834932)) (node (node (lf 32437673631771) (lf 7526983236581629083676) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107357) (lf 17248141326) (lf 12685107357) (lf 12685107357)) (node (lf 6107521051) (lf 16779116648) (lf 6107521051) (lf 6107521051)) (lf 2105597))) (node (node (node (lf 110511187370119) (lf 3162439) (lf 110511187370119) (lf 110511187370119)) (node (lf 29140078370853) (lf 9150566932148176764958) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023109831) (lf 1157554857747251238) (lf 127008023109831) (lf 127008023109831)) (lf 15638241445)) (node (node (lf 96217938911367) (lf 3539325) (lf 96217938911367) (lf 96217938911367)) (node (lf 11068532865974057410572) (lf 9371900852629469298742) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 112713566560397) (lf 78074720927756) (lf 112713566560397) (lf 112713566560397)) (lf 1135037413527748780)) (node (node (lf 30238650343447) (lf 7896107262643771342864) (lf 30238650343447) (lf 30238650343447)) (node (lf 846777897163456660) (lf 725162012505718792) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 185823505596500) (lf 1125991176642805786) (lf 185823505596500) (lf 185823505596500)) (lf 139653413519542)) (node (node (lf 120409073901723) (lf 9371720694350722990108) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325103) (lf 747686058761961492) (lf 12819325103) (lf 12819325103)) (lf 8389369947) (lf 3293449))) (node (node (node (lf 7379454317793767399556) (lf 3359055) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1324087980348211239) (lf 7822320299542938452008) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 99135754527527676485877768) (lf 17248911468) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15503777959)) (node (node (lf 82208726765350394861289480) (lf 1135014319756378152) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 130303739076749) (lf 8855355999663247949896) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 16778362892) (lf 1695823) (lf 1695823)) (lf 140203773452463)) (node (node (lf 118208171532435) (lf 6198817661073102192664) (lf 118208171532435) (lf 118208171532435)) (node (lf 8120639529) (lf 141304022499336) (lf 8120639529) (lf 8120639529)) (node (lf 5973401623) (lf 127554355527716) (lf 5973401623) (lf 5973401623)) (lf 139654890217690)) (node (node (lf 85837127663781805736280076) (lf 7822320292945868685340) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1056825) (lf 10805755926) (lf 1056825) (lf 1056825)) (lf 14832738461) (lf 3490073)))) (node (node (node (node (lf 11074117765) (lf 3227943) (lf 11074117765) (lf 11074117765)) (node (lf 52231030431767) (lf 8043555122140730982430) (lf 52231030431767) (lf 52231030431767)) (node (lf 1663171) (lf 891801247240732698) (lf 1663171) (lf 1663171)) (lf 778333)) (node (node (lf 95118293082253) (lf 3244397) (lf 95118293082253) (lf 95118293082253)) (node (lf 89464347826477860678565896) (lf 9372026947921477763116) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8560262138234951729288) (lf 137452242346054) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 9150666052579048063176)) (node (node (lf 29139004497941) (lf 7379382255796850196496) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781505959783715618958) (lf 9150666037728258162766) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405532684431) (lf 1125984579170287636) (lf 131405532684431) (lf 131405532684431)) (lf 9445818464107210014928)) (node (node (lf 101715094462601) (lf 9371864807339775852568) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094124085) (lf 1157554856002420748) (lf 4094124085) (lf 4094124085)) (node (lf 14564384969) (lf 16778821700) (lf 14564384969) (lf 14564384969)) (lf 17114816735))) (node (node (node (lf 7305658333200028598407) (lf 3408193) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8191210140627843104910) (lf 9297996769550045495326) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8412634141899923931268) (lf 1157554857613033508) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2105561)) (node (node (lf 25840603766799) (lf 3449251) (lf 25840603766799) (lf 25840603766799)) (node (lf 8560081976655523119240) (lf 8043618184630142189620) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 59928551710733) (lf 84671522357256) (lf 59928551710733) (lf 59928551710733)) (lf 132507057823917)) (node (node (lf 117110136316053) (lf 7379454313390888255504) (lf 117110136316053) (lf 117110136316053)) (node (lf 16174686381) (lf 141296371245064) (lf 16174686381) (lf 16174686381)) (node (lf 16174948559) (lf 8781388851895389683734) (lf 16174948559) (lf 16174948559)) (lf 17114800359)) (node (node (lf 50031738724379) (lf 8043492070646436053020) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091061) (lf 1157533965415399438) (lf 16980091061) (lf 16980091061)) (lf 138003676356811) (lf 3219847))) (node (node (node (lf 92919001325701) (lf 3293511) (lf 92919001325701) (lf 92919001325701)) (node (lf 160532187676709) (lf 9372080983420424912926) (lf 160532187676709) (lf 160532187676709)) (node (lf 7896134315035445444742) (lf 13154656324) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1876165)) (node (node (lf 783713206245908614) (lf 3539327) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11879686285) (lf 9372062982216054931510) (lf 11879686285) (lf 11879686285)) (node (lf 130306155323589) (lf 82472767504396) (lf 130306155323589) (lf 130306155323589)) (lf 62129856700463)) (node (node (lf 1252047977422454807) (lf 9298077826646756917264) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 101717107859607) (lf 10805641224) (lf 101717107859607) (lf 101717107859607)) (node (lf 5704818709) (lf 127553684439066) (lf 5704818709) (lf 5704818709)) (lf 1693423836756377656)) (node (node (lf 981886983818403986) (lf 8043591149838238384156) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12819292319) (lf 891801246838079508) (lf 12819292319) (lf 12819292319)) (lf 6241820701) (lf 3408145))) (node (node (node (lf 221199) (lf 3391829) (lf 221199) (lf 221199)) (node (lf 100617059377319) (lf 9371846801737359360040) (lf 100617059377319) (lf 100617059377319)) (node (lf 128106595147973) (lf 2105594) (lf 128106595147973) (lf 128106595147973)) (lf 62129453998121)) (node (node (lf 82209907429036952849055752) (lf 981891933230809140) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 61027123585063) (lf 9150512912042392404040) (lf 61027123585063) (lf 61027123585063)) (node (lf 61028197556239) (lf 82472901722126) (lf 61028197556239) (lf 61028197556239)) (lf 1144046262788341934)) (node (node (lf 6715326495144419672198) (lf 7895918115857467949080) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416639129) (lf 725162012774154252) (lf 12416639129) (lf 12416639129)) (node (lf 14564384967) (lf 1126008769500200996) (lf 14564384967) (lf 14564384967)) (lf 139654822838458)) (node (node (lf 121506572230797) (lf 9371864809538799108124) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564849) (lf 909815645481811990) (lf 1564849) (lf 1564849)) (lf 6376087583) (lf 3440925))))) (node (node (node (node (node (lf 1204357) (lf 3408159) (lf 1204357) (lf 1204357)) (node (lf 8117414157133615939732) (lf 9298140883638609985564) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1548449) (lf 1157554856673509398) (lf 1548449) (lf 1548449)) (lf 14967070935)) (node (node (lf 1946296333) (lf 3440993) (lf 1946296333) (lf 1946296333)) (node (lf 1035923583082487942) (lf 9150512894450206359592) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 128106595147913) (lf 1157552660737228868) (lf 128106595147913) (lf 128106595147913)) (lf 1621361843598065704)) (node (node (lf 114908697059465) (lf 1080976073842098252) (lf 114908697059465) (lf 114908697059465)) (node (lf 11879702671) (lf 9298276015816687157320) (lf 11879702671) (lf 11879702671)) (node (lf 114912858300615) (lf 108861181181966) (lf 114912858300615) (lf 114912858300615)) (lf 62129856946281)) (node (node (lf 7896026205551422750854) (lf 9371702677753190219800) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416524441) (lf 9395511308) (lf 12416524441) (lf 12416524441)) (node (lf 14967038103) (lf 111061815083046) (lf 14967038103) (lf 14967038103)) (lf 14020102025498287898684))) (node (node (node (lf 7231862348606289805445) (lf 3457321) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 86441664369572614550765582) (lf 7379508364282998194206) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 178126521434181) (lf 1062938033081122842) (lf 178126521434181) (lf 178126521434181)) (lf 106390194915959185433296928)) (node (node (lf 112711552966797) (lf 3285391) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318121824393) (lf 8043618181331607306286) (lf 97318121824393) (lf 97318121824393)) (node (lf 6107537483) (lf 141304023040074) (lf 6107537483) (lf 6107537483)) (lf 9150666052578913616040)) (node (node (lf 1243039680132513813) (lf 7379400270195359711248) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 3288702993) (lf 9372026969911710318676) (lf 3288702993) (lf 3288702993)) (node (lf 1712209) (lf 108861583835156) (lf 1712209) (lf 1712209)) (lf 16980582613)) (node (node (lf 119309428007049) (lf 6198817663272125448220) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094074909) (lf 1157506477624295438) (lf 4094074909) (lf 4094074909)) (node (lf 14564368537) (lf 16778838086) (lf 14564368537) (lf 14564368537)) (lf 9445881521099197104318))) (node (node (node (lf 40134926082057) (lf 3547567) (lf 40134926082057) (lf 40134926082057)) (node (lf 270361) (lf 8043699237328807100446) (lf 270361) (lf 270361)) (node (lf 179225630408775) (lf 882796797234806822) (lf 179225630408775) (lf 179225630408775)) (lf 1892581)) (node (node (lf 5301985295) (lf 3219847) (lf 5301985295) (lf 5301985295)) (node (lf 12483674284) (lf 9372080995515052818484) (lf 12483674284) (lf 12483674284)) (node (lf 100344827939109294114947084) (lf 108860778528776) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104127590573)) (node (node (lf 6641530511650192507012) (lf 7822203192758487072784) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11363464596172608667668) (lf 141303082745889) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 16174948553) (lf 127553416003606) (lf 16174948553) (lf 16174948553)) (lf 17114652887)) (node (node (lf 87421711769747) (lf 7379454319987958022172) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228341791) (lf 1157554856136638478) (lf 4228341791) (lf 4228341791)) (lf 999920078253801626) (lf 3449251))) (node (node (node (lf 110512261177481) (lf 3244363) (lf 110512261177481) (lf 110512261177481)) (node (lf 99517413499013) (lf 9150368779262130241576) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964805) (lf 13556596769) (lf 48933166964805) (lf 48933166964805)) (lf 15638257863)) (node (node (lf 1187857) (lf 878304192388087836) (lf 1187857) (lf 1187857)) (node (lf 12684992653) (lf 8043735281518988918842) (lf 12684992653) (lf 12684992653)) (node (lf 130306960629901) (lf 91268860657676) (lf 130306960629901) (lf 130306960629901)) (lf 1648386740299874350)) (node (node (lf 87421443301511) (lf 9372080975723843518480) (lf 87421443301511) (lf 87421443301511)) (node (lf 12282290327) (lf 1157533965012746248) (lf 12282290327) (lf 12282290327)) (node (lf 14832804037) (lf 8707745992987516633114) (lf 14832804037) (lf 14832804037)) (lf 2039993)) (node (node (lf 51129237069845) (lf 9371765730346996776988) (lf 51129237069845) (lf 51129237069845)) (node (lf 9371806279240076607646) (lf 1071945231933227028) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 14832853197) (lf 3277077)))) (node (node (node (node (lf 1597587) (lf 3195173) (lf 1597587) (lf 1597587)) (node (lf 34636696870935) (lf 9372080982320913285148) (lf 34636696870935) (lf 34636696870935)) (node (lf 2105529) (lf 738678859909857306) (lf 2105529) (lf 2105529)) (lf 14967038159)) (node (node (lf 5167620109) (lf 3539297) (lf 5167620109) (lf 5167620109)) (node (lf 22542605918217) (lf 9372062974519473537064) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502109321) (lf 141304022990916) (lf 119310502109321) (lf 119310502109321)) (lf 132506789388489)) (node (node (lf 7674638256168252850312) (lf 1135024766928781398) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11745419407) (lf 8855392030659290234956) (lf 11745419407) (lf 11745419407)) (node (lf 122609439695047) (lf 130851414065166) (lf 122609439695047) (lf 122609439695047)) (lf 111225898279995991998988336)) (node (node (lf 84626873552489231146975240) (lf 7600878297068635340824) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16845873339) (lf 882794047046451212) (lf 16845873339) (lf 16845873339)) (node (lf 8120901719) (lf 16778575910) (lf 8120901719) (lf 8120901719)) (lf 16980598973))) (node (node (node (lf 13355786375) (lf 3506477) (lf 13355786375) (lf 13355786375)) (node (lf 122606218076303) (lf 7600878300367170224158) (lf 122606218076303) (lf 122606218076303)) (node (lf 112713432342661) (lf 747687708901818404) (lf 112713432342661) (lf 112713432342661)) (lf 2105567)) (node (node (lf 918828892453732493) (lf 3457393) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 128104984289445) (lf 9298077843139431333934) (lf 128104984289445) (lf 128104984289445)) (node (lf 981897982156300482) (lf 141304023285864) (lf 981897982156300482) (lf 981897982156300482)) (lf 62129722466349)) (node (node (lf 99516339626131) (lf 6346391609265000529936) (lf 99516339626131) (lf 99516339626131)) (node (lf 7583703057) (lf 9372081014206750490710) (lf 7583703057) (lf 7583703057)) (node (lf 7583965261) (lf 130851816718356) (lf 7583965261) (lf 7583965261)) (lf 15369674933)) (node (node (lf 7969822190145161560200) (lf 6715326497336932417564) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8389107741) (lf 738678859104550926) (lf 8389107741) (lf 8389107741)) (node (lf 1794139) (lf 16778870858) (lf 1794139) (lf 1794139)) (lf 1056889))) (node (node (node (lf 92918464454791) (lf 3260741) (lf 92918464454791) (lf 92918464454791)) (node (lf 1319065) (lf 8043735266125826129950) (lf 1319065) (lf 1319065)) (node (lf 127007486189767) (lf 1044926383820439590) (lf 127007486189767) (lf 127007486189767)) (lf 15906709733)) (node (node (lf 113809185431687) (lf 3441021) (lf 113809185431687) (lf 113809185431687)) (node (lf 1417261) (lf 9371864823832450269238) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 130851011411976) (lf 114912724082829) (lf 114912724082829)) (lf 1135039063399366828)) (node (node (lf 7822230220957683957892) (lf 8043618164838932889616) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103915996881045) (lf 1157503178686709768) (lf 103915996881045) (lf 103915996881045)) (node (lf 712789) (lf 90170288537626) (lf 712789) (lf 712789)) (lf 139654621610166)) (node (node (lf 120409073885339) (lf 6715389547731715719196) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228243487) (lf 725164212334313492) (lf 4228243487) (lf 4228243487)) (lf 1810525) (lf 3383707))) (node (node (node (lf 7379454313395251101828) (lf 3457357) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1026919682362613892) (lf 8043618178033072422952) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 57729259986953) (lf 15570575464) (lf 57729259986953) (lf 57729259986953)) (lf 16040911015)) (node (node (lf 26939175854089) (lf 878304192522305566) (lf 26939175854089) (lf 26939175854089)) (node (lf 130304007577765) (lf 9371927876426256826426) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132620) (lf 127552744914956) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 140203907735759)) (node (node (lf 118207768879239) (lf 7379400274593406222360) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825639449) (lf 1071945231127920648) (lf 3825639449) (lf 3825639449)) (node (lf 990910679573102740) (lf 107763145932836) (lf 990910679573102740) (lf 990910679573102740)) (lf 140204713140411)) (node (node (lf 85835946946058649289785356) (lf 9297996768450533867548) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 499769) (lf 1157515274254319638) (lf 499769) (lf 499769)) (lf 16980353237) (lf 3375385)))) (node (node (node (node (lf 11074084997) (lf 3326245) (lf 11074084997) (lf 11074084997)) (node (lf 52231030431771) (lf 7822176178857304195102) (lf 52231030431771) (lf 52231030431771)) (node (lf 9445588753034933305504) (lf 17248239642) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 14966972575)) (node (node (lf 42334217805837) (lf 3309929) (lf 42334217805837) (lf 42334217805837)) (node (lf 26940786647049) (lf 7822320301741961707564) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443769540) (lf 1062958374515998790) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 136905372803241)) (node (node (lf 10403111059) (lf 5756068777307456864272) (lf 10403111059) (lf 10403111059)) (node (lf 16040452239) (lf 9298276018015710412876) (lf 16040452239) (lf 16040452239)) (node (lf 122609439694991) (lf 82473304375316) (lf 122609439694991) (lf 122609439694991)) (lf 132507192074449)) (node (node (lf 84122774184073) (lf 7896107267041817853976) (lf 84122774184073) (lf 84122774184073)) (node (lf 138001528610971) (lf 1044923633632083980) (lf 138001528610971) (lf 138001528610971)) (node (lf 5973286937) (lf 127556503011396) (lf 5973286937) (lf 5973286937)) (lf 1720445434923302974))) (node (node (node (lf 11208417415) (lf 3424565) (lf 11208417415) (lf 11208417415)) (node (lf 7010483411371519295630) (lf 8043618172535514284062) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 125907840311429) (lf 891802896977936420) (lf 125907840311429) (lf 125907840311429)) (lf 2105565)) (node (node (lf 2080514063) (lf 3375481) (lf 2080514063) (lf 2080514063)) (node (lf 128105521160329) (lf 9298276001523035996206) (lf 128105521160329) (lf 128105521160329)) (node (lf 1679437) (lf 78074452492296) (lf 1679437) (lf 1679437)) (lf 1639371844329504812)) (node (node (lf 117108525703317) (lf 8043492064049366286352) (lf 117108525703317) (lf 117108525703317)) (node (lf 16174686383) (lf 9372063014101892137072) (lf 16174686383) (lf 16174686383)) (node (lf 7583965201) (lf 90170020102166) (lf 7583965201) (lf 7583965201)) (lf 136354744402100)) (node (node (lf 50029859676187) (lf 7600770212876601507868) (lf 50029859676187) (lf 50029859676187)) (node (lf 16980091067) (lf 882794047180668942) (lf 16980091067) (lf 16980091067)) (node (lf 138003542139083) (lf 130857722298476) (lf 138003542139083) (lf 138003542139083)) (lf 2105593))) (node (node (node (lf 110512261111943) (lf 3211591) (lf 110512261111943) (lf 110512261111943)) (node (lf 1315079681447624741) (lf 9298140884738121613342) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 118211393151111) (lf 1071947981584711718) (lf 118211393151111) (lf 118211393151111)) (lf 1941733)) (node (node (lf 113810124955783) (lf 3359103) (lf 113810124955783) (lf 113810124955783)) (node (lf 11068532865973856010252) (lf 9371909859828724056118) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 130306960629963) (lf 7453124193896525578252) (lf 130306960629963) (lf 130306960629963)) (lf 1957999)) (node (node (lf 47830836387863) (lf 8043681215233716191248) (lf 47830836387863) (lf 47830836387863)) (node (lf 1499191) (lf 1157507576733286408) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 107762474844186) (lf 1744981) (lf 1744981)) (lf 2039929)) (node (node (lf 837756402579759250) (lf 7379481341585722294300) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819325087) (lf 1157516373631746068) (lf 12819325087) (lf 12819325087)) (lf 6241869853) (lf 3326217))) (node (node (node (lf 122893) (lf 3162451) (lf 122893) (lf 122893)) (node (lf 161631296618535) (lf 7896107275837910876200) (lf 161631296618535) (lf 161631296618535)) (node (lf 99135754527527676485861384) (lf 15973228654) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1908841)) (node (node (lf 82209907356971112272592904) (lf 963877534184423468) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8707709976289488437388) (lf 9298077857433082495048) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 61028197556295) (lf 1126010966912876556) (lf 61028197556295) (lf 61028197556295)) (lf 131407143362735)) (node (node (lf 118209782145171) (lf 6862900447727854010392) (lf 118209782145171) (lf 118209782145171)) (node (lf 8120639513) (lf 725157614727577612) (lf 8120639513) (lf 8120639513)) (node (lf 6376054855) (lf 129753378816036) (lf 6376054855) (lf 6376054855)) (lf 139654890217658)) (node (node (lf 85837127663781805736230924) (lf 8043681221830785957916) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 96718788214909369626001440) (lf 17248206870) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 6376087639) (lf 3522841)))) (node (node (node (node (lf 13221601413) (lf 3309863) (lf 13221601413) (lf 13221601413)) (node (lf 86440483642843358226989070) (lf 7379481342685233922078) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1613893) (lf 909815645750247450) (lf 1613893) (lf 1613893)) (lf 778329)) (node (node (lf 112710479126669) (lf 3309933) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318121824421) (lf 9372062976718496792620) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560262142083443769480) (lf 1044946175029739594) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 9150666052579048063144)) (node (node (lf 46731190542357) (lf 7895891089861657165840) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719405) (lf 9298239990318203011150) (lf 3288719405) (lf 3288719405)) (node (lf 8781650092566125297862) (lf 90169885884436) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9445818464107210014896)) (node (node (lf 119307280507017) (lf 7896134288639582126104) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094124077) (lf 1071945231396356108) (lf 4094124077) (lf 4094124077)) (node (lf 16711885015) (lf 111063962566726) (lf 16711885015) (lf 16711885015)) (lf 17114816703))) (node (node (node (lf 1122313) (lf 3440961) (lf 1122313) (lf 1122313)) (node (lf 8191210140627843072142) (lf 9371783745845017919518) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412670170696942895236) (lf 1071946882073083940) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1777825)) (node (node (lf 43432789811215) (lf 3473785) (lf 43432789811215) (lf 43432789811215)) (node (lf 8560118005452542083208) (lf 7822320306140008218676) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 59928820162629) (lf 90169080578056) (lf 59928820162629) (lf 59928820162629)) (lf 139104396091597)) (node (node (lf 99516339626117) (lf 7822176171160722800656) (lf 99516339626117) (lf 99516339626117)) (node (lf 11879653521) (lf 88520082333708) (lf 11879653521) (lf 11879653521)) (node (lf 14027448465) (lf 91269531746326) (lf 14027448465) (lf 14027448465)) (lf 17114800343)) (node (node (lf 3959676955) (lf 8855148809891132719132) (lf 3959676955) (lf 3959676955)) (node (lf 12684992669) (lf 909815644944941070) (lf 12684992669) (lf 12684992669)) (lf 122610245001371) (lf 3252619))) (node (node (node (lf 110511187370117) (lf 3342663) (lf 110511187370117) (lf 110511187370117)) (node (lf 99517413531813) (lf 7379472340983537303592) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486430125394151096454) (lf 13154394180) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1876133)) (node (node (lf 927828394321764486) (lf 963877532305375248) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 15906250925) (lf 9372080996614564446262) (lf 15906250925) (lf 15906250925)) (node (lf 114912724033677) (lf 6051225687487578062860) (lf 114912724033677) (lf 114912724033677)) (lf 69826438094895)) (node (node (lf 1252047979033116695) (lf 9371864802941729341456) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416639143) (lf 17248092168) (lf 12416639143) (lf 12416639143)) (node (lf 12544200349672429617172) (lf 129752707727386) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 13872528070709319761976)) (node (node (lf 981886983952621714) (lf 6863008536317934354460) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 17114325175) (lf 909815645347594260) (lf 17114325175) (lf 17114325175)) (lf 8389369933) (lf 3440913))) (node (node (node (lf 614415) (lf 3424597) (lf 614415) (lf 614415)) (node (lf 96218610196615) (lf 8855355982071061905448) (lf 96218610196615) (lf 96218610196615)) (node (lf 110514274869385) (lf 891820489163980868) (lf 110514274869385) (lf 110514274869385)) (lf 66527500509225)) (node (node (lf 79724190736521) (lf 1144021519950659638) (lf 79724190736521) (lf 79724190736521)) (node (lf 61026049777679) (lf 8855392028460266979400) (lf 61026049777679) (lf 61026049777679)) (node (lf 61029271330887) (lf 84671925010446) (lf 61029271330887) (lf 61029271330887)) (lf 1080995317645164718)) (node (node (lf 7895918115861830975622) (lf 8043492068447412797464) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622839) (lf 1157507577001721868) (lf 16711622839) (lf 16711622839)) (node (lf 119311441649815) (lf 1126010968523489316) (lf 119311441649815) (lf 119311441649815)) (lf 2072701)) (node (node (lf 121508719730843) (lf 8043735265026314502172) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564833) (lf 1157536164975558678) (lf 1564833) (lf 1564833)) (lf 8523604055) (lf 3473693))))) (node (node (node (node (node (lf 1597573) (lf 3440927) (lf 1597573) (lf 1597573)) (node (lf 8117414157133615939724) (lf 9371927859933582409756) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 2105533) (lf 1071945232067444758) (lf 2105533) (lf 2105533)) (lf 14967070927)) (node (node (lf 3020038157) (lf 3473761) (lf 3020038157) (lf 3020038157)) (node (lf 1035927981128999046) (lf 9298239969427482083368) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 128107132035269) (lf 1157554859760517188) (lf 128107132035269) (lf 128107132035269)) (lf 136905372803303)) (node (node (lf 97316510998665) (lf 1144026468625399884) (lf 97316510998665) (lf 97316510998665)) (node (lf 16040468655) (lf 9372062992111659581512) (lf 16040468655) (lf 16040468655)) (node (lf 131405666967755) (lf 111060204470286) (lf 131405666967755) (lf 131405666967755)) (lf 62129856946257)) (node (node (lf 1253401) (lf 7822203197156533583896) (lf 1253401) (lf 1253401)) (node (lf 16711622825) (lf 10805673996) (lf 16711622825) (lf 16711622825)) (node (lf 14430036119) (lf 127554489745446) (lf 14430036119) (lf 14430036119)) (lf 14020102025498287898684))) (node (node (node (lf 9597689991) (lf 3375405) (lf 9597689991) (lf 9597689991)) (node (lf 87421577519247) (lf 8043591150937750011934) (lf 87421577519247) (lf 87421577519247)) (node (lf 178126521466949) (lf 1157554856941944858) (lf 178126521466949) (lf 178126521466949)) (lf 1827037)) (node (node (lf 774704907479523460) (lf 3342703) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 101716168335497) (lf 8855337970971087274030) (lf 101716168335497) (lf 101716168335497)) (node (lf 6107553867) (lf 1157554862176436328) (lf 6107553867) (lf 6107553867)) (lf 1941613)) (node (node (lf 86321931657363) (lf 7526974222785304559632) (lf 86321931657363) (lf 86321931657363)) (node (lf 7583703085) (lf 9372062998708729348180) (lf 7583703085) (lf 7583703085)) (node (lf 7583965263) (lf 111060607123476) (lf 7583965263) (lf 7583965263)) (lf 16980582581)) (node (node (lf 6789122479188201341064) (lf 6346391615862070296604) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8389107765) (lf 725162012908371982) (lf 8389107765) (lf 8389107765)) (node (lf 16711885001) (lf 127556905664586) (lf 16711885001) (lf 16711885001)) (lf 2105473))) (node (node (node (lf 1188989886728896521) (lf 3178821) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 270353) (lf 9371864810638310735902) (lf 270353) (lf 270353)) (node (lf 179226167279687) (lf 1157532867514368038) (lf 179226167279687) (lf 179226167279687)) (lf 1876163)) (node (node (lf 43433863667727) (lf 3375485) (lf 43433863667727) (lf 43433863667727)) (node (lf 1425580) (lf 8043618185729653817398) (lf 1425580) (lf 1425580)) (node (lf 100344827939109294114897932) (lf 111059801817096) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 130307497500845)) (node (node (lf 7822122132367603810436) (lf 7379517363785671557136) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101716973625493) (lf 725156514947497992) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027399313) (lf 129752439291926) (lf 14027399313) (lf 14027399313)) (lf 17114652855)) (node (node (lf 102815008792731) (lf 7822176177757792567324) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341883) (lf 1157555955648282638) (lf 8523341883) (lf 8523341883)) (lf 1126021967399051418) (lf 3482023))) (node (node (node (lf 110512261243017) (lf 3293515) (lf 110512261243017) (lf 110512261243017)) (node (lf 810742502202318980) (lf 7379508369780556333096) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 57729259987013) (lf 13557309514) (lf 57729259987013) (lf 57729259987013)) (lf 15638257831)) (node (node (lf 9346855575561) (lf 954870333855924252) (lf 9346855575561) (lf 9346855575561)) (node (lf 15906349229) (lf 8855419042361449857082) (lf 15906349229) (lf 15906349229)) (node (lf 8707854109071898132676) (lf 107761535320076) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 140203907735783)) (node (node (lf 100615985504407) (lf 5829873772398985314328) (lf 100615985504407) (lf 100615985504407)) (node (lf 855785096552431766) (lf 1044923633363648520) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 121510330671253) (lf 91270471270436) (lf 121510330671253) (lf 121510330671253)) (lf 16712016057)) (node (node (lf 33537051025421) (lf 7822257242551085383708) (lf 33537051025421) (lf 33537051025421)) (node (lf 516157) (lf 1157555956050935828) (lf 516157) (lf 516157)) (lf 16980353243) (lf 3326229)))) (node (node (node (node (lf 106662426886276) (lf 3227941) (lf 106662426886276) (lf 106662426886276)) (node (lf 52228882915351) (lf 6420223629252828135454) (lf 52228882915351) (lf 52228882915351)) (node (lf 1450145) (lf 747686059164614682) (lf 1450145) (lf 1450145)) (lf 17114587351)) (node (node (lf 24740957921293) (lf 3178857) (lf 24740957921293) (lf 24740957921293)) (node (lf 57727112241189) (lf 9372080988917983051816) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595131529) (lf 909835987185123398) (lf 128106595131529) (lf 128106595131529)) (lf 132506789388457)) (node (node (lf 7674638256168252833928) (lf 1135026965952036954) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040452263) (lf 9150666036628746534988) (lf 16040452263) (lf 16040452263)) (node (lf 131405532717255) (lf 16778379278) (lf 131405532717255) (lf 131405532717255)) (lf 111225898279995991730552880)) (node (node (lf 84628054252200188107210772) (lf 9371765728147973521432) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 138001394393243) (lf 1157532865769537548) (lf 138001394393243) (lf 138001394393243)) (node (lf 8120901717) (lf 1126010968657707046) (lf 8120901717) (lf 8120901717)) (lf 9445872513899808129212))) (node (node (node (lf 10134610055) (lf 3522861) (lf 10134610055) (lf 10134610055)) (node (lf 122608365592731) (lf 8043600158137004769310) (lf 122608365592731) (lf 122608365592731)) (node (lf 117111478853765) (lf 11007172644) (lf 117111478853765) (lf 117111478853765)) (lf 1826977)) (node (node (lf 918828892453707908) (lf 3482023) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 101716168319113) (lf 9371864819434403758126) (lf 101716168319113) (lf 101716168319113)) (node (lf 113263389532354) (lf 1157555961956515948) (lf 113263389532354) (lf 113263389532354)) (lf 68726792233005)) (node (node (lf 117108525670547) (lf 6862900443329807499280) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702701) (lf 9372026973210245202010) (lf 11879702701) (lf 11879702701)) (node (lf 5436448785) (lf 16778428436) (lf 5436448785) (lf 5436448785)) (lf 138555109966036)) (node (node (lf 1269787) (lf 6862900449926877265948) (lf 1269787) (lf 1269787)) (node (lf 12685107381) (lf 747686058359308302) (lf 12685107381) (lf 12685107381)) (node (lf 6376087627) (lf 129757942218856) (lf 6376087627) (lf 6376087627)) (lf 1056881))) (node (node (node (lf 110510650499207) (lf 3293509) (lf 110510650499207) (lf 110510650499207)) (node (lf 1319057) (lf 8043744273325080887326) (lf 1319057) (lf 1319057)) (node (lf 113812943986823) (lf 1157552658723962918) (lf 113812943986823) (lf 113812943986823)) (lf 1908965)) (node (node (lf 96217938927759) (lf 3473789) (lf 96217938927759) (lf 96217938927759)) (node (lf 59926403915789) (lf 7896134305132256542774) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793849541) (lf 16778330120) (lf 121509793849541) (lf 121509793849541)) (lf 1080994217999302828)) (node (node (lf 7822230220957885309060) (lf 7527172381168909221904) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12685058213) (lf 725160912994074632) (lf 12685058213) (lf 12685058213)) (node (lf 745557) (lf 8781388854094412939290) (lf 745557) (lf 745557)) (lf 139654621479094)) (node (node (lf 102815008776339) (lf 7895981168451274506268) (lf 102815008776339) (lf 102815008776339)) (node (lf 8523341855) (lf 738678859507204116) (lf 8523341855) (lf 8523341855)) (lf 6241869909) (lf 3178761))) (node (node (node (lf 7379454317793297612932) (lf 3490125) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1026919682631049348) (lf 7527172394363048755240) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57729259970569) (lf 17248878696) (lf 57729259970569) (lf 57729259970569)) (lf 1892551)) (node (node (lf 44531361898505) (lf 981891931754414110) (lf 44531361898505) (lf 44531361898505)) (node (lf 103915460010125) (lf 9372026955618059157562) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854107422429315212) (lf 129751768203276) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 140203907735727)) (node (node (lf 118209782161559) (lf 7895909108658213191704) (lf 118209782161559) (lf 118209782161559)) (node (lf 8120639541) (lf 1157555955245629448) (lf 8120639541) (lf 8120639541)) (node (lf 1761367) (lf 108862657576996) (lf 1761367) (lf 1761367)) (lf 139105067032763)) (node (node (lf 85837127537679366701088780) (lf 9371783744745506291740) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 499761) (lf 747686058896179222) (lf 499761) (lf 499761)) (lf 14832803997) (lf 3408153)))) (node (node (node (node (lf 13221568645) (lf 3162407) (lf 13221568645) (lf 13221568645)) (node (lf 34636696838159) (lf 8043537107742221467678) (lf 34636696838159) (lf 34636696838159)) (node (lf 1614019) (lf 882794047985975322) (lf 1614019) (lf 1614019)) (lf 17114587295)) (node (node (lf 86321394720901) (lf 3342697) (lf 86321394720901) (lf 86321394720901)) (node (lf 57728185999397) (lf 9371864818334892130348) (lf 57728185999397) (lf 57728185999397)) (node (lf 7969930299079227113608) (lf 1157554859894734918) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 132506789159081)) (node (node (lf 84672462880915) (lf 5829855753602429288464) (lf 84672462880915) (lf 84672462880915)) (node (lf 105015105872015) (lf 9372062994310682837068) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405532717199) (lf 1125982380146999316) (lf 131405532717199) (lf 131405532717199)) (lf 132507191877809)) (node (node (lf 101715094462613) (lf 9298059816646293913624) (lf 101715094462613) (lf 101715094462613)) (node (lf 16845856923) (lf 1157552656979132428) (lf 16845856923) (lf 16845856923)) (node (lf 8120901657) (lf 129755526299716) (lf 8120901657) (lf 8120901657)) (lf 14093889002892771967038))) (node (node (node (lf 13355901063) (lf 3350935) (lf 13355901063) (lf 13355901063)) (node (lf 8191075032088930599054) (lf 8855274911780210950174) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8412670172896167502018) (lf 1044925284308811812) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1810593)) (node (node (lf 3154255887) (lf 3408249) (lf 3154255887) (lf 3154255887)) (node (lf 6789194545579406164104) (lf 9372080992216517935150) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 59928551710789) (lf 81372987424776) (lf 59928551710789) (lf 59928551710789)) (lf 1639378441399271468)) (node (node (lf 99516071190661) (lf 8855148803294062952464) (lf 99516071190661) (lf 99516071190661)) (node (lf 11879686313) (lf 9372081028500401651824) (lf 11879686313) (lf 11879686313)) (node (lf 14027448525) (lf 7305649325995941199894) (lf 14027448525) (lf 14027448525)) (lf 138553767657652)) (node (node (lf 3959660571) (lf 7822131141761518780444) (lf 3959660571) (lf 3959660571)) (node (lf 12685058221) (lf 1157532865903755278) (lf 12685058221) (lf 12685058221)) (node (lf 121510733373595) (lf 16779149420) (lf 121510733373595) (lf 121510733373595)) (lf 2105585))) (node (node (node (lf 92918464454789) (lf 3227975) (lf 92918464454789) (lf 92918464454789)) (node (lf 160531650773029) (lf 9371927861033094037534) (lf 160531650773029) (lf 160531650773029)) (node (lf 127007486173319) (lf 1157555957258895398) (lf 127007486173319) (lf 127007486173319)) (lf 15906676933)) (node (node (lf 113811198697607) (lf 3383707) (lf 113811198697607) (lf 113811198697607)) (node (lf 90673421238059478307602444) (lf 9371927874227233570870) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121509793849485) (lf 1125977981563551756) (lf 121509793849485) (lf 121509793849485)) (lf 69826572574799)) (node (node (lf 47832447000599) (lf 9298059812248247402512) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772698647) (lf 725164211529007112) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973385285) (lf 108861986488346) (lf 5973385285) (lf 5973385285)) (lf 1693423836756508760)) (node (node (lf 981871590655615122) (lf 8043564128240474112028) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 17114325179) (lf 10805739540) (lf 17114325179) (lf 17114325179)) (lf 6241820749) (lf 3358987))) (node (node (node (lf 221197) (lf 3195219) (lf 221197) (lf 221197)) (node (lf 161631833489447) (lf 8043681228427855724584) (lf 161631833489447) (lf 161631833489447)) (node (lf 114912455614661) (lf 17248927854) (lf 114912455614661) (lf 114912455614661)) (lf 66528037642313)) (node (node (lf 82209907429036952849072140) (lf 981891932693938220) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1433647) (lf 9371864833728054919240) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 81373390077966) (lf 43435743043599) (lf 43435743043599)) (lf 140203773255855)) (node (node (lf 118209782210711) (lf 7379409281792660979736) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639157) (lf 725160913262510092) (lf 12416639157) (lf 12416639157)) (node (lf 6376054807) (lf 130852890460196) (lf 6376054807) (lf 6376054807)) (lf 1144052860663316666)) (node (node (lf 86322065875085) (lf 9371846795140289593372) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564861) (lf 882794047717539862) (lf 1564861) (lf 1564861)) (lf 6376087631) (lf 3375389)))) (node (node (node (node (lf 11074183301) (lf 3326247) (lf 11074183301) (lf 11074183301)) (node (lf 86441664234464075638292494) (lf 7822203200455068467230) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 46734412161093) (lf 1157536165243994138) (lf 46734412161093) (lf 46734412161093)) (lf 778321)) (node (node (lf 112711552868493) (lf 3342701) (lf 112711552868493) (lf 112711552868493)) (node (lf 101716168335525) (lf 9372080991117006307372) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560262142083443753096) (lf 1157552661139882058) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 8855486620552901755048)) (node (node (lf 46732801155093) (lf 9371630615761105649680) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719377) (lf 9372026966613175435342) (lf 3288719377) (lf 3288719377)) (node (lf 8191291231262545068174) (lf 8781388850795878055956) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 9445818464107209818288)) (node (node (lf 101715094446217) (lf 9372026936926361485336) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094124061) (lf 1157555955514064908) (lf 4094124061) (lf 4094124061)) (node (lf 14564384921) (lf 127556637229126) (lf 14564384921) (lf 14564384921)) (lf 140204578824383))) (node (node (node (lf 22541666230281) (lf 3473729) (lf 22541666230281) (lf 22541666230281)) (node (lf 1318945) (lf 7600959365160463040542) (lf 1318945) (lf 1318945)) (node (lf 8412670172895966150788) (lf 141304022728740) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2105553)) (node (node (lf 43433863553039) (lf 3506553) (lf 43433863553039) (lf 43433863553039)) (node (lf 8560118009301034123400) (lf 8855355988668131672116) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 59929625468997) (lf 8560027915313891016712) (lf 59929625468997) (lf 59929625468997)) (lf 139104396091565)) (node (node (lf 117108525670533) (lf 7895963147455695224848) (lf 117108525670533) (lf 117108525670533)) (node (lf 16174686377) (lf 88520619204628) (lf 16174686377) (lf 16174686377)) (node (lf 14027432137) (lf 107762206408726) (lf 14027432137) (lf 14027432137)) (lf 17114800311)) (node (node (lf 6107160603) (lf 9150296715071022415900) (lf 6107160603) (lf 6107160603)) (node (lf 16980091053) (lf 1157536164438687758) (lf 16980091053) (lf 16980091053)) (lf 138003676356763) (lf 3318163))) (node (node (node (lf 110512261111941) (lf 3457353) (lf 110512261111941) (lf 110512261111941)) (node (lf 95119098552453) (lf 7379481348182792060968) (lf 95119098552453) (lf 95119098552453)) (node (lf 8486466154191170060422) (lf 17248583748) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15369543845)) (node (node (lf 927837190414786694) (lf 1135014318145765392) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12684992677) (lf 8043681238323460374586) (lf 12684992677) (lf 12684992677)) (node (lf 130306155323533) (lf 84671790792716) (lf 130306155323533) (lf 130306155323533)) (lf 1648386740367253582)) (node (node (lf 87421443301523) (lf 9372026932528314974224) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416639127) (lf 882794046778015752) (lf 12416639127) (lf 12416639127)) (node (lf 14564368581) (lf 130852219371546) (lf 14564368581) (lf 14564368581)) (lf 13872528070709319761976)) (node (node (lf 1286173) (lf 7379517370382741323804) (lf 1286173) (lf 1286173)) (node (lf 12819226783) (lf 1157552657516003348) (lf 12819226783) (lf 12819226783)) (lf 6241755165) (lf 3457297))) (node (node (node (lf 614427) (lf 3318163) (lf 614427) (lf 614427)) (node (lf 127005338443943) (lf 9298077839840896450600) (lf 127005338443943) (lf 127005338443943)) (node (lf 128107132035271) (lf 1157533969039278148) (lf 128107132035271) (lf 128107132035271)) (lf 1621361844068098120)) (node (node (lf 97316511015053) (lf 981891933633462330) (lf 97316511015053) (lf 97316511015053)) (node (lf 61027123585039) (lf 9371909869724328706120) (lf 61027123585039) (lf 61027123585039)) (node (lf 61028197523471) (lf 90169483231246) (lf 61028197523471) (lf 61028197523471)) (lf 1144046262788145326)) (node (node (lf 7896026205551489900690) (lf 7379454317788934766616) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12416622761) (lf 725164211797442572) (lf 12416622761) (lf 12416622761)) (node (lf 14564384919) (lf 1126029660221440036) (lf 14564384919) (lf 14564384919)) (lf 1711438235534458972)) (node (node (lf 103914386137229) (lf 9371900838335818137628) (lf 103914386137229) (lf 103914386137229)) (node (lf 2105535) (lf 1044923634303172630) (lf 2105535) (lf 2105535)) (lf 6376054815) (lf 3490077))))) (node (node (node (node (node (lf 1204359) (lf 3490079) (lf 1204359) (lf 1204359)) (node (lf 8117414157133615890572) (lf 9372026939125384740892) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1515697) (lf 1157555956185153558) (lf 1515697) (lf 1515697)) (lf 17114587355)) (node (node (lf 5167521805) (lf 3490145) (lf 5167521805) (lf 5167521805)) (node (lf 1035927981531652230) (lf 9372026945722454507560) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912455598217) (lf 1071964474259128388) (lf 114912455598217) (lf 114912455598217)) (lf 132506789404841)) (node (node (lf 114908697043081) (lf 1135020368882270286) (lf 114908697043081) (lf 114908697043081)) (node (lf 131403519221927) (lf 9372081006510169096264) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858300559) (lf 127552879132686) (lf 114912858300559) (lf 114912858300559)) (lf 62129856913457)) (node (node (lf 13745439023113) (lf 7379508360984463310872) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622809) (lf 9396297740) (lf 16711622809) (lf 16711622809)) (node (lf 999917878962077846) (lf 129753513033766) (lf 999917878962077846) (lf 999917878962077846)) (lf 16980599021))) (node (node (node (lf 10134560903) (lf 3391789) (lf 10134560903) (lf 10134560903)) (node (lf 105014032031895) (lf 6863008537417445982238) (lf 105014032031895) (lf 105014032031895)) (node (lf 117111747322053) (lf 1071945232335880218) (lf 117111747322053) (lf 117111747322053)) (lf 1827033)) (node (node (lf 918820095555379332) (lf 3408241) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 128104447402121) (lf 9150485876150976970798) (lf 128104447402121) (lf 128104447402121)) (node (lf 1486237360290627659) (lf 1157555961688080488) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 68727060930637)) (node (node (lf 99516071190675) (lf 8043483056850111528976) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288670225) (lf 9372081013107238862932) (lf 3288670225) (lf 3288670225)) (node (lf 5436465169) (lf 127553281785876) (lf 5436465169) (lf 5436465169)) (lf 16711852213)) (node (node (lf 7969822190145161576596) (lf 6420178592157042720796) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4094009373) (lf 1157507577135939598) (lf 4094009373) (lf 4094009373)) (node (lf 14564270233) (lf 129755928952906) (lf 14564270233) (lf 14564270233)) (lf 1056895))) (node (node (node (lf 1188989886728962057) (lf 3195205) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1319071) (lf 7896134291938117009438) (lf 1319071) (lf 1319071)) (node (lf 179226167328839) (lf 891803996489564198) (lf 179226167328839) (lf 179226167328839)) (lf 1892547)) (node (node (lf 87420906365063) (lf 3391869) (lf 87420906365063) (lf 87420906365063)) (node (lf 1523884) (lf 7896107283534492270646) (lf 1523884) (lf 1523884)) (node (lf 114912724082885) (lf 127552476479496) (lf 114912724082885) (lf 114912724082885)) (lf 139104127393965)) (node (node (lf 7822230220957885309074) (lf 7896026197850478526480) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12416622757) (lf 1157502079175065608) (lf 12416622757) (lf 12416622757)) (node (lf 16174948497) (lf 130851950936086) (lf 16174948497) (lf 16174948497)) (lf 17114521783)) (node (node (lf 102814874558611) (lf 8043537106642709839900) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228309023) (lf 137449759162382) (lf 4228309023) (lf 4228309023)) (lf 1126020867820175514) (lf 3514795))) (node (node (node (lf 6198790635083801870468) (lf 3342667) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1026919682631073957) (lf 7379517376979811090472) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 40136939708425) (lf 13557047370) (lf 40136939708425) (lf 40136939708425)) (lf 1958119)) (node (node (lf 26939175854093) (lf 963877533110681628) (lf 26939175854093) (lf 26939175854093)) (node (lf 15906218125) (lf 9150566947541339553850) (lf 15906218125) (lf 15906218125)) (node (lf 8117504253868195217548) (lf 108861046964236) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132507192058063)) (node (node (lf 118208171548823) (lf 6346382606463792283672) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825655833) (lf 1157552656710696968) (lf 3825655833) (lf 3825655833)) (node (lf 14832803989) (lf 7305658340891777351716) (lf 14832803989) (lf 14832803989)) (lf 16711884985)) (node (node (lf 51129237069837) (lf 8043618171436002656284) (lf 51129237069837) (lf 51129237069837)) (node (lf 516153) (lf 137449759211540) (lf 516153) (lf 516153)) (lf 14832853149) (lf 3277079)))) (node (node (node (node (lf 9463472261) (lf 3260709) (lf 9463472261) (lf 9463472261)) (node (lf 34636696870927) (lf 6862945487022662680606) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105521) (lf 1157516374034399258) (lf 2105521) (lf 2105521)) (lf 14967038111)) (node (node (lf 42333143965709) (lf 3211625) (lf 42333143965709) (lf 42333143965709)) (node (lf 57727649128487) (lf 9371765739143089799212) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107132035209) (lf 1044943976006484038) (lf 128107132035209) (lf 128107132035209)) (lf 128108474212521)) (node (node (lf 10134659219) (lf 1144046259834699888) (lf 10134659219) (lf 10134659219)) (node (lf 12819226767) (lf 9298239989218691383372) (lf 12819226767) (lf 12819226767)) (node (lf 113813078204559) (lf 1126010967047094286) (lf 113813078204559) (lf 113813078204559)) (lf 111225898279994892218925104)) (node (node (lf 84628054252200188107210760) (lf 8043618169236979400728) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819325083) (lf 891801246301208588) (lf 12819325083) (lf 12819325083)) (node (lf 5973385241) (lf 108864805060676) (lf 5973385241) (lf 5973385241)) (lf 2089087))) (node (node (node (lf 11208351879) (lf 3359023) (lf 11208351879) (lf 11208351879)) (node (lf 105014031999119) (lf 9371765731446508404766) (lf 105014031999119) (lf 105014031999119)) (node (lf 125908377247941) (lf 17248321572) (lf 125908377247941) (lf 125908377247941)) (lf 1810649)) (node (node (lf 7527046286980976582788) (lf 3506545) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 128105521160357) (lf 9150666020136072118318) (lf 128105521160357) (lf 128105521160357)) (node (lf 119860459299010) (lf 137454792482924) (lf 119860459299010) (lf 119860459299010)) (lf 1639378441600868428)) (node (node (lf 117110136283283) (lf 7379409277394614468624) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702697) (lf 9372081016405773746266) (lf 11879702697) (lf 11879702697)) (node (lf 7583965257) (lf 84672461881366) (lf 7583965257) (lf 7583965257)) (lf 138555109966004)) (node (node (lf 2080612379) (lf 7379409283991684235292) (lf 2080612379) (lf 2080612379)) (node (lf 12685107373) (lf 10805690382) (lf 12685107373) (lf 12685107373)) (node (lf 6376087579) (lf 130857453863016) (lf 6376087579) (lf 6376087579)) (lf 2105599))) (node (node (node (lf 92919001325703) (lf 3342661) (lf 92919001325703) (lf 92919001325703)) (node (lf 1351717) (lf 8855419026968287068190) (lf 1351717) (lf 1351717)) (node (lf 118210990497927) (lf 1062940782329954342) (lf 118210990497927) (lf 118210990497927)) (lf 15638241477)) (node (node (lf 113811198713999) (lf 3506557) (lf 113811198713999) (lf 113811198713999)) (node (lf 11068316686594672459788) (lf 9371873831031705026614) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 130305886871749) (lf 5682236762817187397644) (lf 130305886871749) (lf 130305886871749)) (lf 1135039063399170220)) (node (node (lf 1237015) (lf 7822320286348798918672) (lf 1237015) (lf 1237015)) (node (lf 12148056213) (lf 1157506477221642248) (lf 12148056213) (lf 12148056213)) (node (lf 745559) (lf 91269800181786) (lf 745559) (lf 745559)) (lf 136354878636214)) (node (node (lf 120407194820755) (lf 8043555121041219354652) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819325111) (lf 1157515274120101908) (lf 12819325111) (lf 12819325111)) (lf 6241869901) (lf 3211529))) (node (node (node (lf 7379454317793767399558) (lf 3539277) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1368103) (lf 7600959370658021179432) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877828) (lf 15839010924) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1892519)) (node (node (lf 44531361882121) (lf 981891932425502760) (lf 44531361882121) (lf 44531361882121)) (node (lf 130304812884133) (lf 9372080998813587701818) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898083468) (lf 130851279847436) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 132507191861423)) (node (node (lf 100615985488019) (lf 8043483061248158040088) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825541145) (lf 137449759113224) (lf 3825541145) (lf 3825541145)) (node (lf 5973401671) (lf 111061680865316) (lf 5973401671) (lf 5973401671)) (lf 140204578660539)) (node (node (lf 85837127663781805736280084) (lf 7527172387765978988572) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 466993) (lf 1157516373765963798) (lf 466993) (lf 466993)) (lf 16980353229) (lf 3424537)))) (node (node (node (node (lf 10000375941) (lf 3211559) (lf 10000375941) (lf 10000375941)) (node (lf 52228882882575) (lf 6862963501421172195358) (lf 52228882882575) (lf 52228882882575)) (node (lf 1630403) (lf 1157532866709061658) (lf 1630403) (lf 1630403)) (lf 9371950412022486253726)) (node (node (lf 95117487743109) (lf 3195245) (lf 95117487743109) (lf 95117487743109)) (node (lf 57727112224777) (lf 9371900847131911159852) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560226109437932765320) (lf 1071965573770756166) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 136904835670185)) (node (node (lf 1220629) (lf 6715299469142098378768) (lf 1220629) (lf 1220629)) (node (lf 131404458746023) (lf 9372081008709192351820) (lf 131404458746023) (lf 131404458746023)) (node (lf 122609439662223) (lf 84672327663636) (lf 122609439662223) (lf 122609439662223)) (lf 132507057856689)) (node (node (lf 119307280507029) (lf 9371846792941266337816) (lf 119307280507029) (lf 119307280507029)) (node (lf 1126004373065261210) (lf 1062938032141598732) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384981) (lf 130855037943876) (lf 14564384981) (lf 14564384981)) (lf 17114816751))) (node (node (node (lf 13356032135) (lf 3375425) (lf 13356032135) (lf 13356032135)) (node (lf 8191210140627843104918) (lf 9150422816960100646942) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7822338331541218279556) (lf 1157552658589745188) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1777873)) (node (node (lf 5301739535) (lf 3424633) (lf 5301739535) (lf 5301739535)) (node (lf 8560118009301034123428) (lf 9371765743541136310324) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 42336231399437) (lf 82472499068936) (lf 42336231399437) (lf 42336231399437)) (lf 139104396091621)) (node (node (lf 117108257235077) (lf 6420223621556246741008) (lf 117108257235077) (lf 117108257235077)) (node (lf 11879686289) (lf 9372081032898448162936) (lf 11879686289) (lf 11879686289)) (node (lf 14027448521) (lf 7453223278585886048278) (lf 14027448521) (lf 14027448521)) (lf 1135043460841767092)) (node (node (lf 6107144219) (lf 7895918118056491204636) (lf 6107144219) (lf 6107144219)) (node (lf 12685058205) (lf 891801246435426318) (lf 12685058205) (lf 12685058205)) (node (lf 138003542139035) (lf 16779165806) (lf 138003542139035) (lf 138003542139035)) (lf 3187075))) (node (node (node (lf 110510650499205) (lf 3260743) (lf 110510650499205) (lf 110510650499205)) (node (lf 160532187643941) (lf 9372026940224896368670) (lf 160532187643941) (lf 160532187643941)) (node (lf 8486466157489772093634) (lf 13153894433) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 15906676901)) (node (node (lf 113811198828687) (lf 3408255) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879686309) (lf 9372026953419035902006) (lf 11879686309) (lf 11879686309)) (node (lf 130305886871693) (lf 81373255860236) (lf 130305886871693) (lf 130305886871693)) (lf 69826572574767)) (node (node (lf 47832447049751) (lf 9371846788543219826704) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638307581975) (lf 738678858701897736) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241820741) (lf 111061009776666) (lf 6241820741) (lf 6241820741)) (lf 1693423836756508728)) (node (node (lf 981886983952629915) (lf 6862999529118679597084) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819292335) (lf 882794047583322132) (lf 12819292335) (lf 12819292335)) (lf 8389369941) (lf 3375377))) (node (node (node (lf 614413) (lf 3277139) (lf 614413) (lf 614413)) (node (lf 161631833538599) (lf 8855337967672552390696) (lf 161631833538599) (lf 161631833538599)) (node (lf 119310502125765) (lf 2048161) (lf 119310502125765) (lf 119310502125765)) (lf 66528037642281)) (node (node (lf 82209907429036952849072136) (lf 1135014320024813612) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 61026184060967) (lf 8855365006862502707272) (lf 61026184060967) (lf 61026184060967)) (node (lf 61029271330891) (lf 6051207674188580175886) (lf 61029271330891) (lf 61029271330891)) (lf 1144046262788341966)) (node (node (lf 118209782145159) (lf 7600770210677578252312) (lf 118209782145159) (lf 118209782145159)) (node (lf 12416639145) (lf 1157506477490077708) (lf 12416639145) (lf 12416639145)) (node (lf 5839052823) (lf 16778559524) (lf 5839052823) (lf 5839052823)) (lf 138555311210682)) (node (node (lf 103914386186381) (lf 8043699236229295472668) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564857) (lf 1157533965952270358) (lf 1564857) (lf 1564857)) (lf 8523604059) (lf 3391773)))) (node (node (node (node (lf 13221666949) (lf 3408169) (lf 13221666949) (lf 13221666949)) (node (lf 86441664369572614550798358) (lf 8043564129339985739806) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1459212463857270853) (lf 1044923634571608090) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 761945)) (node (node (lf 95118293049477) (lf 3211631) (lf 95118293049477) (lf 95118293049477)) (node (lf 92919941079177) (lf 7379508373079091216430) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663051) (lf 1071967772794011722) (lf 1663051) (lf 1663051)) (lf 9150634525732254580904)) (node (node (lf 46732801187861) (lf 5829873768000938803216) (lf 46732801187861) (lf 46732801187861)) (node (lf 7583703087) (lf 9298276019115222040654) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092566125297806) (lf 91269397528596) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 9445818464106941382832)) (node (node (lf 119307280490633) (lf 9372062965723380514840) (lf 119307280490633) (lf 119307280490633)) (node (lf 8389107771) (lf 137449759145996) (lf 8389107771) (lf 8389107771)) (node (lf 14564368585) (lf 129755660517446) (lf 14564368585) (lf 14564368585)) (lf 17114718399))) (node (node (node (lf 40133852274697) (lf 3506497) (lf 40133852274697) (lf 40133852274697)) (node (lf 270367) (lf 7896107270340352737310) (lf 270367) (lf 270367)) (node (lf 1630279) (lf 11141390374) (lf 1630279) (lf 1630279)) (lf 1712289)) (node (node (lf 3154370575) (lf 3539321) (lf 3154370575) (lf 3154370575)) (node (lf 8560118009301034107016) (lf 9371864822732938641460) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 59928551661581) (lf 91268592222216) (lf 59928551661581) (lf 59928551661581)) (lf 132507057627309)) (node (node (lf 117110136348821) (lf 9371720687753653223440) (lf 117110136348821) (lf 117110136348821)) (node (lf 16174686353) (lf 88520753422358) (lf 16174686353) (lf 16174686353)) (node (lf 16174948557) (lf 108861718052886) (lf 16174948557) (lf 16174948557)) (lf 16711999671)) (node (node (lf 50031738740763) (lf 9297870667660967264284) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341815) (lf 1044923633766301710) (lf 4228341815) (lf 4228341815)) (lf 138003407790235) (lf 3350935))) (node (node (node (lf 92919001391241) (lf 3490121) (lf 92919001391241) (lf 92919001391241)) (node (lf 125905692598437) (lf 7822203205952626606120) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486466157489704943750) (lf 13288874054) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16040927463)) (node (node (lf 927837191354318991) (lf 981891931351760920) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11611185293) (lf 8043699252721969889338) (lf 11611185293) (lf 11611185293)) (node (lf 121509793800333) (lf 90169349013516) (lf 121509793800333) (lf 121509793800333)) (lf 1648386740367253550)) (node (node (lf 100615582834835) (lf 9298275985030361579536) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819292327) (lf 1157532865501102088) (lf 12819292327) (lf 12819292327)) (node (lf 119311307415701) (lf 16778477594) (lf 119311307415701) (lf 119311307415701)) (lf 2040041)) (node (node (lf 15944730714125) (lf 7896026204447548293148) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325167) (lf 1062938032678469652) (lf 17114325167) (lf 17114325167)) (lf 8389369885) (lf 3490065))) (node (node (node (lf 1197998184555724812) (lf 3375457) (lf 1197998184555724812) (lf 1197998184555724812)) (node (lf 127004935774343) (lf 9371864816135868874792) (lf 127004935774343) (lf 127004935774343)) (node (lf 128107668906183) (lf 909834887673495620) (lf 128107668906183) (lf 128107668906183)) (lf 1621361844068098088)) (node (node (lf 114908697059469) (lf 981894683016511560) (lf 114908697059469) (lf 114908697059469)) (node (lf 11142328850567662002214) (lf 9298239987019668127816) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 61029271330831) (lf 91268994875406) (lf 61029271330831) (lf 61029271330831)) (lf 1144045712428351662)) (node (node (lf 7896026202252887867526) (lf 7822176175558769311768) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416622745) (lf 747686058225090572) (lf 12416622745) (lf 12416622745)) (node (lf 14967038151) (lf 107763280150566) (lf 14967038151) (lf 14967038151)) (lf 1711438235534458940)) (node (node (lf 121506572181645) (lf 8855419025868775440412) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548473) (lf 1157552657650221078) (lf 1548473) (lf 1548473)) (lf 6375989279) (lf 3522845))))))
set_option maxRecDepth 524288 in
private def p32334 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a9c5b4848d19493a4e29980f887df194c3d787b315b21ed43d886390c661b241f7858d0b2216545688ac9131a109c2b581390e5d0fbe75181171d261a943d787b315b21ed456b87b115b61e9431e8411081e3a9c4f182410bbe0eac750878507de0dc41b988c7119e29a44c687c10f8e229c3fe870f03e614bc299808115922524032810c9d4f3a8c08b87b50f621b243658e930d4a1ebc3d98ad915ae1e94753875d116a22dc45e87c10f861f1c46388a90fe23aa44c68243032200ec74c89491d570cac299870e9d531ec43d78adb0f4a04cc0988ad1156e175c1d287849d4f0dcc1b6898d02622ada751c7b50f621b2436587af0c6610442028ea31d4b278c05182069d473a4c35287af0f662b643da8ad70f622b6c3d286390822102c2ef83ab0f0a3a8446383ef06e20dcc3e08a69131a229c0d5870f00ca14bc5644ea18756177c3ae87851d3f22d474ec8c9118d3a6631e8411081e3a6274dcdd90d353a6604e810c8f7f1efc2124e9786821cba3dfc84f1bbe0962129cc3719061efc129484d9022204e43e884c8f7f204c3df84249d2b1a243244e938f5e1ecc56c87b515ae23ec3d8863d0c7219cc33b867514d22b2432986cb0d921cb4748842709251fce3e487f29d231ecc3d8840f08161924397867104b60ada747c34f0e5d3a362b4872c9d172b3c2ff8a2e9d13383445a4e87884e1cb2742c6390822102c0d3802703553a0e3198411080a081c08882049d0310141fe8441072d39fe1468a869cfb199c37b4e7b8cd2117a73cc22503a937a631e86390036003c24e47cd91821f3240ec81d1bd2111273bc6531ceb1ed43d886c89ce71ebc30886409ce30cd412d82b49cdf1eac2c585f30c45117e20b845e9cc714f47314e299c520af2724c62b0f5e3922736c3fd0c5608e2735c1c700191b06360864890ff188c3c988d310fd39a61db8249025607241014e618492179c7304e29866a38a415d4e6784920ec41e784129ccb19441354e63884e1252730c6050c81393620a85370c0a396472686410952167c21e4e5f84f60ad25c6cb8b171a104a72ec62b0c5a104a72dc6890d1e1922390c7b50e4139662f085e308792f3e5e78bcd0825395e08881429cab20e41f94e538e061b82726c5371c9a1902728c415087520de3c9883707e5393e12d82be9c9b11dc28e4e4b882e11340064e498df2148270ace150e91391e3e4888a9c8b1d6c721c7c3116d39061f982cf107238fe46488269c7b193421e4e3b849217c40518204910f1f1c443862290db176c35682d5098a20ac444886c906f20dc469c8d511a538e625485c29c6f23244184e35857a00dc24d4e338f8222d43ac4e318c9e10ea717c6710c9138b62b481449c5719bc3244e298cb609b2713c24b1c2e18e42094e2583e60d0c3fc8e23917220ca710c6650c91387e1da83350825069612581a497a7091c1194bd197a22f4c2094e1d868a0a741354e1b8cb2192270cc24b0b4e06a270bc24b03513856323866f0cda00e40064e138cd21922707c3ab1c1d15d633386488963106425845718aea15c43114e118f2e199c3a844a18942130222bc41708ad383e3d485df07e607cc41c8e0d91921fda705c3f3115622b441e4e099192229a703c41508f2115a702c2df0149380e32d86489c030d3c1364dff8cce1d3a6fec66d0e9d1f9e45187e69bf718cc31581cf0b892ab63da87b10f5e2ad455886a7155937e631e8633004e003400a8df7801e13ba6fac40f080a008400d82f296b72d6c2214df390fa21626f8c02501b537be139825718c3375c40a47bf8f7e213a220c4410f621ebc3b887b50f6618cc31586670dee1be43a4874b0b8613c417a856d06a6143413b8deb18c137b63df881c9bd720742238de98f7e216a6dec7b50f661a6434d84610512110c60bc27316b7216443e881a90eb0054006485390a6230c43a48639162218a220c7b10f5e1dc42208b5b1b7a305a6efc7bf102536f613787b50f661ebc31e8639081e102c1fe8c7518ba1934329865b18da0adc6388c2f0e060a343a4874b06ca161463084931bbd305e22086330c56170c5c4c4190c912d6e319862b0b86196420c84410c9129ce20c801b09a210f240bcdcf10e51106319862b0b861ec46098c750c8610642d587b30e5a1cbc2208569069e0504097800d102e229603c8bb0902f30bc62e826f0c7a18e4315840f081600b4018802517e6161c6308b5b092a0ad42bb8467051629ca220c6430f621ecc397872d080a304c31c8633081615ac1a8844105ea2e2416244418042106c32187b10f661cb42a98c13102e154433686611b7a318463687bf112a22945c48c1704d231c414487030d0211043704817804221d43dc88170c862e241398de7851209a26f2c027001921de4518876982f1ed43d886c9099e135c60b80751719378e087800c9bc31c0c1468ddf88ca29da6eec01b0019376e0ef81229bb3190c3da87b30c7a18e433184950d45375e46088089bab0d443974dd381f6009406e486190c21082432c87d10c93746018800c90c321846e7c8c110893736016800c9b9700940064dc9896a10926e3c7b30f621cba6e2c8c310a5370e46188169b8313cc2234dbf8f6a1ebc18686f89b7b154c3d987af103a15442b6874d0e920d4c3378277188136ee337874a97130b7c03a8b889b7318f431c84490925) (ReplayFast.packedGroup 6 0x9c6353841d190908663d987b10c7a18e410c803b04e213dc756849c89ef1ecc3d886590e5909c63d787b515ae09c4565852b0f622b6c35385db043200ec3d2863d0c7218cc2088405145e106c27b849b0ce62b4c550894906561c3c45387c110d21314040808f13c615a41034aa18f5e1ed456b87b115b609c456586a7043200ec1f7863d0822103c08580c901962a8456786fd0db232b2569c63d043200ec31c84f7093619cc517842d08361ebc3da8ad704e22b2c29587b115b61a9c2ed87a515a60204262886910d61f043e288a7119a1c3c1f6878489ef28bc216841b07de1ebc3da8ad70f622b6c1388acb0d4e2d0c29585db043200ec3d98ad90f4a103c205847909ee329433b8a69057e0af4338828715a602042628ea310d21f044408623192a3a2e16f80a8992b1ebc31e8411081e042c06780cd1d152b4e3d782711596086401d863d0822103c0868c95129128be3d787b515ae1ec456d827115961a9c10c803b07de18f431c8411081e125427b8ad3145e04345cc8949011e325409e89e2945f28bc569c6390c6615aa517c219007618e431e849509ee127433987af0f6a2b5c3d88adb04e22b2c3538ea489ef1ebc3da8ad70f622b6c1388acb0d4e086401d83ef0c561044207840b080a0ff40188035089e08ec7138c0315a628bc0a9898c84e3086401d87b50f6618f431c827109ee109c24e8e999bb21cde326869a89ef1ebc3da8ad70f662b641388a690cee0dc410c803b07de1ec456d88fb0f4a18f431c86330822102c568858d0bae1d7445a87c110f213dc3548a8f1d32252401e898d0356385c08b810f0ab6106c277849501423a9a27bc7af0f662b643da8ad704e229a433b83ef194a10ae326841e84e3086401d83ef0f5e23ec3d987b10c7a18e43198411081e102c20284f704e219cc24e849b057e0af42138429085600dc5688737069e2f840d5898d0236061c4f18c0304061ee6089800c84e313dc1f7863d0c663294347841f084e09c4277441f8f661ec4396427187de13dc14484b3043200ec23086390c66154c2138e63190a107c42288470f6e1ee440a87cf04e215ac752c7af0f662b643d88adb11f61e9400b8ea3001a04bc0968ab713c60db47504271843211841f787af006200dc22680451786314456780bd04e113de10c803b07de1ebc3da8ad70f622b6c31e86390c661aa475c8a8f1d32252427b84ef093a125404080a1014619cc4f18e9315a21c24751c21900761ebc3d98ad911f618e4208840b0b161654569898d089e06ac094800c8e131ec43d78adb0756177c3da8ad70a660cac12287b315b21e9420887089d271ec43d78adb0756177c3da8ad70a660cac12287b315b21e94208858d0e131d7445a88b70f821f0c3fb87db110607c407a8623035a08440588e6d145d13de3d787b515ae1ec456d86a9151e3ae410c803b0f662b643d286390c66104420584050836109c568858d0bae13dc339875d116a1f0443c855b022e06ac4c6811b1d4913de3d887af15b6109c3d984290f6a2b5c10c803b0d522a3c207840b1d260afa10cc3ef0f5e1ecc56c87b515ae1ec456d863d0c72103c20587090ce619dc534821916d2127415f86a90d4e19745478acb04b6109c39b42198f5e1ed456b87b315b21c2433b8a690ce61ec456d87a51d520194029806300ba26344a482430b2a14cc10c8acb0bb61a9c64a808101f21f643ee87df0f821f143e38869110a22bc26284c30c461c2c20d84f7159e36e43a64c958f5e1ed456b87b115b61a9c1f788fb1732023c75f42198f5e1ed456b87b315b21c2433b8a6900c62524032898d00ba014c7578ea907de23ec31e8633043213bc2138429192a3a8c547808d1d7f278c75ece8300193a8e3d787b515ae1ecc56c867714d20fbc3d8840f080a0bcc749c25b0e6d32563d887af15b61ecc1f787b515ae103c2028b990d521cdc547825b05e508663d787b515ae14cc3d98ad90b2a090c3d88adb010203e43ec87db0fba1f043e187c50fee209c3f7883d110a063c10c89e301462a3c35483a905a108660a787b10f5e2b6c3d2862b08220ff42ef83ab0c4607c41f98219035a08dc517470987de1ebc3da8ad70f622b6c31e86390c661c2435486a7151e2b2c75c8e931d4613bc040809d014625244f182450656177c1d58c950fb21f043fb81f3022e15aa75dcdf9034d3ae63d787b515ae1ec456d86a9151e1ecc56c88fb0c721044205837106e60db47578a69131a2adc73881ab1c2e04d475bc0331bc53a4e3d987b11d262d9c756c64d0e593a4e3d787b315b22b442c687b115b61e943ae88bb0f8a208c45b87c30fb61ed456b87090d4e2b2c3548a8f07de18f4319840f080a3aa464a84ef05e610a412782990e6e096c5344c95810202744a482451d251c261f787af0f662b643da8ad70f4a2da46528483091a3aa438488a90f8622dc7578c9515a216343ae4c958f5e1ecc56c83ef16d23abc6528483091a321464a84610aa63ab42c58eb5888a3ace2118eb19b9e2142757c37106e629a4032898c9d5b0fbc5b48ca5090612343d787b515ae3aa438488a90f8622dc3d98ad90f4a1d72384c3ef0f5e1ed456b87a50c7a18cc315870f0e1214ac29285330da62b2c567894909de03ec2904ea986520cac534806312913a9e01a800c9d470fbc3d787b515ae1ec456d84271596)) (q (ReplayFast.packedGroup 6 0x1ebc58a87b1162e1ed458887a50c721044205803b159e005c0d589990b2a0dcc565895b012e025454a89f90d523a82565c7af0822102c01d8639159e005c0d58999015e103c10e8acb14fe0ad4332803f15ea1a3c3d789050c912b3e01d840b081e08743d78acb14fe0ad40008e770f622c5c3da8b110c7a18cc208840505e6043454a895b0d522e6404680e513f22f0c102830b0586071406c4acb8076087473b87af0f622c5c3da8b110c7a18e4208840f0816101456582f3021a2a544ad86a9007a30e45cc899904a202340d58abf027627e2565c7b3051200ec05787b500363a6214cc03d16cd02be3d987af162a1ed458880af14fe19dc63640af843a02bc20787af0f662c543da8b1108160afc14c8af50cea31b214cce77080a103c10e82f30f5e020401d87b3162a1ed458887a500c601944ad8999048a0cac29980f90b2a0dcc12ec2990fb502be10e8e770f5e24143d98b150f622c5c3da8b11081e102c54a86a9194a19d433b8af514fe208c15f806300ba256c05789f901523af210ece770f5e1ecc58a87b1162e1ed4588825d0032087453f867715962a5413486a90ca23292565c2df04b92b2632d826a843b0974040824f0f5e1ecc58a87b1162e1ed458887a5043a2bd4297867515922a5412d825f1b8d2b2619286a907520b543878e09104d08763d7821d00c62b244ad42fd805a042a10ec25d0032020412787b30f5e2c543d88b170c7210442058ac912b608744fc80ad0bbe0eac12d8abf06da2b2c08b811905f92b2e1208e24904b22e43fc421d8c7a103c208810b0162097400c8081049e39dc3d787b1162e1ed458887a50c7218cc205840501322a5419286a907522d0c5b482d50cb62094414826d0f961f141a78801119a06ac5f082030f0a26640c381ad0c32300c10e822514892b26071825d00323a2a40fc3f310760a663e188b70eb109761278e770f661ebc58a87b1162e1ed4588863d0c7218cc208840f0816101414c86730cea19dc57a8a7f0652256c122881f04ba096c12f8abf074a2b2410389f91596126c15e81ab0ce226646df811917ca1c0c5f04acb86da00ec03289990b2a04640c883431c6e1fb2564c7b30f5e2c541b687b1162e0e943da8b110cee29fc33a8af5120a045c1a188310f821fb4564803b00ca26642ca8190959319cc31e8639093a15a421e48238c7a18e4207840b00a638d2410c0370579207e3d787b3162a1ed458882990cea2bd433b8a7f0652256c73b87b1162e18cc2088405152a1aa45cc808d0cb627e4103834f003a09b2194c63d0822103c031810c853331b456587af15922afc328824f0f662c543da8633082210141a7820713f22b3c53f86a10d36197c1b887af0f622c5c20286330822081c4fc83ab0bbe090431c840b1046256c14c803b007a0bf60d5899885331ed43d78b110a660ca43d88b170f4a103c1fe8299103e20843e087c3118e1f6c41d88a90f0a03dc1f9870d01620bf418c8aac90471ed43d78b1106521ecc58a87a50c7a1044207810d0076018414c8999104616543e288bb0eb92b3e3d78ac9157e31b473b87b1162e1ed4588863d0822103c12d826105622a5408680af12b52b2e32887b50f661994150869a95931ecc3d8834118da19443974ab788422a86426825495371ecc3d886530e5d2a3e3fb88c90fd922ae3e288aa94d300bc0854a2f86e63a824f1c5951d4126362078405001a098c4a4c00f05e502be0ee82cb0d5202340578b988d471ed43d987b10f5e2cdc5998a9b0d4e027458a46a18d46190c35048fb96c62d7c2328b6690bb1d7423988bb0e1322b442e43ef881e102c15b82bd04a7004c6e54219945e1ebc3da8ad70f662b6410c8ac90cea164429783ef0f622b6c47d87a50c7218cc208840b04a619343978709151e0c9435483a90e1e229c45487c10f86231c45b87850eba177c2e885db06e6278c56a8acb131a04fc7348ebb03551c26129864d0f661ec43da82190d321cbc33286a3145e0fbc3d7840f08161014738825b00760bcc384898d02720d42384c0810f5e1ed456b87b315b2086456486750b2214bc3d283730eba22dc3e1870904861f6c4f1809912920cac07c470981021ebc3da8ad70f662b6410c8ac90cea16443d88adb0f4a3a8438486a7129202745654253945e154c3d787b515ae1ecc56c8219159219d42c883ef0f622b6c31e8633194a1aa43538a8f15962a842778081013a028c4a489e30e120dc41b68a69156e096c1294aa18f5e1ed456b87b115b60fbc3d98ad904322b2433a8ca50d4e2b2c3548a8f145e164420584050ad219645508081013a028c4a489e30e121cbc1b88a6904b60d42550c7af0f6a2b5c3d98ad904322b2433a8bdd0f622b6c1f78ca50d4e2b2c3548a8f11f618e43198411081e102c20282f3172a081c4f181df18422a844c681ab034e044c6fc4aa1849e1ebc3da8ad70f662b6410c8ac90cea16443d2837302321d7455b88bb04b61f1453488230652010c14c4a2f8f5e1ed456b87b315b20864564867507de1ec456d88fb145e2a846fa8a8f08561aa46524aa18cb210ea517c7af15a210ac319863d07de1ebc3d88adb0f6a2b5c10c8ac904e22b2c27780810f662b6433a88fb081e102c2028ca50d522a3c04e80a1014625244f18e9306e20dcc1b68a69131a2adc12d82bf009e1076006812706a1) (ReplayFast.packedGroup 6 0x25824c1c12f131a02bc63844638022260c54d413580aa1ed43d8813515fa2b6c4cc84630ca61b22231c6390c7a12545228afd0f661ec4207840b133e118a4ccc8fb08da266256dc13515fa18e431e849500aa1ed43d987af081e102c5af8c7d190611ac5808b05148a19dc6428a7915b62a6a57ec6390c7a12543da87b30f6219343508e8f157d29163da87b10f5e2c1c3538b00826b04d420b8afc815f1ed43d887af015e291459a4afd8c9a08743d987b115eb1cbc3968ad98282260a20ec10d12b904d620b821d00aa103c205840507fa39dc20e8e27021e2b6409a800c95b31ecc3d88731026e0032231c63d0c7212743da87b30f5e118c6528b3316022a2e33d8a86945f1ecc3d8899e883b1ecc3d8840f081610744cfc905057d107631e8639093a1ecc3d887af0d5a118c3538b37160e268454686750839260e097800c88c718f431c849d0f661ebc6528c8516d211b40998b04843b01543d7863d0c72103c2058a7f043a118c5178a8b093a04c456c8983006e0af435686a7194a32145b48c51052211b453c4983843a2b640988a8b14fe118c5178055081e102c4cf898315b70d3c15f4ad98ca609c24cfc00914fe118c545821d026228bc02a840f08162a6c4c182bf057a09fc70149838c7a18e424e87af0d5a260c35389e3194a04ce33b8a7882631ecc3d8813302621cc24cbc63d0c7212743da87b30f5e26744cf89e3132d2b560208b6695172b4c10e4a2f8f621ebc31e86390822103c2058a2f006200d40858e1712c626845698a698f621ebc3d98b370f6a2cd431e8639093a2c1c33a803f16cd28be3d887af0f662cdc3da8b350c7a18e424a8ad313c62c1a231c02b004e118c32187b30f5e18e431589618b0e1d22231c21d04e31ecc3d8872f027e1cb210eca7f00aa1ed43d987b10f5e087459a8b37141614ac12085dd04e200ac0138025145e2a341b8867708c619344b044638f621ebc31583fd082208ec52c87b3166e1e9431e863909262f046418c9117fe2c1c10b84630c461d74721888292c328bc13889610f621ebc3da821d166a000402a87b3081e1014350804d014e1b241798c71148b1aac54e4a2f84e22584012802b00521ec43d7821d14161ed459a800100aa1ecc31e862b081e102c1fe82b714d2014c326869915aa258c32f808f063214845ce89f9956a1b645904961800e00041a7865b0286013c1354271843a29fc3d987b104e224161a7842b8cb61cba138c00100aa10ac0538e7704e110ae3d887af0f662cdc3da8b350c7a18e4208840f14d2042c54680310192032c33b8495156a1bf459086a10db2329a138c7b10f5e1ed459a863d0822103c202810d05e6258c54e80910d562e6210eca7f000e000402a87b50f661ebc31e86390822103c205840507fa08740a2814b120a0d3c4b08e27056a00d4016816b02d212540858219085627e473b8b33160a09c459249618002015420784050092029c73b8c7105e602ba10eca7f000e000402a87b30f5e18e4315821d0286258401580270b0e371c3218748815f1ed43d780ae92c3241400087b30f6218f4208840f081610141fe8e27006a00b40b581690216086456886390c7a12543d987af081638a44fc8b051516258402088fa93f318e431e84950f6a1ebc1b489f911f6278c543804112b927e63da87af0f4a2c0453c89f515fa1a9c33b858b1d412416207840b080a0ff401480331c4d087653f8007000201543d987af0c7218ac1a7872b027208744828037006600bc2c38e1493c719d447d8c831333119c64849838f6a1ecc31c863d092a1a843d78b05133e2a2c02188fa920b1ed43d9863d0c72103c20582b5120a3a6c24e49058816103c15a87b50f661ebc35086ad0d4e2414582899f151619e420e49058816103c15a86ad0f6a1ecc35087af0f4a241453c89f5132e0dc433b89e2920b102c20782b50f5e1e942c88675186e31345b3828b139228bc4c146ad8f6a1ecc35087af166626745438b010cf610760218b66843b00a4013840b07fa0d943d987af005618e431585870e9902be35386ad153101563da87b30f621ebc482821d015e01543f0864d133229fc20e800d15aa1a8434d8dd90e5e1cb4026813f014d10764cc8117083a1f8404080af0ce61ecc3d78b150f622c5c3d2862b08220ff4088810f046e291411f8ad713f2177c1d581f30fee1f0445a875695af1ecc3d8812d02561cc256aca69014e2b4e32687b30f6210ac09f872e957f1ed43d9863d0c72103c20582b5092a199434c4a7f8ad213da4ccc0af0c9a08743d884050f66102c6ea441d843a1ebc02a89050f662c54205840506e20dcc1b68a7f13322afc569841c94d318f4208840f0816012c53482b490631d7441888c911692b4e3d987af162a18e4205837306d2266410c804f02d2385a568c64d0e5d2b3e20584050ad20d42565c48d08712a56212884d909a095a4adc30b05051f863d78e770f6a2c443d88b17080a103c10e82f3152a1aa46384055815e087473b87af0f622c5c3da8b110f6618cc208840f080a2b2c3f082f3152a1aa45cc8b690022081c4fc808d12b6015402b86a08fc32b2c05786731cee1ecc3d78b150f622c5c3da8b110f4a18e4208840b0102003c00b8b69167206ac3548999152a16541b980970eba256c45f832b0a6603e43e4c7c90fc12b2e05786730f66))) (q (q (ReplayFast.packedGroup 6 0x22dc0c7814f15a62afc24d4ad3800e00043da87af0c5610441fe8e4b00622c745a5823b0176295a418c7af0f6a2574543832702be267401e80010f662ccc1b98595048602043d28025005601c4418825d84ba03e2418c7af0f6a1ecc31e86390c5614b42938055163a147429084d10926197c39b43a58f5e1ed44ae8177000e00043d98b3302be26741b9859504861e9431e86390c560e94418852d0a4e14c402a8b1d1602392c5698a87007a06445a787f1004a1f1c28e88bd09a22afc2494ad38002001c72587b10f6618e402988231cc61a3c39643a582ee1ebc3d987b51666057c4ce83730b2a090c3d2840f08160c74193832315622a1c54c827b074a06443f887c7117a0b7c15b8abf8ce61d6a418c7af0f6a25740bb87b31666057c4ce83730b2a0204207840b168600ec01f803d16022a1c4118673157e0ad41d28a990f621ebc3da8b350752093c3d98b3302be26741b9859501021e943ae88b50f82209c16743a58076102c20787af0f6a00f45438abf056a093c01f8b01104619cc3d98b3306e616543d283a51ce22b044188342957f1ed43d7862b08220ff4017803304f62e8c11d8ab10172295a1d2c7b10f5e1ed459a86330822102c20283ab074a0e7c5038ac115da080c73881c5005e09ec52b8ba301722ac20bbc7af0f661ed4599815f133a0dcc2ca80810f622cd4487840b080a045c0bb83ed07560e941d48a0715822a640fa813f1c76026402a895d0a5a2d0c01d803f007a2c0454388231ce2096c10e868f006e2afa0bbc1170f5e1ecc3da8b3302be26741b9859501021ec459a87a5082205dc31085df0bb6281c02a81f50146026c54c895d06462b4c7368a5716221d743398b43007e00f45808823150d2d0e121819101f22d063f788b90fb52c4612188b7117a1f0c3e387db10761fc407a83f3042a0632569c031004a00bc5698b2482ef1ebc3d987b51666057c4ce83730b2a1e940bb8b11006200940178b250ce61d7408b87af0f661ed4599815f133a0dcc2ca824301021ec459a86390c5610441fe88b5117a1f043e387f70fe2278c0c68a0703ea08dc52b81530b0e2ca2592c63d0c72103c20582bd09361ab2588c1770f5e1ed40af899d0c7218ac20883fd0476295c592815316222ca259cc65909c92c9608b87af0f661ed4599815f133a0dcc2ca82430f622cd43d2818d0fda1f0458ac8c70f012c462c3844f8f6a1ebc31e8411081e114c015844f163a042c580895d007e02ec5a54177822e1ebc3d987b51666057c4ce83730b2a090c04087b1166a1e9431e86390c561044207840b029e00cc013802d006a063408587ed0fde25743e087c30fee21a441d888313c6281c0fa8e6d14ae05a431185f90bfe17f45968b1d1652147429084a902ee127c02a821909820f1c20d83f3092a0c7458086ad156223ec15a86f30ca21a620b4c7af0f6a18f420784110216257431c862b0a4e14c42968b1d1602015428e84d10929057e3d787b31622057c0b4816b0e99057e5888b150f5e1ecc0b0815f0e992c5658a87b50f5e243c0064b158c7210442058017001e06aa588c40f081610141fe8e27001e02043da87af0f622cd448787b3166618e4208840b034e045c588800d009e01444048049004a2a1c350813314ae25741b88b4117fe2f0419382150412383c61081f5140d2c46208840b0c72069c3d887b30252049c3984b05857e1f6401d80f895b71e9431e86330fee231c4f1878501021a942774ad58aee2ca2556c3730eb2064454dc8bd151722243f84a798cf22b52517c02f0019278e1d581f293331ecc3d886531d1a1ecc3d7863d0c72125457e88fb13c62c1247dc99911f631f42358c8293c72bf4207840b145e18e431e849515fa04cc63647b78f661eda099c7b50f5e04cc33a8a8a82671ed43d781331601265e31c863d092a1ebc4cb8a7f0d5a278c4ab829914f129fe207840b1c9d0a6633b8298920b1ed43d888738ca61b2a417cad7001920963e287dc901318e4315841108160ff40b18e17004a08ea3dbc7b10ca61cb2351c8010441118e46a8800883f18e4315810f0b0d0bfe00f843c843b007c71e41359012107c32984630f6e1ec43d98731069e29fc09a80110076087408b80550f5e18ac208840f080a0ff405782cb001a0bcc088810f15ae049c04080a7046e1a8c439823f105e1a9c17f89a114162c9c2c78373032217743f7882503d920be3da87b10f5e2cd45918a07133a176c2c683ab06e61fae0c88a8f03e50bfe11f8055015e1ec43d787a50d4e26845058b270b1e0dcc0c881b10fd61fc457787cb0f8e3a04160882f117a2ab43ae831f07961c0c17f48738f6a1ec43d78a590d4e295a404c41f0ca631c220fc463083d1ede3d987b10c8a1cb2231c0550f6a1ec43d784630c8a243c48886c90d4e31c2231ce7708c62a6c338855314fe04d4008821d00aa1ecc3d887af081e101463880af120a00341798ad7025e04a40538dbf0e5e03ec32687490ada1edc0368db9095a317425a8c688f6f015405782cb0c7a18ac144806308b6147c25785ab0aa221cc61787b7101209524c6c7b30f5e263254dc463133e29163d987af0cda1d2a482c7b30f6224124cfc7b30f5e102c1fe83650cda26362c287489307103c20280a705e5118e10e8a7f026a118c02a89831b8e190c00887b30f5e18e4315800d021e) (ReplayFast.packedGroup 6 0x1ecc3da8b3302be26742ca82430f4a045c55643ef82d202f40af806d0d590bde3d887af0f6a2cd42ef85d7140e04fc591427185ee045c3d787b50f662ccc0af899d06e6165412187b1166a1e94207840b069e04d418d8759155a22d401d87c1057e19341388a070bbe0eac56d431b8f661ec432c8acf0e590bde3d787b5081610141a8825b15320bdc3d887af0f6a2cd41d483ef14ae03cc3d98b3302be26741b9859504861e9413c8ab107960c6c40f44fb91721fba0b4c40f0816101400c8017001e05a415f864d06a2371a234c56b0e5905a600d800f02be1ed43d9863d0c7205a21f7c2f701e602f43d787b5121e18ac208840b080a0ff41b18237074a0fbc0068ddd00320d443d987b10c7218cc2b5873087df1ebc3da890f017a0ff4315841105ee03cc1b18237074a06b43d98b3302be26741b98595048602043d88b350f4a09ec50385df075607c47448758874b005c17cc11100190bde07987af0f6636ea169c83b07e509ee3198411080a070c10140f38f5e1ed40af899d0f662ccc1b985950f4a38cc3d887af0f6a2cd420280f304f602f4487800d022618cc208810f0406281c1d585df0f4a2c52079c7af0f6a057c4ce80f3051f1ed43d786390c56102c1fe8365043205545948a450b0d09fe31c86330e621cbc32c856a84f71ed40af87b30c7a18e4207840b0032003c00d82b502d31ab46f484950cc61cda079c27f081e0ff40b4831901e61ed43d786690dee14345fd807b174d05a605e80f30f5e1ecc3da8b3302be26741b9859504860204207840b016205a401d800f01f6063c4ae806700d21fbc24187c3056e1f6c16f80f106462a620b4c0f30f6a1ebc487816904f6198c147427b96a62fbc3da87af081e102c5ff82bd04f50a3e328864884ff03cc5f787af0f661ed4599815f133a0dcc12180810f622cd43d28ab1051e301c17d82f905ee2e9c13f8169049e0b7c54c83a91c810a3e3da87af0cd21be213dc291150d03ce3d787b30f6a2ccc0af899d06e6165412187a504f600ec0c787f10f8e22f455f87af0f661ed4599815f133a0dcc2ca824304f600ec0c787ef0f86220c3f687c1104e1fdc31583fd082203cc11d8a57174e2fdc5f7840f08162ffc14782b71cfe2faa147c7af0f661ed4599815f133a165412180810f622cd43d2824f05be2a641d482cf05a60c8c14780af12ba2a1c02a806301362c0450384690bbe07c4108862284f71ebc3da862b07fa1044079823b14ae2e9c5fb8bef02be18f4207810b164a05a413d895d0ca20bd418c80bb0cbe36f2079cbef17ee057c1d282f501e62c940b480190ca20b7c1898269180e0a2413988190f76228436f40f3816202f43d787b30f6a2ccc0af899d06e6165412180810076003c07d818f12ba019c03487ef051211843e182730fb6206c07987bd0a4e216422143a58f5e1ed4558827b04ff02c43d787b30f6a2ccc0af899d06e616541218081007603ec0c7895d0fde0c743e187db01e109ee0b482df058905a65a98bef0f6a1ebc207840b056a2fac1458a86817b1ebc3da815f133a243c05e827b006200b406480cb163a1bf40b48bf7180e13cc5fd82c5013a12b20b4c7af0f6a02f40af899d04f6031c52b802f005a102c1fe816884f71ebc3d987b5166618f43158411081e102c1fe810b004e00a4026804b047604cc3508a5717fe05a60a88365043102f63d787b50f66103c1fe895d106202f401d80250052014c580853102d219cc13d8ab10632197c326869884f71ebc3da87b31666057c4ce83730b2a090c04087a5063a13ec07c41698f5e1ed44ae8831017a014c5808531005200ec207840b056e093c3d787b502be267412180810f622cd416f8a9907520c8c16780f9104e23243ec40bd90621ebc3da895d02be267431e840f0816113c0b48b01007e14c41d283ef0d460af447d827b04fe392405e46a38f6a1ecc3d7840f0816197c34c86511cbe1be21f7cb4b16c61ed43d7863d0c5614845b684fd16390e9600387b50f5e243c3d9840f081600bc1f782b50ca205de330869882d320c41d287af0f6a25740bb87b31666057c4ce83730b2a090c3d286330822102c20288230ce605a4058802f16be2c742938b9d1562034452b85ff0f8a0fa41918a991ce22b0408c875d140e22cc10187cb035a1a8a3e2c7af0f6a057c4ce824301021f125cec7af0f6a057c4ce824301020c743e2c7c501e92d7e0b480b11062208c33987af0f6a057c4ce895d074a1ecc59983730b2a090c04087a501a6035452b8ab107960c743e280f501e218740c3822310021f2c459875c8f8b1ebc3d987b516660dcc2ca87a509f739143ed41698f5e1ed40af899d12ba20c422786390c7a12544118689000218ac207840b02d202f428e8e4909a209ec05482df056902f641887af0f6a25743d98b3302be26742ca824301021ec459a87a5163a2bb455886fd017a0c745e28bb901ea13ec27987dd177a1f14268888500aa176c3114aed8f6a1ebc20783fd04f61bdc18c444f800e00043da87af0f6618ac208840f08160ff401a8031006e08ec15e82b514ae198c328844f0d322ca47258153163a02ec5d348318f5e1ed44ae80070002057c4ce824301022a1c01e832710621ab457687c30fb603e4078852701622c74725816895db00f43d787b30f6a2ccc1b9859504861e9431e86390fde)) (q (ReplayFast.packedGroup 6 0x7ba074c7af0f661ed459980ef164616343d88b3501ce03b40d683ab0bbe09040ee890f0f4a045c00881ef001a05143fb804f00a21f045438133116a03a2077c0e701da1ed43d780ef165a06b402c87b1166a0eac2ef8241017a1e9431e86390c66050413f856b022e04d40f784ef0ffa1a943e388cf0f0909fe0a787b50f5e243c31c862b0822102c1fe8015001a0094015823b0b0e295c5948153133a15a40d341418b7e053c3da87af121e18e43198411081604446fd81a70ad6295c13f899c81cf03b43da87af01de2cb42df81ad00b2053c48786390c66103c205840507fa389c4ce80e7164605040888dfb0ad6295c13fc65902a208640b3864882831ed43d780ed035a039c0a08b2281cf1ebc3d987b51666103c1fe8405081601640a78e27133a0dcc2ca863d082202f4086895d0f622cd41d585df04821e9431c811b01ce07bc3e087f90fda22d43e181910eba21ec01f86730ab62c0420d849c82831ebc3da840f07fa10142058059029e389c4ce863d082202f4086895d121e18e43158141001a0c6c1b4803d150e208c22786890b0e09fc594815314ad0da63d787b50c7a103c20880bd021a257402c814f0c722d1c569808f1cc61f8218dc7af0f6a103c1fe84050816053c713899d0c7a104405e810d12ba18e43158b010d5a00fc227858715aa2d8a0a0c7af0f6a103c1fe8405081601640a78e27133a18f420880bd021a257407680ef165a16fc0a08b01007e2dc20a0c7b30f6218f431c8633085a12742b5814115a103be02c814f0f5e1ed431c862b08220ff407785f50bf217cc58e8a57165208ec287858681df16ac077427f8c56053c1fe841104761ecc3d7863900622582077c0ed035a01640a781dd017a1ed43d7890f0c561044207840507fa12c413f80ef0222075411d80d701a6143c162800d003a00444cc82f281df01640a780bd0f6a1ebc31c84110816069c5bb80ef133909fe02c814f0f6a1ebc48786390c5610442058405022e069c4ce811915820d4432d864902ce08640aa8b2908a2161a0b3c40b07fa19bc1b240ef8f5e1ecc3da8b3306e616543d88b350756177c12080bd0f4a18f4208840f03de1fdc3e087ed11020644311803b01de1072076c059029e1ec43d787b5166a0eac2ef82410c721044205816704fe26740d3811703de1ff43e388cf01d909fe3d787b50f622cd43d98b330f4a16541b982718756177c3c0821b9c66231a0b6c6610c91059e3d787b507fa18ac02c814f082208dc0d78a5682cb197421d415f89d604de057805480b301643e088c70f621ebc3da8b3501db0eac2ef87a50f0103ae1b6834281cf1ebc3da863d081e104405e810d12ba231c43c87f70f622cd41d585df04821ecc59987a50c6616343c286a501ce278c2ad808f083613bc3f040e78f6a1ebc31c84110816045c08d81ab133901663d887af0f6a2cd41d58241017a1ecc59987a50c7a18e4208840f0fda22d40738ac100b226742ca8373031e063401d811b021a2c8c4ae803d007e2a1c58080eb049e096c54c808d01da2afc24e40ed8646106c21380550a5a21b2075c7a5081e102c55f82be80b31ebc3da80e7158222d448787b3166618e4208840f081610141fe8059034e389c093801102722c8c2c680eb06e22a1c027800c81d71ebc3d987b502d22cca02cc8b5017a1ebc3d987b516661e9431e8411081e03ac594858b00b22574086815f00be2a1c074c3710eb501663d787b30f6a2ccc0758b290b16220440187b1166a177c12080bd0f4a04dc1f3837106d22a1c10c805902ca064c52b85fd0c46088c07680e9168d04de3d787b501d62ca445a87af0f661ed4599858b02d10166208840b0c7206ac74287af0f661ed4599858b11021ec459a85df0482243c3d2806500b22c0429886230bfa295c0ae800c81d71ebc3da80e7158222d441c87b1166a0eac12080bd0f662ccc3d2863d0822103c0b3816102da05ac52b821906d20f1c1f980eb032604e40868b2312ba163419383230eba2a1c54c867314fd03ae3d787b51006090405e87b3166618f431c8411081e102c0d580eb026e257402f810902be1a840588bdd172a077c10d41378f6a1ebc4878327150e016400640eb8f6a1ebc030806512ba0c9c54340e79072200c3f687b10f5e1ed459a83ab048202f43d98b330f4a18f4208840f06da03cc4ce82710c36162c2c6859116522c8c580827f026e059c0b68a5704320f1c1f98223016204244ae80e701d504de3da87af121e18e4208840f081610141fe81a71c4e04dc028800c84ff18e4208840b02c204a40d340e78f6a1ebc31c840b07d20c9c0738a870446019452b81671c2d03ae3d787b50f662ccc13885911602162c594861b0fda03cc4ce836d1072200c3d88b350756090405e87a516f6059c0b68a5704320f1c1f98223064e03ac5438065168d09c63d787b50f662ccc1b688b502d31e943ac415f80be018409940f386da09042ca8119031902f63d887af0f6a2cd43d98b3301e62b040af899d06e6165404087a50eb222d43e087f702d2281c05e81f504fd05a612185df0232278a05ec7af0f6a05a405e890f0c661044202882f040503ce07987b50f6609c418d86650e6d0c6e1f7831b0cb209c40b487bc87df09c41f781690c7a18e42058405093a00ec35183510cb61ef616f82688f77090c3f546a38f5e) (ReplayFast.packedGroup 6 0x9415b851d04762a345908a590cee02ec5e04233863608ca192c7b30f6218f431982f1069e13942b4873086371ec43d78329165e045c48884110c560ff4339831b001a0c9452c8239005a08da194c6330c56170a192c0590a660cac12287b10f5e1e9431e862b0ba606cc0f68c1d0ffa1fdc44488c9115e1f6438680f50da613e4058851f16410c6e3d887af082218cc31583fd021e170c11b8b2f14b206cc609423380b214cc1958245022e1ec43d787b3166e244420886330c56103c20583fd0466003408785c3046e2cbc52c85d3036607b461087f70cee23245828a8c84671ec43d787b3166e0164208863d0c56103c20583fd027e0a3c0148027004a0adc28e8a8d164219dc5e0823301762962147c0590f621ebc31e8639081e102c15f849b151a29e4583413f8f621ebc3d98b3700b2104431c840f081600dc01a802b056e06a45468299134104de32d8e0081df105c04983a5002e045c04087b10f5e1e940068ad7021e03bc09b8a9d13a20eac12085df03e61ff43e388cf0f0104de02c87b10f5e31c43548a0b0f5e1ecc09a866d0e96267c3d887af07fa18ac208823700b21aa452c863318262fcc0d98209165e2ec42e184a906160382077c7b30f62194c3db8ad90e5d02be2ef89e3051e1e12049c7b30f6204fc0498135063619647464093827e04dc20b87b50f621ebc31e86330822103c2028207015e044c19280550d9e03b4077810d001a0054049432584320c6a076c7b50f6203b402a42198f661ec42058405001a10c401080e986a21cc2057c13f015e105c192821902ce05a2057c411081618e40d384050c66081c3da87b10f5e18f420780550d9e02bc5f08c03173203a40498659065204345b4818712390ca620b801508f610e2049c0af17c21ebc31c86330ad632142ac89fd01262a5a192c35314890c6e31e8633120a13ba17bc24306e616540c68a9b0eb907be2ef83ab0f0a07bc147c8cf04ff22243fe421b8f6a1ecc331869a83e311ec03641dd882e38ba09fc15f0277105c0734137880a0ff40ee8397082e0164220813f026e04ec13f41698c7a18cc10d413b8f6a1ec432186710cc619a43658168826f110420b81f10ce2198c626867300b211043d987b102be1cb439781370c6610142088205082e1ebc207840b07fa19c47488b8115b22f440ef813a82d33154626870318a104fe20b813502d2016402a852b0c66101420882050f6a1ecc3d887af0f4a1b3c057813f1732282450589d101d2176c3be83251252231c3e088a70e1e19dc33a89c9065227d209bc4170c7a18cc1478441181e19c432486590ca6057c277813718490a3e0ee840507fa0e5a13fc63d0c6607c410dc9051c3613ba0f8c15f0c9104ce0998a0513da06fc4e04133826628ec0d98aea83bb105c163816981ce057e20784050cb6194c17941418f621ebc3b9413f984a2e640ef8be0827b382c387413b941219dc4e44133837206c452a41318cd21bda077c0e91252024c49f40e9811e02444e840e78cda192205ec47b00d101663d787b30f6a2ccc20280bd0c66104402c8a07040e045c098899d0486039c01d87a50b2a2ab2073c0e7017a1ebc3da8059140e3a0c20286330822081c3d8890f0f6618f409880e901de1cc42b484ef02662662077c7af0f6a01645038405017a18cc208820701d204c4741890f01de04ce00687af0f6a267431e840f082202f4086895d089e00d454386ad007a2b4a077c7b50f5e101405e8633082201645038207027e2c8c17b80e90f662ccc098899d06e616540738117121e1e9431e8639133213bc20d86590ab610ec43c849b0f8219cc45a875c81d31ecc3d8813b027a1cc2073c7af0f6a104405e8633080a01645038135040d016605e87af0f6a18f4208840f081610141fe8059029e03a40868e2712ba26740738055011e2d1c0c3813516ed03b636780af173103ae207840514fe096c3478e7505e5039e31e80bd01ce18cc27586a50f5e1ecc3da8b33081e0ff4202840b00b2053c0748e27133a0dcc2ca87b1166a0eac2ef87a5028103a607387b10f5e1ed459a83ab0bbe02f43d98b330f4a18f4319803b01d22c8c075899d0b2a0dcc07687e102be13aa076c2410f621ebc3da8b350bbe0eac01d80e9164603b409981f101d626743d98b330b2a0dcc0778119158201640a780bd0c7a10442078405011e024c4ae8a99021200940b482f304b60a3c185828302ce0a020b4c7af0f6a1ec459a85df075600ec0748b2301d626743d98b330b2a0dcc3d2815f8d4a050610d878482671fdc3e088b50f5e1ed401d80e9164603ac4ce87b3166616541b9816881df090409940eb81da039c02c814f0f621ebc3da8b350756177c12080bd0f662ccc3d2863d0c7218cc208840f081610140d38139022e2b040f787f90ffa1f0c3e38833119e03ac3c2824f0d4a0bcc0af40ed81ce01640a787b50f5e18cc315841107fa03b2074c0e700b2053c3d787b50c6618ac20883fd01d203b60d6823714ae06cc2e18b2c81d31ebc3d987b5166616343d88b3501ce01640a783ab0bbe090405e863d0c7218cc208840b028226740d3811703de1fe43e1887b0ab6106c273813481cf01640a787b10f5e1ed459a83ab0bbe1ecc59986390822102c07681ad01ce00ec0778b23028226740d3811101d105062c6824106e6046c099c191151e)))) (q (q (q (ReplayFast.packedGroup 6 0x6ac4d08127160e19d45ee8b67007e061c4b18bff012a1ee2093c7b10f5e1ecc59b8411081603bc31c8093035626842ca837300a610143198061040e0204101812f122201643d2863d093a126c6f4841b001a0724597866d0eb21cb43a488b5084e11244648b17164221a429585cf0941024e029840501de18cc2088061040e080c0d6812f0f621ebc3d98b37122201643d286390c56102c01d800f001a39ac13d81c902262bbc52c8b2f034e0f0c11f85f913420dcc2ca87590e5a22cc2b588d50836200409c821f160e054c23d815e80a703bc3d887af0f662cdc02c87a51d0a26841b980930076049c049802700561ec43d787b3166e016431c862b00a62a342c38677027d024e3d787b101de3a144d087b3166e0164208863d0c72103c0b48b071046126c54680310532042c4b1406181de1ec43d787b3166e0164208863d081e024c74289a100c205a409a8b07021a208c4b18299151901863d887af0f662cdc07780931d0a26841b98a0b00b21e9401d802b00c2049e58386750272106c09340618c7a18e40308492826b1ebc3d880ef01263a144d08001082218f431c840f026a05a4583849b02ce00c408580a682d31ebc3d880ef1d0a268409a841b0f662cdc1b980590f4a104431e840f0cea04e45ee803f030e258c17e8bfe826b1ec43d784110c7a18e4207849d14d22c1c4b188fb0062042a049c7af0f6203bc3d98b3700b218f431c8135012612740b44093826a1ebc3d88a0b04821ecc59b80590f4a18f431c803b02d60dcc2ca82330cea19dc5838a8d0926018c049896301020cac299825c846704d407781268437003c006416b826a1ec43d780ef0f662cdc02c89a102d601945468677024d05ae07787af0f6204d43d98b3700b205a65838675024f1ec43d786390c6615ac0938b26826b1ebc3d88135158603bc3d98b3700b21e9420d8169160e14bc33a859102d600ec239885f111222f43aa416b80b21ec43d787b3166e19d45ee8911082218f431c86330c56103c20581ab16ce2684021803f030e2a344b18bff057e29fc0868261015a37742688113193a170c61085b1165d05a620d87af0f6204d45618a0b048203bc3d98b37122201643d284110c7a18e4319862b081601840d5849b1342024c1b985950102006c0b38b17015a14ac2ee8a7f151a19dc5ee8b670eba061c45a88b717fe232445c800d10d2220c08984c10c46308424f85af0b862cba0b3c12f0f661ec474340618f621ebc3d98b3700c20dc41b98a8d00ca2682030c03b0f621ebc3d98b3700b21e9403089a10b2a059c33b8a8d00c6258c3ac80590a660cac3d887af0f662cdc2ca8241116e22f445c88890fb61fc407c8191011e046c58b8427164d059e3d887af0f662cdc03089a10b2a11ec01d824101de01643d286390c562f743ae811b116e22f459388b91112109c44187f1162e063c29585dd029e15c40afc5871655018601d8241025e1ec43d787b3166e01643d2806100ca258c546832b0a6619dc3ab88b70e5a22e421387db162e023c07c41398a5e19d42c8885c826b04bc3d987b11d2d04be32d865901de1ec43d986390c66102c20280e98ad603a2093cbdd0ab2320a077c7b10f5e1ecc59b891100b218f431c8135024e04e4077812f0c86196432681690926005c583800d0cea043c20f813f99222ffc2bb8b2a825f1ec43d78911025e04e609387b10f5e104431e840f0816000409b8139006e00c401582b50216258c09f864d043504e609c87af0f6618e431585870e9a059c3a44139824e1ec43d78001026e1ecc208863d081e00b401380350216258c147864d1d1a2bf2093c7b30f62049c0af872d02d6049c0af87b10f5e1ecc59b8911082218f420785690e5e192409c866d046600b4013810915fa265a119c7b30f5e18e4315858702ce1d320b5c12702be1ec43d78911025f1ecc57a4127826a045c3d887af0f662cdc4888059082218ac1fe8081002e0274051896314160cac299823309a20c940b5800d021e08dc52c831b025e2c9c398858d024e26841b98a6900762d0a097c0590a660cac08b87b10f5e1ecc59b87a5025e04a456189a106da0e8c2ca8b110eb10c6e326816c82d704d411984d100b21ebc3d8809d12c614cc19580a31416005c04081170f662cdc488800702d626840a2831b028505ae24f80590a6609143d887af0f662cdc31c862b101229641948b2109522cbc2e981b303da1ffc421888b1cde2cac229816b0b0d0ca602c8533065609143d887af065202ec2ff81b101ea2bbc3eb88d510e2140436c82c115690c9611980590f5e1ec409a809d12c614cc19580a31416020408b8911035a0e940888325101229640ea832909522c82192c111026a08cc26880590f5e1ec404e89630a660cac05180170102045c3d98b371222268472b814506370dcc2ca872b168600ec01e803f14d22a3474a8b06846701643d787b1026a02744b185330656028c50580170102045c3d98b3712221e94208862b07fa0c9411981ad074a044418d86730c9a0da41f78b2106522964404823b1342053c17b43ef8f6a1ecc31e862b0a3e147432f844d0d310da6208863908160094018802d035238b457e4329848a02ec2ff80f50fae1f7446a88ad10021fec11083e503d50c6e3d887af0f662cdc02c84110c7a18ac207840b07fa04fc1478029004e) (ReplayFast.packedGroup 6 0x62e121818a831f090c0c747818f521e023bec7a90ef91e0e3d487828e171eb438547dd908620b23edc88910bd1f6644488068fab20d43f447d3906a1f923e8c8350fa51f3e43e87d08f9722b443547c7915a20a203fc8d500fd1f1645187e28f8722c444c47c19186223a3dec8c30f9d1ede460888c8c47222c31147a5910a188a3d1c8810c450fce41f83f28f1b20f41f9407f8faa01fa3c2c4151bb9087e11f821e844308fc11040f7848a03da111c23f044505a6126816880c3006c03041658042059209cc415027104d620a8134826f007409b4095848a02523aec7ad1d550bfe20a82fe843b105410e4757885a26323aac4151cb11cde2cf8e628e3f0df4738471d8032381238dc4151c611c6600e8e1c821b0934086410b849a042a101c249040510e620a843882130934084420184920802102c249040912b620c84ac8477091c11d4237848e08da386c7b50e3d1b6e3da871c8d5b1ed438d46a38f6a1c6221bc415086d10f620a843c886b105421a445d882e117222cc41708b1116e20b845a8357092c0d541a78496069a255c419095512be20c84ae846b091c11a4239848e08e2344c7af0f4519e63d8878c83d309340f44147882a051a30dc5e71cd117fe1dd8e3a8bb719ac6df45af87e6188c72388408b5b0fcc42188408b17089406d45718cd21464018845e8ab703ec054452f81f60362292c4b50841140620c831a89ef007c00644c1861600bc0704441888210b43d987af0c7218ac3a587490b0e0d8c62044a1802a126a24cc2e7058d125e758844488e70c2c01782868883110463c446990a22304422842488a71194228ceb3088511062208141872a0502218c7b10f5e10c2227c419089b1934324443b86a615b413042f78f6a0bdc21d867b0cee2bda21dc7b50f662c6433c8af8863f1ecc18f42f78f6a1ecc17b44318b7e1dc2192c0151bc90c7e18f832514c619d452e442d8cde107e3d887af18f21dcc1ca84411881107622386e108230fbc42a4329865221521f7c8b111410db66e1884686d31a9c02a431f8f6a1ecc18f43299162228437142338f6a1ecc3d88232864b19dc33c8aa6863f2abc530867b15490bf6089822503b50bde5408a830cea29ba14cc02d044a0382147c8c3113d09866f5827684bb004c006423396622a1433d8afe8433009443a42178c8e190c00d8438840f119421040598db61b6402c40718cda1482037c071000201ba0d4c24102360dbc0c8404f809e06a20f4c547067e042a0bbc4970c6e12620b5c53d0bc619020b4c5450211059e124820682bf0324735414d87561e0a0a3c0150c9e2b2a09fc14d0006051a09cc655087104d632a843c825f189431484ea824f166430585370c8103ce01680d881df007473240ed84820e9c04681f281d7207413a40e586160b22062caa10845024e00b800c80c313440534053915e013644487de80971ec43d787b3166e01643d280ef00a619cc0308e851342090c1b985950eba22dc45c87db1152024c04080c50096258c19585330e1a03e4369803f007a2c1c5468689009a2c8457680ea809b18f4315844d0a41012e3da87b3082218f4207810b009a012c35040c5812602043d887af0f662cdc07780611d0a26841b980530ce61e942ca875d116e22e445487db04860164058809512c603240658ab516420c7c29286d90e190256195853301e9024e3d887af0f662cdc07780611d0a26841b980530ce61e942ca875d116e22e43ed824300b2104431c8633081610141038a0b0126258c1958533012a03140588031005e03d407b808d011e00fc01e8a9d162e2c1c5468e711cc61cc2062c0590f5e1ec4030809312c60cac3d287b3166e03bc74289a106e6014c33985950eba22dc45c88a90a661c34369863d0c56103c1fe80c501ca00d40198521063227e2075c6d91569039607580e51746061c5d340eb96ee061c5bd40c58f5e1ec4030809312c6025402c8533080a03bc3198411040e282c3d98b371d0a26841b980530ce61e942ca875d117a22243f888b71172220c121862b07fa2d2c5a38b4f031e07a40a786230476085c52c409580b20cac3d287b10f5e1ecc59b80ef00c23a144d0837300a619cc2ca875d116e22e445485330e1a1b4c3ed8243082218f4315840f07fa00ec0158029004e009407b823b0a420c6452c8b21018a2ad2049c4110c7a103c08680250211018602980610126123409780ef0f621ecc31c863308d1024e20280ef0816014c03087b50f661a84158812f0f623752030c12f01de1ec43d986390c6611a43d887af0f662cdc208840b01de18e40d589a10b2a0dcc02986730f4a1d7445e88890fe2090c049814f031e018445b88b9110622d446488690c7a18cc2078405083602540938427162e04d4103810d1416258c079803d011e2b0c54680eb01d904d602c852b0f621ebc48887a5082218cc315840501021ee41018a0b0bba188c260849f0b8616b459741278f621ebc4888061012a1e9402986730822102c0778639035626843d98b370126053c17b812f0c661014593843d0236282c10181130431025621684f6812701843d887b301de18e4029812f0c66024c23c8468812718e4029862b0b0e1ecc3d786610e9101863d98053025e1ed40bb405381de1ec43d787b3166e244402c84110c7218cc205840500c2080c10380530126)) (q (ReplayFast.packedGroup 6 0x10b432d827b140e016422d427b881e102c32682b68467003c2ad4161809610c431e862b02c2110428f882082c32a0c202840f05e6102c15b8645061609ea0a0c3a5002a012c218842d0c7a18e4315840b1042117428f80fb0f0a05840344059956a0b1202ac04b081e102c15b84310882208455a8a5c80972b3c0a0804b18ea1c0c57684b50c9a1964641404b80b20154220842d0f661ec43d7804b0386295458441c388622a0c31e863308521392025c059009631d40a086d700aa11042188a830f6a1ecc3d8863d0c6618ac35081c3163e2c4c5448ab31606147c27284331502033c0358a7912bd070e02c843115061ec431e863303862ce457941c398ea2b3c0a0870300b2012c36b870500aa110421f84310b22070c3ed88bd0cb210c454187b10c7a18cc2728a7d06e21d6a0e1ca830f6218f4319862b08de11c420d84e516122aac53e851f019e01044ac414180b20154220843f159e10c4541842d0f6a1ecc3d887af0c7a18cc5988b1b150a0dc43a484490d422bfc1198591193a1d6c45d870902822ce458741418a5212d4237405998ea2b3c02c87030c9a2bba02cc4310f621ebc0a08659159e196c3268cab0c6610c43d9863d150613943da8c8b154e30f45868a7b0b1a19ec21040558cb231d42188a830f6a1ec431e863309ca070c02a80590daa2c3a0e1c64d0c7a10c43198a8309ca31d457684f909e21104567865b0c8a10b431c862b081e102c20283fd096a12e44b08c83171a00c417b8de908be127400680fb0152036c4c181710385016663a8acf0c7a10c43198a8309ca0da432d864d15da13e402c84f1088210b43da87b10f5e29ec5548a8108b61184577872b028230f2395c63d086218cc54184e50f6a1ecc58686390c560a342c6842112c20c2c622458d86e221243e186b30752094455e872b1616175c2c687811d3e1d62577c4310f621ebc0a08caa85ef10b422d8a8105ed0da636a836895db10c43d887af194605060a0877095d700dc1424adb83ea02b2503c40f081600ac5034ad58c8a00d46f14ad3821e024a568c01703ea04440a548a585ea03823abc7c30d6510c663c87b3085a1ebc3a587490c7218ac21887570b0e18ac1fe823708160d9456888a518252b4628784c08eaf1d5c2204acf950631c2234c469088d22162b68884959700a40064ac389a212b2560c03708b92afe16f801904d120e601a858508b905860b081a68f4720e43d14ab58c7a18ac2ed830b0a3d2ab60148aac9563007c21c4aaf91a61e4a556c013053e01b254ec01315392086216840f08162082553cca3096a322a413c827094d208622d802b10412a962168441082e1922541c441082e2a0a550c28d04e52a7614f826895370b9c27341418c6618ac2e081410b852a6613c874a952f37b444a4a8d872a1262543c02b04351eee08c87ba9507194c21686489503103c1fe8031006e0c6253fc28d04e929be17d827294d300ac22e4a6380562986008800c94bb0b243d887af0c6618ac20283fd072e170c3b84a5985ce0b1252bc6530c9129562248748948b05bc11b4a3b80560032505c3950591282625485c0940f00dc15a4a058fa2216a4fec363050d0c7e14f831e93f3119455b49f589ae12b218fc02905050bde18f805905ed27b623289e388422746758844284f7103c20582bf056e00a400780fb00d2029c00680d9024a09ea0e1c1c3046d27264678782938308dc11c89a1805a378a4cfc0210871267619986da933300dc143499787ba08e24c6c065070606aa4b1c59f0b2e115a4b0cbb3176a190234ec4610d392576198810c927f2ffc5fe84129253197c324491d8a721c82488c2cb1bcd243e11b80e0920b0ed4196841291f719a422d48d58a7e1c82464c5a3034d231e19c86da915f199445748c39a02119c65948c188d6110a45cc7010d0122de1a982749163350c2328d3c915f0a84141452588da1492456c33f01b922a615788a3868e2b22450c66308b521ae246886a913f1dec3c7877091330e0c15b488f803610e2446c6590871222e6eb886c81fb03f4052488986921cca442cdf3088d220e6f9844491031c0c340487d83aa09240fc864090f7123438d4879802a11ec728487588ea116a438c66308f2116a436c28b04a921ae00a871a90d3198c43447d98fb20fca434c47908b9217e25985530879217620a864f0c9121662358444908b1dec35a4393871a0e4a421c7790eee1e743c5841290830d1c14e8ac88fef19743fb483f8a82042a1c9c393082520f62d4814886970d2c136483b916a20e674e8780906b137c21e483386821cca418c467088920be25a8559084920b614b8254905315b4278845e904f13c422d48098f121dda403c8490f861ad2400c4151c351ffe3bd87010d5d1ff632e843c8ff31974010843c8fef008413647f1822637323f7c11103ea07623f5c4170fd51fb623d802b00d11fae01a87b88fd322ac3d242718ad2196417f42418f5209c2057c241015d1f963d48ea08fc71eac55641ef848207ba3f0c2411c1d06a62c781a8809f0e0c02741f1802a07c20a6c7a902991f7e1be8e1e8eb71eac3ad41eb848207aa0f6c24103d907ce12081f28f271e9c3c947958f4e1e523c8c7a70f2103c612280f08eb31eac3ac477f8f521dfa07cc24501f103d612280f48e1f1eb43874191848606420c6c2430319) (ReplayFast.packedGroup 6 0xcbc19986d69683105c20c86eb0a72146a0c7c6450e5a1ccc1dc837d082503de1b98595031e2d0407b4b6d86ee0cbc13c82bc96d30dcc3ac4b678c2a08ea5b1c0270305085e268821696bf167c2cb845c85df1894318851e85db0bbc175841285d30ba4176841296a7204c4494b4f8a1e12b20b2c41708922c344cf85e902c92d2e28a84ac968f15140854b39850a0f5c1ba804a966f197413544ed99d61c0c67641698052004c0b4837f06f213b41354aad85be0b1a0b4c06702d22ab259ac49d08b92c9e5938b33966613e427e8d9a966736a427a8da096630f8430a8238965f356c6ae87031ab12cb62f2867896570b1c16482dd05ae2ca61848412964f342c68184f31a092c7e16f8b1e964b0dec2094b238ca205b2590c28f112d2c7e16282c70cf62bfa58ec6670cc214a258ac5ef16292c6e16f82e109dd2c661ef83d50591277e1eb89de962f008432e8b00962b1ebc33c83b3058d1ff63fe84ac8def1bdc589c6ff16230ccc3904b0f8c0616342cc859702c92c36093860b02ca165c2c647fd804219743fe84af133e167c30285e10a6e1632585cd3b0226353a584c4ad0962116c22f816b8c0605aa57fc01905be2afc5778aff04d92c1e17a82c4960b0004580c2c7058a09a41368af7075a2c0257fc3ad15fd2c0e1ca81d896030f4457fc32f08252bf62f8816695f317b40b34af784da0df41344af580260ab41344af380260ab41354aef85be006455f837d04d921f601b887c95db150c3864acf80260a7c5674adf9b3a119c6c94ad78bd21632567c269076a09aa55ec03708bd2ad61d6826c89db190c14244e989da18c42744ab38c221a223e8c7d1109d2aae233842095530e0c0bc49998ce22662553c187008d2a96447868295331a5c15f4a8f85920ebc1624a8986020ce4162416b8b3205aa542c30d14152a0e27386cc95030b9453ec38b058d29ee1738499015602a41d881cb002e080a53cc4cd08ee163252ec671006e0b241418a55858a0f3c50cc37713ed285e16489f7058905d61ec8175140f183c11d49f7866a0ebc20949eb8502277e1e782c8934b00bc489499b849a092c0148013053e019a4afc24d048e244e18580d886d319b41b449118966109205ec247049202f45d7807b00f23194608891105822692488c0791822282c63b40bd849a091c12480bd01b2257c003871d170a01d448840bd849a091c12482c11226036c4cd80070966074c05e8c110e3a01d45c24913858209341238249122602f438e8b8500ea01dc6088c65134b075c4c1c5bf18ed244e1858c3f05820bd431d862d08120934123824907f6092c25989a518ca143c62f8983170a01d404580871822244c48f81d302262fc41b285870aee05444ef49838596093412482df014e30b40078982934b0934123824900ee01f45c28c11014e000c0e9499b849a091c12480db095a000463280a700ee2e124afc2cb049a091c06f84f112bd02f61658c2d049a091c05e84f10982037c06d8c3f05ea00944c1cb5911170a2c139888b102902f61658c2d049a092c4af82f506160b0461f80bd101637146e1827315420a241458c6b16b201bc23084830886317a05ecc3f0596093412382490c7e18d4125898318be00c406d850f18ca01dc03e8b8518220b9c0e98003014e21b427280bd16b1260e61f824d04960954144828d051631ac5ac806f08c212342218c5912e321446e7842092bf30b4204824d048e103406c80f3006200940178bf118be2d6415a8c3f0516257c405886c92bf091c1258dc51b86111c13a815502ae25c24acc247049224466088c77072a074a482c24d048e092c4cd891b017625e245ec63b049a18d4125802900ce0054008856a8ddf14e437783330e1922ee23286810886223e6f9889290fb19c422d484d8c861b4436587d58a7e1c320adc15b088e1f5442d47b9804e1ee2421c6670f2e1d22411c3d30c12074411b482181f6003c11980a70fbf0eec10147db8cbe11323dace3f05a11ece16482c5075e0cdc17947b1899e12b23d7c3bd0d8e19e20d5c5a9070e06aa395c5990b4e05fa384c5a9034d1c1600b814286d300d41b44181951e06320bec17d000e060236bc6470c8a1a6a36ac30d14b11a3e270888e8cf70b141e882c68c8302b405383370215052e0a5814506fe385a025c04b120918f602588428c73012c43e439380960e4a0b5c04b02d5049e02581268c67012c726462b809639822edc04b0fbd16460258e668b1b012c32044138096104a2adc00f005a066c0b045298e1a1a8c199847185b60b12237c04b058a0a0c14382db06ee104a220c5ab086713c42584431896610b627884ac88530154529441f836627aa207c84d0845102e34089110d65101628784b087fb0d8c14243698b0a117a17bc601079a21fa13dc3ef1121097e4fb8a4303622b7a0e1c9a5143206e450b416181f601a20a0c395058d03a641287fa80b30a24341404b80962a9202acae90362280a025c04b0bb6107a025c65b00aa102c025840f0d1e0afc220847b00b20adc21687b30f5e2a641624059809601543478a830816103c15f806300ba208c0e186450f661ec431c8633080a00344c18ad701d101560258431150618f4319805904be0154272864d02c10156025805904be10142078a830882281c17986450816193c15f814100a9016622084310096))) (q (q (ReplayFast.packedGroup 6 0x2e7421088471b8a11142bb8bed03e602fa3fac0b5100a1404126824701b600bc3f087f5000e25624aac0c1016a093412380db005e001c40287e1095a12cc2808c4712aa1fd44ac49558fc22d84126824900c21c7413f8c7b18660b2c5ce846292831e5c73e49358ca615d2060c50118d502d628080b5177e01e460f85bf195102d61268249016a01840608b7300ea2502060c0b5049a09240308976816b12b425985010c7618b412682490c7e18d412589350cb6194c27780b512c2254c5d58955014a0b2c55b8289051a0a5c5d68b490052019a05ac079016a30542df8c88816b01e425686350c7e13bc25985010492092c05a8421084a118423685530ab225145aa8b4d0222005c0a240b5816a01e4280863f081a1c844238dc3051e260c6058c2315420304606894d184d25de039807912d72df42df8b9e92af01bc0348013056d255631a863f0c5a18ec4b0846108da25145a449538c6a18fc316863b12c20204007849d1692254623680b8926b106420683fb0c9219bc3338319017a0b12060c24d048e1c0c72980c1016e24d24a6c66b061a1bea4a2c24d0496003c0c0806892832ea42df8bc69007200c05c4931848e092c4bb8155148d24be01680da817f2fd455b8be8816b093412380bf018602d44984923970a24660398bae922718fc31a885d0c92192c2774805849a091c6f84803849a09245d1894d010627ba3fdc63b049a18fc125806700de005424947f580ea2dfc5c78b930c76102412382490c7e10345a282bd09360a4423589c3035e28423f0c24d048e00c428780da830300ac31d824d0c7e092c249818100dd1d1e5ae8c311116310a310cc6104a9118e1458ab68443093412382490006001c11080a6852730642338b5484ff09341238249014a02ac00082218952036a10fc467017107ce5a8828b17d107b6204824d081a092c007806700d2396c15b41eb8ebe1cba0c4c63b0c5a18fc31a855912c10606204840d057e00a415b40b9849a09241258bb1170a005c05c89231232060408d8bb3129d06061268247017224bc12589190492248c5c280171762000c00081eb03da2ecc0c4894f179217642c78179030207cc110821f0c021d1c4ab4221849a091c4978249035e248a10ac4fb05a507ce40188051c1a13ec0f983eb031906061f283e7030207ca0f6c24d048e24bc124892303aa254c0d98bca8313092412680b912462ec45c280170002000c0f58bb3129e1764123892f049624640a88945035e07b43fa846303121d1c4ab8601079a08820c4c0030492091c5c28017049a02e44978923035e2f2c0e9800f169a100c2048019081a0fec5e7800104fe0a4c1258919031218d403d821517b61f841ca89950cf2255213fc24d048e24bc125891902a22514204840d12720ad413c80d9128202fc5d041eb849a091c497824b123205ec4a88153179102e65c2800f002e00645d8800300021024201840d07f6261c5a68bd7179e09fc01e80b90ff618842e985d9081e03141d18323122602cc0d780f501d207aa489cb4d007a102420682471422244c52047fb8002000c5c28019002e003c4c3827f0172091c124896b0ff6075452081b7179525ae0008003170a006400b800f130e09fc05c824704921fec0ea81af179502e65a6803d0812091c124840d049626bc4e182b5017209e40bc89dd02a22f2205cc249048e26bc12680d90172274a3fdcb85002e003c4c38b4d04fe00f42048019081a2ec40018001048e1fec5088913856a0934123896b1436244c5d04a1b849a091c124807900f602dc5e58bdb147a2e9c0e9496b849a091c06c8a1b016a2e823fdcbd70806102420683fb179e093412382490c7e18d405981af17422f2c0f680db01b2074c3fd87c712d62adc16583a7064602ac25484e50d4a0b424b5c24d049212cc16080aa84ff091c124824b12d625d40d7827e817302e45d04995849a18d426b8a7a84ff000c1248247170a005c4c38bcb03a60754125896b176218ec31686350ad626442ec81ed04fe233c4ca8a230b812e9e16084a9015526563b6899507561e02511c98704922e1400b8003048e2f2c0ea85bf17cd261e1258a23049225ac5d88b85002e006420484031766264408f8351130d2e9631d862d049a091c31f863505ea02e45d24a23970a003c00b80191762000c0008a2316ba061c01e8bf5177a18ec20482490c6a103415a8ba713852e9606c8960953f093412382f5016a03645a44a658cc22ed2511c00100062e1400c8017001e288c01e8b589447288c2048247049210341258bb9135e270c15a82bf0cca299413c817913ba05440598473174929961248247135e093406c89d301722eba511c409049a091c124840d04962d5c0c3803d17d205e451189af13860ad413c80d91786274a511c24b048e2d5c0c38be902f200f4204824d081a04645e08a6514460ad413c80d9153e2f0e05c8baa978310242018350977b092c123836302f12ed63268bb49773046c08c840e976b1d7c34f4bb38c7618d42b54a67849a092c5338989007a25125d8c01b17092e9e08d856b14e12e8e1268249010e022c4914b9d88da11945b04b9989ae1b3c3b684ae972b0df41ba8284956b190c156841305ba2ad41634b81844a0bf40898b7b83a6179c0b34483890600ac22d4b778c9624a25b8c06d00ce16642a2858c8daf) (ReplayFast.packedGroup 6 0x14cc57246a9848e28cc12483cd078e04cc39e8ac48d4f09240da89e7048e28cc1d183ab15721c9402a46918496263c12489e7048e28cc11e83f31caa2a2c74e85d715c617642c7811b0b5e08340c642d3951601342c982d28baf1c8c02a85df0f0114c6126894b064e0cac5358a3915c90f0e123836b0e4e28921a1c24711a21c8c1a1427d848e09241df83c5145a1cf4099421586de0c9c01e83f3042a013413e43438f02294a169c03f0a62064413ec1df01f106d60da896f08120934123823d0492103412589b9124e0f0c2eb8a0304fa1c9439189d9027e27ec1cc836b023a163c59e8215138e28e44ff832b05a613ec7118191068600ec01f824f153227ca10ac03d064e08540c8427d8492175c501824713720f0c474896f0c7e103450086910e4227fc353839b0732273c4ec87290c9209f44e3867718d509f6204840d04b60adc13e82c88d4f09241268927065616541b987ab047a16b445f8b688d23092458245d7848e09244dc83c312de0e7c2eb8a0106e616543d48249049a249c123823d0c7e1a44339875b116622fc46985ad06460c7419589cf13aa27fc46386ed0da61e4409946918f5209241268927047a18fc2068721103e27fa2ebc39f0f521dec123824913720f0c126892712de08f431f840d13c21dd40998caf0d221c8465489ff0e060cac3c888d711b23a742d6878106d6175c4ec872713f51a466578249049a249c12389b90d2227fc35386a904be273c4a48b6f007e00f44f98697138d2526126863f0c6a092c59a89490d2e12346fb806692930934201840d049601bc03482b112912cd60128027178e0824604469184920934493824b14721a444e3806f007a2dba4f0c77b048e09244dc896f04961cf439d89e102fa05443bb8c08946b0934123892d065628d24f4c247049228dc0d989e8883f091c124841e92d3091c124824b12d206cc4b947f387560dcc2ca832b166a1f243f985ad041e082c5a2c09503be063240fc32b103d2cd645f875894a328040d88a50960b23a418d497b8362177c529496f848e0924125897b036225ba51cc63f081a1a4c39047d9904a1e32111c15106ce1f64111441f883e28e254fc24d0492100c20682f30036029a537cc1b16fa12e46114a6989a2006c56184af169e18cc21c4a5f96be163208fc11f084928f619682f29447178c40447df8bce1f7a50ec9871669286e301858694330ae415f837708e5284e3078236941b028c57e49ef866e04324eec55d0ac616324e9c4cf095d271618982c8932b39ec0b588fa930f117429b845e930b12bc29a84b092ff1e1c3bb497988da0a5c41686810f82202a373c6e70a721c324bbc47b14d125b60018e7892d715642284961861e0c0c2094835803620d20e3c003038e02b20afc2e714b2126420a84e1003602a40af80ac8947128c21249598cae2c124aac3cf04da2864564494388ee3942407c0111bc91f163e2880e9277003c6e549378f621814257485d8cc22172491c30f01f6104c0ce80668feb0e4458c87788e8f00c406d40b38c6a18b405985c30b8202f40a0427f8006029a05ac0b500e601ec5c840b5977601dc5b940b3816a12a405986350492093431d87f500c2029c00b856a816702d425487470166196421e40b38e8e09341248061000602cc05f81af835a2562059c003000209fc12682490e8e018405980b509e2091c12580d905ea06bc0bd81790ada0d4c1b1826116fd06be13f824d04921d1c0308015168a007c5ba80b3087e18ec31682470496161c5bc8577030e25e44b681af12d509fe03a827f016a12a43a387f9049a092403080b3087e18ec31f8437087a193c24d8923087e10241268247081a00943fd89a5056d200e16682548e8f02cc05a84a90b561d1c2788419049a092449d856d0aee24dc21f863b048e18fc1258001000605ec5bc8bf5001e12545a88467100524ee21f863b0812100c31f840d07f624ec4a18b8d001e12545ae880308d60c6c6404943887e18ec31f8943002e003c24a880308ce2d342ac8853888e214c2a84943887e18ec31f831b09262e4c2328802927709341248937814e2e123facb850e8f01d44c18c1083131a5c24940b381660624491824d048e26920c4c0b50952092412680bd015502ce05a84a9049a09243fa8b4f01662eb403980790e8e2dfa059c0b509522d3c2868923081a0fec18c863b08120934124863500c202ac05382cb0002006400b800f056a15ac4aa80b317422f345a6828b10da318453740b3849a092c0598bab18622d5c17d855914be261401e89428167093405981891276250c14582fb1691062612681890ab20bec5ae828b126d02ce12389610312156417d80b316ba0a2c5064961848e09241258977051627144bf8a1314be25845dc8ba492ef091c5a48a9f016628724b0c24b12fe297c01f8a9e92ab18ec31a856b049a092c6438c3b17c62dac1458559127625fc01f80c48feb02d425487f5188e18ec204824d049218fc31a840d0496020403080a718f6006400b800f056a30cc5ec856b16c212541458559017224ec01f897e8feb2e3c03a8c190b7e32623a3c0a704ff000c4ac41f3848e092c01a80c18b0a05ea05fc0bf00e601e45be40bf96e601d45d440b5816a093412380db005a00bc06f82f5100a1f8425684b3049203044aa87f500c21c7413f82cb0e8e)) (q (ReplayFast.packedGroup 6 0x46e1238213017606c41ce896f047a046c30f858f0b2a292c29883c30b5a0d0a08dc247042602ec0d8896f00aa1a94124811b06ce0dcc1b58a2d0a62289439e81330e4a10a44bd814d118a234c3c985fb0e82293208dc24d048e084c05d81b112660e744b780550d4a18ec11e82490c7e1e342d68e5507e61f1c3e588ab11a2383454582d31482046c10a81e1031a16bc4bd85dd03c6176412f819114961aec01d84270d321274339813c831b084c05d81b1048e29041ce80550d4a18640f2870b0d3206341268247042602ec0d88933073a25bc02a86a504921af435d81c31486023416a80ed177213120f2c6190162091c10980bb036223b4126893300aa1a9431682490c7e0fec36984ff1492147c290849f0892112c52685fb02661a243bb86c11486023c26141e1847a02ec1ce8e55023616b4468878d104a09341238213036224cc02a86a50492079c07a8619011a023c0e1825f0d8e06363c18428823709341238213017606c4499839d00aa1a94124852d0a66097c34c86bf038602343da40bb842601541268247047a0924206824b11fa28cc4c7894b03c2046c0f285310f561654329897f0d4e04cc1e6818d15ca0e9c33980bb15c21b9c32440bb847a084c1238a33049a252c125898f03ca14c43d585950236078412480550ca623f44bf86a702660f340c68ae50c021a9429380bb03ce0c8c54886bd0852177c44389c883cf1e342d7882503ce03d21d3c7ab0d4a1f943ad8ae9117e1af42d683231521079610986a902360784126894b0496263c1238a3311fa0154352823d0492194c4bf86a702661e9c0f28ae5065606342d6861f0b1e234457187830e462ba20f2c0550ca623f4348411b83c209344a5824b131e091c519821300aa1a9411e824907e20d9c1b9836b079614c455c873d02661804392872708522b8c2ef858f02361e0c05788cf011a023c4438a9104be14cc35f8ae483c3084c02a83eb07da0e9c0f283a303c20eac5488ab915d21af457286df049a252c299824b131e2d0c2c7859515c61c9c29846df95222ae4126894b0496263c47e8409081a00ec01e803f14d62b7412d8e5b057d04f6195853302791a9e31683fb0d3715d434445f98a661fa43ae45d7848e0924109805512fe1a6c08e81b312d2092c3918725027e28c408d8be6823b084c34d896900aa25fc35282470492092c47185d7026617e43918725027e279408e89d68bf3091c12489ad079a17e420f85d10d4e1df234dc05512fe084c3528247049206e40df88e10bae04cc2fb83c50d3626fc1cf877f0d4f2abc462469b848e092c12489650e461c9409f89b51352047608e8be68d33091c12489ff0362293a348c63f081a1d7c2ba870c8baf1ce452b4531842614c457344298426091c12484288a63091c1248a508797084c1238249158a289c0d989da8527124c034421380aa25fc123824903ae30a2108c5150961083e195870a841b135c257420b82a605444a341ed8f2e1de2074c0e901f103de60a863b0c7e0a4c06ac4950171015602a82cb058d0156123824903ae015406a8c1b049a03dc605871d00ee2df207bc2470492075c02a80f70eee30a20dac64d0ebe1a6208fc64d0ebe1a6a07bc24f036a091c12481d700aa308c06a8c1b01ee0934125877b0d6a226c44e88131bbe07b460a8dc90842095412c855308c20a241a0806f027e2d545e58041023e24920f6ca9f058d06d6123824903ae015461180d501ee093431f863509d6139420a801b014a0b2c32c8c290ef219243bb82c90f1e1bc43bd831b05ea309c35a8c1f112e1c0c14786de81ab091c12481d700aa12c425781b51846309c25982c705960b2417a84f1083218b431f80d5181a0c2c29086710c92193460f81c18e06394c59086b281ab309c31f840d0db612cc16482f509e20b1c20c8c23049a18d41fd824b04de0c643f080d51832070432481ed16360084106846100d22d54235820a841b110c42a83ef1ca6082e3308c1e83db09bc1658419049a0924201840d18160bcc03081ed182a2d54149846283833064137863b081218fc206865b0cb2193460582b7182a124c6f08c1e836b12bc25982c705960b242588419048e09240eb80550de614341868c19181a192432d86590c9a302c60a8c1f051a27e207bcc1b1846093412484b314de12d4055871d153e305202ac0f70382015207bc055048e092407b81b7135903de0de8055836a23f431f840d00aa2b9436d87db0e41015612581b5131e14c4573859506e6175c47e824913ce09344a582471466102411e840d065614cc3f9805501ee06341d183a703c2079455c8a9116861ca401d803d14d6096c38f8e21057d03de47e824b131e09344a582471466083c10583cb078e03dc5518ac5063600ec01e8b6d14d506361068533065616bc1f981e303ce0134545809504120632106c32b0426084410683f3009a2a2c5a245318bae06d4125898f049209344a5824714661a9c298836f06ce0dac5358ac5157228e439e8ae5026614cc300824b131e09244f38247146608f4393872515c601542ec858f0f45175e0da88fd048e092431f840d0f5a1e9c57281330db61c84372844c8a6306d435486a70a62092c4c7824913ce09344a58247146608f41f98e5515163a743488a6b007a06a42eb8ae28d2306d435486a70a6209344a58a390d22) (ReplayFast.packedGroup 6 0x1d4c42143e79c220f24592884287cb1194550836d08450f3648884ae8797119c145840e87930b8c53e43c589aa16321e1c5c500990f060b584b084870b6418282c48447090c11142f780262ad211fc23f05ed0efe20c89c0836317a40d84169853e05a21d5c01b12a50e9e32d895482cb19740b2439f882a2c3a1cec3d115fd0e6e20a8b0c873311d453c4373809a18f2057c3ab015d0dbe12187e2831b14d40c640538656014a1b3c4cf126d0d0e087880e864f003c3dc431d861227aa16aca5d13310586007816083df1ea40f741b58cc206d208fc661023d0b4e017895a8577196400f85691ca10ae615d840705710b46170895884fb005c56d404f8496013a0f8c02b03e10476019811c8237195c08d40bb87aa02ea12fc3bb141908f63088b40842b198c241421387c22d9a107c6711581079e32a868e83cb0e1c38441e18bde1eba0e1c5a7131906fe32e899e837b11b421141bb850a0a1c14e829b165106e600680690222044c0dbc383034d06c62b5863709dd06a61de85eb0cf1064632d834d04cd063629b888c83170fe42038364829b108c21085d50985014e29980f500a6083a09ec5c90c4a171a099c3ef1031047633789fc82370064178826881f3190c263843901e314dc25640bb8ede181c34440ab8cda2af202ac4030c6a1dac33c404d8c5a091c12483fb00aa1a94109804d01e206e40df811d026602ac30c861d0bea26cc05d89bf073e1e0c46688ab03c209241268247123e1b4c375820f137502ee123824904260474099804d01e206fc0dc8055015617cc4db874311c2192436182c68157091c1248213023a04cc055804d01e206e412581bf12ca1654126891f0f560154352862d047a0fec05d83e5077e0f044d589a7027a03e44df8783119e221c29981e5137503e602a80ab0f56084c02680f1037206fc123824b049225942ca80bb07ca047409983bf135604f408d87dd07d2093448f88e10d4a05344d8818b03861b0c07c418b81220b420a6c6c7058d04f6123824911c217442e789bf13621d1436040bb848e092410980ab009a03c40dc824b037e25941b98595049a247c47087ab00aa1a9431d823d0c7e02ec0a681c30736046c2e885cf0b9a26fc4d889b50d7626ec09e86730cea26bc21386c10cda124a08dc8d10d4a091c11e82490c461e0c08d89be829b09241268247123e08f40a686230a5a14cc4d886bf137505361238249029902ee0558213009a03c40dc8247049609240df896506e6093448f87ab00aa08f40c581c3017605362e885cf137e1b1c4d840bb84260924123804d01e206fc11e80ab0f5606e4126891f049625941b9818b0386165447080550d4a1024206814d137e046c3d288ab0d7a1b0c4dd832b0bf202ec2d7867313460e644d4825b0c9219bc15b418b87360c8c2d6414d8156084c02680f10372091c1258249037e25941b98595049a247c3d580550d4a08f41cf87830b5a233c1958323110e26ec0e1852d0d7e26c208ec0ab0426013407881b9048e092c12481bf12ca0dcc2ca824d123e1eac02a86a5047a17dc1e2811d137e17441cf8783119e234444385ad0a5a14cc19189b113761afc0e1411d81e20f1402685f70156084c0dc8247049609240df896506e6093448f87ab00aa08f408e85cf13621aec36389bb03860cac1cd8836823b0154109804d01e206e40df811b078a17dc0558247049609244b285950f5608f443f411b84920934123891f0a5a14cc4d886bb137503c60268213036e084c0268247049206f44d640bb8cee1d72055c0bb009a084c05581b3048e06e451b88eb0ba6015435282490c7e1034329897f0d4e175c099841f0bee0eac3c188c511a603c41f48a350f2a1a4c369870c81e302ac109804d037206cc1238a370bae107c1d585d300aa1a943c188c511a60924329897f11d61a9c09985f701e20f9c3c940f18156084c02681b90366091c51b85d7083e0eac2e980550d4a1e0c46882490ca625fc47586a702661e9c11e85ad01e20f241e540f1848e23ac39f8a568177013410980ab0366091c0dc8a3711d6092c4b9824d125a174c02a86a5081208f412483fb141e0dbc193803d0ca625fc35385d70266107c3d383ab0f062dbc46588d109f616b40d483c914620f2c3938a210232062c0a788bd06c902ae0268213023a091c12489e9037e26f2026c249009a279c1098247037626e2026c21300aa1a941268247017625bc0d88933031a02ac08d83e704fa14c42ca804d085225ec0a688cb119a13ec41281e70322077c03c80f083cf084c05d81b1048e0934499896f031a02ac08d83e700aa1a94026897b0852053446782d31482233445583c1143e0efc516803b007a28545b686730d2a1d7434c404d842602ec4b781b1031a02ac08d824704920f1409983c1143e0efc516824d12660e7402a86a503ce1a6402681c30d86091c47680f98e8a1922026c533011a0b444158e3f009a229c07c870f007600f43398b6d1429079e12388ed0c7e103435b86ed02da1c32055c24d048e084c05d81b11266015412487ad0f521a6452986bb0d7a290c055808f167506361268247042602ec0d8893300aa18b412483fb06460c7419581c3143e1a6435e818d03cb1bb40f0c7770d1106361268247042602ec0d8893306561a6402a82490646070c35f8a43011e1af43ba8499173d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ef409683c50c1216e406d80e301f6333435b8db0825b10844238dc50d1e370c25885ab0c9a190c09687071b5a35142ac836f0ada1d843a7835306c629fc6c3412d8b1210844238dc50d1e213c3e988490f861f046e184b10b56193400386430d7a0a541b7856d025a1d146a187610e9e0d4c0b788a504ed1d161468880852b108442487c3108e1f042ac8557052a111e6a1810f1a4d0a5638188810cfa1abc35982950eb20ea441d412d8b1215b42a5812d088e1ca43a1cd3b021e347a096c64d1b0a1934321812d1a851af632686431b5e351c2be87610e861d3c14688b6839f001c230846708ca331c0aec0fb1ba6058406d81cf07ba18240ae8236833f193425984f1033e1af44f1419f8c9a13c4259819f13c51d0e3218d47025a36223a0c95f0e51067e28984f109a2001c2308161128a0f142ad819f0e73119445887231a4d1ca6321830b08e60b4c52a80e48e3f132c30f47079a52043c6a246bd88ce1194663452b88ce278a095c0f50996135c25981730c9a04ac30f852b0c8635d46b88cbb1ae62aac42387c111020a2416981248c572744555461f8a2a1af2295c46708ca32f225ec1131a6504ae003864301f604ac258880501b6073c304870f078a05c40b7855b029b16943a7412b8c9a04aa096c7610e7104ae09584f10966278a095c4651ae1049e41180e0824b35c41488d6481eb05cc256851509e2193432c865301ea04946b58d931982365c3a08d9481eb194c0b984ad0a2a141c32686a30cb213c424f8081024a05dc093812b1b6633246d68729052e27b422188bb10a214ac38387cd1b9e0534022886f0f9203d2095c4ad09e2190c0958467088621443e68dd70d7604b46c282d3061628640ffc335058904b614b8690825712b428a850709e212bc30282211996331c666870308ca16cc578858d097a16240958117021e32dc2bb8158825712b4278896b1969049e3218cbb1aea35cc6b8870311760a2414882d31ac904962568507095e181411080070006190c07d871f014e187c095812503fe04b431581610b8a049c2d287310ed21d223a0c46b052e1cfe221888f11011ce61b1874e8d77000c145886d0d760112394c46708ca33243258cc682e705cc681462388da0a5c55b45cf80ce11841448ab68b9b173c35941738c9a19643298cfd1a02341c68484650b9a043c67c868f10a2373c3488207052e12cc0b98cb28b9b1ca42e68003095e12b430f853b0216190420081c90c451ca62e681728e4b13c44f645cd8996135425986590c9a173425884f11a0e27b468045cd8966194c32c864d0952343467e8baf1a0e342467a8d010b721b0c2c68465040e15646858589108e212442787c10f861f4c2234173895a12bc30281730b9a148408784f10ca6196432680070006343467e8baf1a0e34246808cf90b6608fc2c68851033e1d84348884305122dc22e6c003020e1c9409280a682e712b425786050c3e14ec29087291a1a16fc3b085cd022a05cc4214729895e12b430f853b049a1814394461f80061c7c05480a70776187a394c58d0b663432392c0070006041c29b80688e47156436041218f8a04820e7c0070952073c06d471f800612bc0e480a68e1f12a435346dd81f6000c25786dd10411c2e23387098ab21a4a378c0fb000e000c37846f388ce110a378c161036f06dc03546eb8c4a18c428d41a5834a019a353c0070d4d1b7e3ab884882671b840998aa08dbb179c05346a781f61a9c30480da8d531c0c35446d58ab20a5c0c3846d037a1f4402346a7800e1a9a361c6530c9a12ee321879716262502223c70311021acc357867d052a0944120812286df109440b8550847f15dc2234159888e21446e7820708ca215c3f3885507de1edc34884bb052e1c0c33e86dd0f560dbc11f81588d8315dc1e646bd8ca61934321831304861c8437d46bb8596038c05446b7852e01121e6c44710a621442d58dcf07991aa625784b3084a211c424828f0f861b7444f86ae8d4f03ec6e980db0d330f7411b423385ce08ca34ac28911011a4e2118eb10d1d1a462328dd71b9e1edc12a82070d561a02062c465051a0f941f580c48d1f15dc22246778ab219d62bb84651d6918f618682868c3f080c051861e8c47080c04d861f8bce12ba0d2c1a5034e169c035461d8b2e15aa30dc6250c5e161a30cc0a5015217c4101461185b20b1a300c4131cba17ee31d858689c7138c2c645f98006186c32045f783ea05122fac3c50b1a140c25645f38c8a2a1a2eec6310bd219022ecc4b1095a180c2f185c48baf142c1e245d5814a20fc05644c589ae13144fa45d38492093405245c7876e0ed42e38401076e0ed408580a4898b181436a84c50c6214822e8c2590d6a173e3e1880c8b9b190c26141fd802e07f417180a4862f0d7c18b82868b2b139432041cb839616522e4c3df0e95171e0568541014913ee003864309f60c341218287059216be1e78412878b132c1e245ad879e0f444cc45958762080a2c7c03306b22aa4142453188260d6c29845338f2e1dc2298c2a5050908d630482348a5b0f7411d45058662042a27fc3df0d1113ee1868a8e898b181436a8a7b0a761482261c7970e95120e1868282889314342588995095910a63228eb6883f17842f484ae881f12d425343f388ca11121f8c505099612b21f6c85108890fae1658b0687d3) (ReplayFast.packedGroup 6 0x1f2635b85bf0b6a1a242c685790af91ade28584af078a15e42be8ab302820e54310c25f03ad0dbe148827280ff196c03f836f0ca635ca03fc36f0c42194c03f8da71a8a044c3e345558d6e15523e3c07d1ab518861b786210cb2194c6ca46218f921f1c1b784650cee01ec03e868f1be61f2c08886208f97194c69447c986de1df23e3c36f00fe1ebe3298da686df0dbc03f8d6f0f5e1ee603e84bc8f6b01f46a547af80fe0dbc6b7807d1a96044468d864d1ae219dc12247ad9a82043c69247939a82044c6ab46b782221ada1b7c65906dd155e07d80071ba60364164861307a608da1b7c07f06de155c6c8807d1a7a044c6a945578aae12d403e864d0f261e566a181131ab11e4e10381e380f6204c38f81e28aaf01fc6a0810f022619346928d571b4a156403c8d0500fe03143ca436f86de1e4c3268d930aae01f46a945579b320e5450582f500f6340439c89c51afe365c27984a58e0604ca1b7c793096a15dc03e844108ca1e9c08887ab0ab220bc1b78847094a155a3d5c64d1a4d1e9e3268d588f4b355c0888d248f2701fc3c98d908f4719346d247938f2601fc3268da508ca1a3c6f980790e3e34143cac7391b051e4e03f8d9100fe355c088864d1a4a19dc6d24791867224723c6c39105911e0e232868e8f0337cc347477f8cb6352a3bec6530c9a36b20adc15b0e3d1dd630982368c431c7c0e442458cb619646b540c3851a1884550407f8cb201fc0618ce51b3209142b9c0751aa50916329865b036305041ca8a0b0b7e28f41de877680ff1934061807f021e091466c81111a5e045c20d8d43116201e432d865307ca1c1c16684bf156e0a340d8424580fe0444122864d0ca6148c232868f10a2373c1038075097e356a122c0c319ba09143268cea848b030c232868f1be6091432d8cde848b030c38f8079016d01fe326807e8403356c0898d4483c706c408981c99a9e1ce467d41b19a761ce467c407f80fe078c1228559018615cc232841b08a213c425884ad0bc6072432981b109de14f42a089f10106253a0e4c1c9040115ce6a181130a4701d46ac43cd99ea1ce468f42459a26044c03a8d1683c7078c2ac870908ca194c6d684bf0799078e0a78d2708ca1a3c4288dcf040e12cc35e84ae80ff030c66b8ceb08ca194c03f40b799c61ce4668407f8ab2108c4238dc50836030c24f8451088a13c42b78573096212b40d885e309de148c29e85410a7e253c57d8245016e1eb404a87d7104a01fc3d281ad03c608044f8476b8ab21b06360843107991d761dd82c68eb70ce43904757897e081a353c6a70961056e2328df31026056a0e3c64b09ae27d410682e7093229640e386050dde1d5c5cc85c48e4b07f44b0470f8b7e12c2351c0791a99174617a8e528afb190c3b0874889f71dec2e844bb89661c92110c0791aa505ce232885b109e056e2218431040d03d62df84b10b7e0882061c6590186194c6ca815b022e1a9425d864d0cb6030c21f864318b236646b58d931b2e0f2438184fb022a354c03c817301ea1ce426a84cb1afe1c7c6f986a3096216e42c687610afa1d243a78b1901760d7430884128d473164278851308861634230846b0ab6330227dc1130b7e282c69e84b105ea15dc278841c82b71a9425d864d0cb6030c21f86430016001c6908d991ad6364c6cb83a5021e1c0c6a98d3d0aee056c0b980f50e72132c6bf86a3051a13ec3878cc102ee0ae42358a7689f7001c00583a5000612c43fa84f10a260efc20e82f5058a027406c415b800e13f4104841d02b60bd417d8353050e35fa25dc0c307e2090c326865b18b236646b58d9309f612ec6bf47578006135425785e701591ce600387408e4714544e2831309621dbc37f461f87e2187a25dc7210c8612ec3cb84f10df20bd41888aa107ce221440d471f851a204440d858984aa0fac55040c38cb6030a0acc0fb00cd04ae07d80a48187030c256812b09e225ac23281590c9a35c22abcdc5047d0f9668d810f1a6504ae0ac843f0256002c003858882b3030c25685570c9a10fc09584f112d611940ac83e51a85155e21f812b00f2056400580070aae0e9435bc10f1a5d155e0ac85559a26044c68b4159818612b42788723087e04ac06184ad09e201e436085570aaa15dc0a786530c9a030c25684f1095e002c003823f10a202cc35b86bd074a356c3488159051a357427d8d4e8d7b04542df8d2c8d6f002c0038d27074a35621e6c577079911064b8868e879b0f34220836e89f7190c00384fb061a05be1ad82868187030c326843f025605bc232841b11620f96089819f80f235620b7c4b30aee053c232841b00f2356408887391a4e13c42ac84b10b560dba061c16f0c9a132c26b84b3087e04ac0cf855908421144423807909e2030c6e2868f04861c844a684bd0d6e044c6ac83e51a9d1ade6a183e51a7512f625e8d4a833f05bc26584b3087e04ac210884700f23714347844309e2067a2c4cd1b074a0a5603c8d4a8443282c1ca86f50ef1073e2be8842833f12c40058007033e073c1d286c31a61073e68885bf1a29067e08781130d8634620b7c43f02561934259841b02de11946d784fd00f2356408881130e7105be210884700f23714347844309fa04b66ae81131a8d04ae07a817302561c7c0cf812c82bb001c0ae412d8c9a12c411084d70966001c0e78421108e)) (q (ReplayFast.packedGroup 6 0x1c7c4098425037a12cc36e8cc2826702dc09985550266000c0e18ad500fa01e441241c3816e04cc03e86b10f5904ce0e18133038e044c3f241c7838602dc3ee41c3816e04cc0e1864d0f29070e05b81330ab2045c2b88643000e071c3c981c90f8e04b40f1811303861da46a741e39a5e10cc6a441c7816e04cc2b881e3105d04ce03a8079026612a40e48d09038e3342254c13300fa1eba099c079026612a40e487c8895304cc03e87a2826704cc03e80790ab201d435b81ad022e190c003841b0e5207243e587c71612334468584f10a16140c68687f30d521614254857c8e53209c137872890530da40be80d70239209e2b886431a0a360c0b8828d1b5220e4230842316a622020e1c6430b0a05f41b181c28fbb194c6a246b1839201e467c45718ae2044c3bf807d0fba196c35847dd8cb635ba2b8c0b70ae2196c25e457180fa02dc2b8865b039202dc03c8cf68ae3196c69b44e390261c7a0b8c00702e1070e598875082fb0d8c2c2817d107105c628c83130ae205c4070417d850a070c0be41cd839a1f7226ec4dd09c5209667a81c91a491ca66828d8318ca1ca2410c07d1b491f263268d068f8f001c28bc4490a1a02cc25841b98afe145c22f40b78ca602da0d8c1b900d502de32d80b703621f1c05b8d731b6a1df4505814105ea0b2c3e4880d0e72030c6c347c980f606c632d81b08f4f16fc2574531860214c20d8c7a7036220843e44589851a1622410c1c9016e20363298d088fcf0e2c40447e58ca6356a0d8c1b10f9302dc3d741b18362194c05b8d7283631e9c3298079016e190c00387e518de1f246ad8db50daa06c43f9848119911f9605b877c8f9334a408880791ab51e9e05b807f0ca6367a378c07519a503d65a98744816f196c3d380f5096a02dc417884910c6212c43b87c31026156408b814f022a190c3e487390fce1bc42d587e51b16193440646f1800e1bc2406cd770e3e36c23f3c07f1b0235b4326871f1b391f2603f8643000e340c68687e50b561bc625388290aa103d632d80b701ea045c0a781151b5634146b78a0b0282193439c82f505961bc46d247a78cb601ec03980f5016e045c0a78643000e04546328ce91ade36ac326814114160f246d282cb05b20bd436a8cc50a621bc60618d828a630c2429846bd80f6366a35bc003170a02f42e940f58cb603d2099c117035a045207ac0f5029e02dc08b811481eb1af40e480b70ab2190c00380f502662ebc685864d1612341c27887c91a1904ce05b855900e61af407a81c90c9a1f9c27886b70de21e9c38187c91aee362c17d81328de336c467585bf072a282c3bc861116320c6235bc6bd0fce02dc07a81c90ab2045c352814f0d6e1bc43d347e78c86001c258898316111bc627887c90de233c23e4c5bf0d511bc62858c770de11e9e05b80f50d4a190c0038d7518e636dc36a81b10b7e332c24085d68d6f19340e48643000e31ac6d88b0905aa06c42df850b061208ec35b46f18f920b5207ac007089203d463b46c38dbe109235ec14f016e156408b811500fe19346ce86bd1b42368c219c5bf08661aa235ec07f01ea368a0e4c643000e1f8a05bc65b039202dc1e6cd1b02221ed20e4c0b700fa02dc25a86bd00f61e9c3218007079a04440e4871f102621946e484210a9a118441343cd816e12d435e807b0f4e053c321800719ea0f3438f881300ee14942108cd7196a118424086f08d7b02dc03f807d0c3f1f9c6aa40b78d7a044430f80b71a9635bc358c643000e1f8c2fcc07919f902de30f86bd02221e9c0a78643000e02dc3d285f91b0601d403c8ce91a0a1f746d487030d620bd40998aa109e2205422d87b708c21d12358c2c50aae0b2c4bc8cc48bf31ce403c8d04816f187c35e81110f4e190c00386c30fc602dc146876900ea01e46688d0b175e1c0c5848d0d09e2140c28583c9026617e417a82c505920b2c16c839104aa104c40683490ec61f0c35847698fc619cc3528b2f1822357467d8b0905f613c409940b7800e190c30f87e30d7a044405b8d4f00f233fa05bc61f0d7a1da400386430fc601d403c80b7175e2c2416a85030a160c0418485f91a1a0f24209834906b61d8c3a7874b0e6215e43c48e728ed3001c32187e30222304467d8b0905aa140c2858301061217e46af807319ba0f24209834906b61d8c3a7874b0e6215e43b485d68c3f1af403f8d9b00fe35b40888d550f4e053c4108d8100ea01e46738d030c3e3684381882505ea04cc55084f1102a1a9c3db8cc308da1d12412c11100fe0b142ab82cb12f2330a410c07f0e72207e03c8d028fe7175c2dc85b30be91af60a781150fe6053c3218007035a1e943f18d2d0d7a0e540a084af0ef2097c40bc21303ad1fce03f8d228f570b2c17a80c28f4f1fcc3d5811100fa1e9a3f9c7f30c86001c3268d2702221e9c6d28c6b1612143c407c0791a0d1fce03f87e98c9a36723f3c1111a451f961ca81410eee0b2c42241cd800e27141898519039a03822ebc4b10bae12ba240c579090211723f1c50f0fc22c223e4c3090476143428585030f911b0e32180070a1a112422f863f0d861762358c6b10ef61cc23eec0070a3227142b8831301c20f4c50945f98c86001c2fc47d788fe1f462bc845c8bf3107c52f457d8c86001c22e84810bf218bc3b0857d0b8a1da439847cb8c86001c20f8b5f0ad5) (ReplayFast.packedGroup 6 0x4cc03e8d9a8947000c05b84a30f960da42c4807519d9162600182e11096155c44282c504d2103437487870d0e2132251c589016e002c71587cb00b2187c2ac80b70016128c6c38d7302da03146d644a38ab2045c3e580b71136128c33ac07519bd128e05b87cb0016192420d857502da128c4278425096612b43c386c90a722c72251ca811bbe1e1c25188448c3f02dc383889b00ea174666b810f19b1162605b800b1c5604cc02c81e30ab21f2c05b800b083605b408b8d6d1b3e36046ce889b108a0a343e28ce683c7078c69f455785c21e1c36544e39b8a370c221869d04e5128e1a0835104b2101c165884c863b2b3c4cd829f153a0b5c18e44419d62370202cc4e300b2110405b800b094619cc33b87830ba21e9442887890aea373c103886f096a227a251c0b70882155c2ac84a28aaf002c0b6889c8947138c2bb8059016e002c2ba816d1b5e36946e084f310a2214c6e784a289c704cc220800b016e38ac6c0816d1b3a01646cd84e3016e01dc41344e38266187c2ac87cb016e138c212882f096612dc6cf8ce70f0e0b9c368405988821f2c05b85570b12119433b87830cea21442a98dcf0f6e081c25987a70ba21e2400180591a2d17462208677001602dc7158781106d16262ab8441016e002c0b6876b1139155e05b800b0f961104099861f0ab205b47158d811b3a106c6aa85bf0f4e2614259842509c635b41ca814110122c6a220c4410b1202dc005816d1c5601f46d28d8300ea1e0446b44418882002c05b87cb1c5605b42ba86490b1206b40a781150d761a3c03c80751166214442a8dcf0f6e0fbc10384b3095a13c42ab883b1ae9155e00185d119be155c3738125110235ca2e8c137069e1f74170826b0d2a33b22abccfd19be32ec37385570ba235ca35dc589016e002c0b6814f08ca22ca220c00b016e1f2c715816d0aea192436085530b1206b40a7811511a21104347807900ea12cc4288855095e12b43e68dd707de16e42d980b309e21aec3c08d8919c633fc3738d870d22394c14b82f50aae32fa35dc4ad117e341c67585070d761634663876111121c92468c14f035a045400580b702da1624230846508ce331c03c8d0718d606b40a7800700ea234467548b3835a22ca02cc34f0e6609ac3a9805882bb331c683815d19d5235e41f8d6e8d83002c05b816d0b1219d436081ad029e22ce03a811519d61f746b846c1816e002c71585890d8201f46c1800b016e05b42c486c100fa1e046d248339be61c7a33fc79b0ee5162605b800b1c5616240998d808b13053c3e581331166154c00580b702da36742ba81ad016e368446b828d00ea339c03e80791b36340c44d8d9f0e06162440a8dd70f6e095c419867e8b130a342c48aa110160bd43e08557110211b466148d7816e234e03a88268dcf27d426b87870d921b4419c86e6916704cc05b807900ea22cc0d6814f016e001c08a882718be340c673871f1026108c0de846119862346392819d02c122ce005816d1b39209e62f88b28f97209c41488270f9604cc6d180b7001619dc0b68db0919f35540898d3e919b165c3a748cb84d609b414e82e8918b0d7c18a8286917f002c18d8d84863b0c7420948bd836a1a7c45dc33d0db5209e05b800b1c5622f405b8d8b117e209c2ac88c500ea22ea462c00b063603146d848bf801602dc18d8db108ca1a3c428885b1bae37b403a8589117731dc6bb8b1f19e1156e2ad88ba917b04cc6d148bb821e001c07d86dd078a144c11880da8e4b03ec39285568ae319942b848b78ebe1cb2459cce7163e35b2262c4c504191e0623287810e3d22c63308b88915f37b42c447c58682376c3e2825691571e1c36448a780f601cc67442e585ca0e24163412384a2048a452c33b0215227e6ad81111a51227669381111ab121163c388448d3b0a2434e489b85ce126410684d70eda1b42422c7350e5e107c422488f85ce135c366488d8e021b82443c7870e6922160058e0290ff14f438c841290df02dc42588650c7e14a2432c0b70836000c42582e110c90a86150826890cb18d431f85d31505212e00182e116010f0e1fd863508060e5c1e1417d8cda001c087811302f9134e26985b5095d16c62d88d8c908b16842b545cd8b9a0952090c12104ad17ae3af88250e5e17ac2b54159800e000c0ac44fb868213ea41fcce918ca2c7a41dcc73163e33ba419c753106514f616e834a895718c4314853d0b8a12aa41bcd1f0222353a18fc99b063d102e381840a90570c3416a48299a92044c6af48279a92043c69648258ebe1cca1e0c7e10a1e0f045a747e983f219023f2c07d0f591f7616f81368f9734b40888d5e8f93002c18d47af80fa36aa3d1c2df04d91e266a581111a351da63af826d0e731ccc0d4c1a90e5d1ca6399872f0f1215aa358c41312c21aa61c782c2863f2b3c18f829f153a0a14135832d07ae2e54209457d8ebe1d222b8c8af054209ac59c826889532e5402544338bde13ba1b4cb1f05be174a0e6c30b05a905c60b881cc82fb05f408e882906d2184c4cb41c3816e000c210884710921f043e1840a826702dc073c00b01cd02de03f8133038602dc0f1c10f1a45071e28a83130f6603720e1c07f0266070c05b81131aa902de03f80b7026634fa0e1c13300fe1fa403f81330ab201f46cd865b1ada06b408b807500f2339c68187391b02))) (q (q (ReplayFast.packedGroup 6 0x1fc715483f858201321e1c62d078520ee059804c82a3091c1258151131225d40ab899282a305445638153145105460aa8151147d1d1e316863f0a3a091c0d98905159a054452341b38e8e32340d98c968e8f13d427e8c9e8d8b093412385190e8d13e61238931145509fe126824904fd06ce27984f9176d06063168247049218d40ea81d3072a1702050c2470496002c1b1872480ab016402a81b3083220ec3244055883618fc31a8b1b00aa06cc20c8403081a1b1417980a1001a19340c0483b9076015420d863f0c6a2c6c204840d0cc219b40c082b70ff520ee20d863f0c6a2c6c201840d00aa06cc20c8acb001e0bcc3628463883238aa22ac24d048e24ba02ac1b3016601520d9c41b00e318fc31a8a9b09c901561238249009a0754160841b0c7e18d458d82cb096601c405082e708aa01545a4807916a9015625982470492075420c84550962015420c800d006e30fc25985010366118c03c8baa88c7118c2368c6a8367302c60f846d08c50156026862d0c7e103429087db0e4206cc33586f900aa14cc20183fb072d115625884f10832093412387e1134a145422a831b0365115631f840d0db6106c31d8495036a20fa038c4b109e2091c124804d03aa0b0420d863f0c6a2c6c16584b308120934201840d05e61b1435f80710fc2269415a8455023e20fa22ac40d08120ad408f81b3881a102415a863f083618ec24a8247049220dc41d8455156e28444e18a750366302a41dcc3508c6312a22ac297052230aa038c071096213c42598b8908aa20ec41e8073177e27b45db483f96ca27b45b0483d972627b45c7407189621064123862d049a18fc06c8b890aea01c241dc62d0c7e198c32f8520907310646e54837973a2d942338c8e832f065c2b081448acb157c2b2858c838719440e14827870a208619a82bc8fdb193c34f47e58fc60a1c1ee84128fc70a1419782868faf0cec08647d39bfe1a223e5c02702f11f1632b82688f7b1cf43b947a98cba09a23d2c6070b811e261b2866f05051a562a3869485530b5c15482688f070e3c164478188f60aea1dbc3b702cd16be1ba85ae8eeb1e1c4bf87730c0e17842e145ed8f9e204c0238423030a154c0a44205828605242f6820482e305c4006476b8cc619223aec5e10c0e16323acc28b1bdd0c1618883048e8719ac54486f88e83297c2904725806605e2383c021166d16c62d88d508dd3199c37d46bb8d7604f2373c00f15951b7601a84488d831d740e946bb8b8a178c2564099866e026417946af81b21dd406e469d805e0a0234ac33f02111a1e16b8301058919f61eb8333082518f6053853b019619022cbc5e10b2e180c2c6461f907a1cca1bdc37506f61cba2face510872165c56b45f189a210e22ebc66308990fae145886d07d609ca2e8c6130a4116263368e028ae30d3c564456f8ca62112298c9850be213ba1e3c66f0a61088e1e3822285ef0aa417b431d80520c722adc019119512ae29b84aa863f00a418f4169880e05a21d5c673075502be3d480ae82bb19440ae41eb8c9a07aa2aac64d116d14f600e853c89db195c42541b9806206e2240c66d0901138e335863c8997198c3eb4161804a058225ec0150fd9128e336883888a7003c07d802500d5111e0078922882310442dd85d6884b07d40e944118bae16d42fa440b883200321e5c4171ba10ea6186866b05050c16182841286e3194c0ee41cd806e257c0e643698f0e1dc2096c66f005e0c2c4af816f02590c86170813685a7143473d42cf8a86231a120c02f0e81080620c86650899078e20b8a6283870ac4009826a82bb00140048570825b0b4c18588c5142d048e01887e280b3048c02c85550ab204cc467815d0f2602dc00581c30f2a119421188471b8a078c2ba812c83c713cc22141c3816e002c0b6419b911a138a0bbc7870da1057602c812302ba12f409988cf0aaa156405b800b000615d40b6812d0f2a1194228842309e2211c42484ad09621f043e184b30166102c425820082bb04cc02c8123119e15542ac80b7001638ac0b68795018a2c2a091c1e302ba048c03e800b016e38ac6c18075107e187c6b7415d8b12048e0f1855908a604cc208812300ea02dc00580030aea05b441d83690d4a33ac2768465038610c42284123816e002c71581e3022e06b408a81330f96156420880b7001615d40ae81231aea03146c4412383c604cc229855908221194211884f0fa621243e188470f82371438188810cfa0dc403a8451088a13c42b784ad0eb212cc45a86c30d5e38fc19082410752048c167415d801602dc0b68117035a106c45f8d7118d601d467583c900f2341c212842308a2211c27887bd095a12c426584d50b721634101876102ba00ec1e5828b008e05dc15c8119138505766838ceb18d6331c0ae8dd30336167c4b0815906fa1cca212cc6b08c2119c2ad8cc6882302dc251800b016e05b47158117035a35b46c08d9d00ea1c7c6738813084a06f403c84b319861b7468141e380b201d40f185d087cb394c208844283c704cc02c81e3001602dc0b6844708ca38ac3a1800306d20f94062871f0a96220a251c24f11a5114e05b8453094601f4632884b1b4d114e25180b7001638ac2c48059016e002c3f285590aea05b43438d751ae235bc27984528d0f187c33bc07d1b05187e00580b702da156406288208b13) (ReplayFast.packedGroup 6 0x15420a8e2a80df06cc316863f0a3e02f412584f90e8e055c0a9898a80ab02cc02a842f18b101560388c59030212cc31f8635016601bc02a84ef017e1f842588c1909e227b40d78c1e80ab01bc05980710302316402a863b0c7e02040a885d316aa03dc25882c501aa19c4227849d12a2307a037c0710832060462c805500ea01e411181510ba601bc5a483ab043e2efc2eb8bb680df3164038822302a2060402a85d30232135c31d8409049a091c31f840d0fc207cc24a806f0a2a20dc36d89a5056a1d7c350422380ea02cc03880bf0fc212c427886350c7e0604277807118b212cc41e81af8c9622c2038c1af016601c20d7c1af0302316402a86350c7e139c11184e50ba6111412d803f14b210341fd866d00de20dc5bb866506311116650807d185106be31a863f0302139c0a88c5880e3060431d862d049a091c124863f0c6a139c0388639000602920c0cc59088a06bc2258181183600fc03d8ba8830301640c041778ca605da225c1af007e01e403e8bba8023004441c4445816612ba06ac40d07f61f8406a41af888a06bc1e1444580b23162217c247049201640ea442d872e20ea195c01115950a4e18682c484f319343318b8882a3003c0a8883e84b718fc31a86491002194c2724223800a174a0f9c24d048e036c00085d283bf105c709415180aa174a08cc24d04921c7206ac50d0631023e336880080870b843e2403f88120934123840d0496269401f8025100a010c04780d50896255a06ac08f0c860934123803f004a0364189863f081a010c38682f5100a13c44d2803d0c76102412587fb01420a2415b801300d2118424980d50232313c6498c01182e08fa08cc2e1099e1b3206ac0d504e6206c40a8df30f6e110c64b8881191d03566238c5307ca312a047c03f049a092c0478417097a1f8432480d500060604632807d1821035601f8dcb016e3162047c043007e00941268247134a18ec204863f081a092c3fd8151056e1924009865d0525010e021804d882e175a01fc03f082e175c1268247007e1f844d2808f189202cc03e804d072a303205cc66d14ad023e1268247134a2d6401f80310fc21b1406c80db09e2023c17a8c6b18ca30b406182cb00fa02e205ec03d17e102e60a08c10811f18fc206870d08120af412682490c6a1c7405e80d509d604640478461037e02e42368c7f00ee2e2a08ccb7f00ee312206ac24d04921c7431f863505c2195c36682690042139a047c24d04921c7417a8417011e02e664d80771725023e12682490e3a18fc206870d052209cc40d88190f9e0fbc553808f1ca6327c03b8b9a811f0934124871d0c7618fc31a80d5093a139c4e18a6d011e02e45c58b9710ca0032047c08f0089035612682490e3a18fc31a80210e0e197413482e117be13ac56c87f8817b00f45fc807716f100fe5ac824d048e269401e84090492100c31f840d07f6317c05e8151007e2fb402182bd127e04642358291180a1c3449c89c314ee1c0c60080d517d21c741708b79011a296a06acb5918be10341fd8409007a100c01f8043127e11ac12680bd048e269415e8bed052224e431f815102321c3453b832b049625f45088c05167e02c438f8df306ca111422188530bfa1b6411187590742030a021c151063500fe0a88c5f16b2093412389a50812103406a8467008621746218b23056a30c4145803e82a3106400480a0807f00f42048403081a0fec300803e80872d6462f80d5049a091c4d2803d0c7618b4204840d057a010c2c3803f8aee0934125893d007e2602021c03d0c7618b402080430b0e093412585771235046631f840d06261e5c16285750cce1be435c872081ab02f40608151007a18b42fd40c1849a091c4d2803d08120fec1b240bd8c7618fc24d885d09290286316824d048e18fc06d886d01b101be040863b0c7e006c06a403d8c76102412682490c7e103422a841900de2d6405e8c5f01822f5401e811300b201fc6088c5900c22e140ef8119014205b461f8c6b09360af414889c2823300f405e8c5f00fe01bc5ac8455083211ac0b68c6a807b1154124824d007a31640308b85016604620a2c0011ca10466425886e807b02f431f806f0c76106c24a8c5f16b2119c0608bd50812093412484030c6a092c2b5855913e2253c4c88119007a2aec538835104b61c74549808d170903060378b59017a317c22a80b3096212bc27884b3018214ac62c40c1821e02cc22a84af096202f420c862d049218fc125801f109a0514290842f0ae902f61258247006a030422a87e1175e044c03c8c1080df091c125888318b201643e58363049a092c13c806f08c2091c013888318b201640bd856d0f960d4c05e82c505ea30fc0f98c5f103a09da13cc24b048e009c4418c5900b205ec2b687cb06a6115420c800d001e02f416282f500ba09e43928c3f03e6198462f8913085a0982441c455004e09341248061002a2e14205811310df01d4608483f849a092400780a688ab319422a807b175d11564378b850c5a0934123863501e611540f980030226174c2e1883e90df01dc63244558c5a0934123863f08aa03cc436c3130a35087e31d863f087e125410f48538c76102431f840d09360af4533484d805a102a150c6510541212e123824903a9211626781388e4b1024126840d0496009c4ab40a1848e092c05083630e4a)) (q (ReplayFast.packedGroup 6 0xd9c0444413800e000c3fe845c87cf00c428b408985fe2ac429b84128107048c04480b313a60d9c3d880830a2e17841f341818cae12640c08a588fb303e416a843c8faf0c4c162805501b91f3601888fa8a2318a428846c9804a03ec35743a188ca22021abc0550fae151421c43558ebe19842be874f0f360d92191c1f50149095e2c28dfc812b0a4423585770d1e03ac428835706aa1f346eb87b7008a20b412b8681064602541d087d8895311e4254406f8f0e196421c817700de1b22439c78710e51a6606d869901b9223e1ee8a06911b189c3178a08871b0e343b943178012191c18b48898b7a1de2360c6c10c061d42288c5110ded221e3b080bc910b0cf415b45478a8e0cfc390865f0db5220e31486370b0d21fe26380bc884f2b0c2f88a730a6e109a437c653110d21b633681228167140c059486986ce0b5428387b0904f0d3c09b8571104e1cca3f1c7e3050e2e542fe470583ea1c12074c32301d11f7e05387df01512196321873288bf19b422f485388ea02f2425ce51036a14fc16a44a98c9e117422d84a90c9e1ff2422c61301ae14b2316c62d05fa0ec40b3483f8c7a12b241ec02d0f0920ee2f480bc819f14ec06748378026105c51d482b879e0f640e9481d89fa0f92085c10b0c62080a140c69d050200cc11d4403875a100a40cc6050a6a02f2402c2d7163202d20ffc32f03fd1ff6305842c82bb19440ae8e208ed7105c3b547fb8b4223322bec6610af916062c0850b08b1109e16a84270b7212ba3f9c4e1028d1c76333871c8fcb296444786ef13e9083e434887108f2182c10747e183b607541d88afc8f8b105400640cf819e14123d5c37505920b1c4ef804a8ae300742b847a98c8a1ea2021c2e100861ea616382c504da2bdc19785fc8e2b1e5c4a086f70e2a23523d2c30514151d761c182bc8eb305043d58a0a841f007c21c8e510a6a104a0b2c87d041e14d40b247578e562872023ca05008d1d1e03680670a8a124a31ac1d50c6a07623a0c395138910c66f98813088610c421046918b7e2c0a31ec0010c79125e23284970ead0fb623682970d220fb231ec1f50c791c961988b468c670f8431940ed867a0ddc05a40e981da0234074471d8f2e1be238dc23b064e08e2383c3c9072700a41c942b587060ad236ec39707a20b12250c43d094210d2362c599017907ce1e781f287670ecc05a46c188321e920bdc0090016184c305817a8d7300242c546b7870a02d2359ca3d14151ac61d7868d872202d233ec39707a22962244c4890e3518fe0168ad28c771a343244639870e16a470b463587a608ea319c615046d01460288e188c5b25b43f840558a820152300c2b9057a0cd409b45fd875a0f4405a44b9859a12e42e6c7030b9917ee38188810d661f0c44845f5804200dc338828315d61c1c3d483d70079176e3d8865513a6030442245d78b7e0e543bb45d3895a15fe06084ae845f08bc11280d705922a3c1cb445f8afe117a2d7c22502f10496092828b052e36122cbccc108ca330a2c6cadf0acb11ac2368d8e8ab7138421e44f98b6612ba276c3af03b1137633880ab130e181405e44bd805a08940bd439d80fe192202ec3630b0a01720a6c3890d8101763368417041e00dc575800d00ba053450e86970e9d0a961ce840a85470a8c15280b4895314d4237c4850871082e00e820a88ab0ffc1be82048897159c05e444988ce1a4a223cdeb04e5111629b8543128110be0028648807b00f42544305807a0c12216c03d0be9104e01e8564882300f433e440d807a1d72204c03d0b2d100e01e85ae87f700f436e43e7807a1d021e3c03d0fc90f1601e841082bb00f40ae43c3807a156a1d5c03d10fd0e9e01e84dc873f00f4415439d807a13b21cdc03d0d610e6601e8b1e872700f41e342f7807a1fca176c03d07890ba601e83e685ab00f44ee41bb807a06ea168c03d14d109fe01e82e884b700f417b418f807a063a126c03d1655092e01e82ec849300f41684247807a2dc2111c03d12c1087e01e844682d700f40b5420b807a0e9a0b2c03d02c907ce01e89f6836700f41cf4181807a0e720abc03d0735055601e8b1682a700f41cc4151807a2c2209ac03d05a9046601e87fc81ef00f4237404b807a012a06ac03d0725030601e8632817f00f42ed40bd807a163205ac03d0825027601e80b3013a02fa059c4c70959028601e803108b202762cb84b08113133c32a8001000e1ec47258438810700f42678655026a10d4000847908ee11d41b3844913a616342f286c90da201be19c8aec80ab02744f7403f882a1964715403d848e092401f80b303aa00f413f806f000e12bc05080b4807b00f4316803f048e092405981d50c7601bc2c3800703ae02f4126811901b20b04060805501ee02240428083139a05544e540558232015406a84d11709046601f8247049202cc0ea89190d6d022607b803d0c5a18ec0378587017a0934105824d048e092448f8089125503de01e862d048e18ec0378587017a093412580f71236245c0ab891481ef092412580850106259a06ac06f048e092401f80b303aa001c05040bf8cc6381a037c08f00a9018600a8838807f015432c806f00c2100c1fd803f085901c63368b8880c30154124824d00c202fa037c03d08120fec038836500aa105431d862d078600fc32485750cda161c0378bae80e3) (ReplayFast.packedGroup 6 0xb4e28686690a4d051623f850d0cd20b4c22b802b095612c425685e30b8a13bc0a2849c8b1f12fc36f84208a23181c288449d8c4e180c24e84568a4f02cc0a98601017911fe286847e860f0c1c2c780b48a2f0a44340447f883212b43ed86150a4d0006000851688f311fc05e41458c961064709409d8a1a11e4327809d028a21c204ec50d01390f0e14d829d01690d3614d829d0cb60f0c1a680b48f17133c434843c89f70efc27d85548d6b12d435a472f8f161cba35bc3350d6d17fe1dd80a30d6617fa388c01304d1169e5a582110a2a178c14c87110462171202dc05b0b4e12723e6c4b510c2103a025c303061e012c2fe82c68f7b01f403d8cce820302d4111802502021aba008c07f00211e2603f864500262b2a3bac54b07e51d0e6e484b5100d1cf62df81da8e77204440d83ea8e2b003c2054053852e11b41b780c3103620543e788130f6e011421080530d010ece1e883b28e2300b4070470d882e161a382c2e3058d1b1e1de86c714791bb61bf804a81771ba405d46cb9586141c2ce46ab8b32161a342c211169614544e283131046037e162805501bd18f631e83a485a301fc168459d80fe29cc1f08ac308b7107c2cf82458a2602f203fc65900fd052623b87d0816f16740b0407f816e09146a9807f1a0236640a4807b1b21091605b807f039301e4680407f816e091405b82411afe193434286531b2a01fc6c781c91b22190c0058007000601f46a981711b2e1a6c44a874508c2366422d8a0b09e20bd4252469b9bbe22ba34ac3d301b1087e10f80fb03f91a1605b8d9283770d6c0dd45eb96321a220a4c1110f4e16fc1ca81410ef2097c2f5413f829204fc08885fe8c3f101c1ff82f30c2f1b7416341b3896a3724210855308c206ca30ac6690c1b105c52b46018af2115a206c59f081917c61ec8a448bd7044c40b44eb89d213ac39085e910f5172e16483c9044517263af864d0cc2047c34f85430929170e01b8671002a25dc23d85a98b521ff422d45a9831a21d22cbc4190d3516063ba80408a93158430f45458c9a17aa10fc303043d149e333871489ef0b7440244e7870a180226ec5650b2d028628780a082e300c40b842e984860ba211ac10f046901760be805c897b00dc26e4197821e065a1c6c01d071912a60888704875722341d54323802e0c8a240c0350b01010e32b8042841f193c107439d822612f2152c00b0739092612482a484170d3c1054411883215d21fec3010e850f8600d85f08553004c154431f80260c7a1dfc64d104907ce1bb81f2876b14643e643ab8bc620620dcc66d03710e9e0158480843f009410f438d8d0e0eaa1c0c75f0c9a1cb41dc882486a31d3c306874a867f0c0423840638a8a018c452404788d60a440238858867b105427b4339800e000c15fc66309510ae621c8661109606d43af862911761fb215bc883081108d608880030962182411a8823077e0c3c164423d8ea21d2c30d88830c1e166c05e416f8cd6001c271830d05260a0c0b781f3059108e6198867b063107be15f82b906ee26620f4c5390dfd07161b0888283570f5c2e44183869202d20bfc78b071902463af82b680a70244355805281db167c39940e98a26185a057c7870cfd01ae30483d303a208e2020c86f0082194c3c3872d070201aa04dc62f0c6e139a046c3390e1901ae1da82db016a0e443b982c907be012a020c6530f0e1cb40bb86cb0a7e0ff420c809b030618540208a23110d010604d817707fa10640c183e10c2a194c3c386cb047a03b4396853f082e02bc004800b082a001443783810d4a0eb43b780b50e2e0cf4199833f074e037403587610e7a08e405e817f035a07142e581ab022e023402088e90a922392020c1ef1202241c47b88f111ba149c02080e8811b23cc48588db011a239a0c1c7870ee60da42f1860903a2170a076c09b0f0e03b43b9882306d103b604d83fd0012194c3c386cb0e5a21bc1c0823d0c66084c07680d5066622b2076c09b0ca61e1c39681770d9614fc5118615110d026e32987870e5a05dc365853f07fa02bc004800b10de0e040c1809b0f7a0eb41e7841101da1e220c1c53f0f0e060c39e877308061c5c3ff40af8b3607a42f186030179026e43786530f0e1cb41c081770d960ff404d8351015d026e20b84190a7e1e1c2d4809b0ee61a5430286850a361c4406a46958012038406d83310bf9026e29f8419082a178c2738009001608f4303876f01b6170c04d81d28b5300241b4897f047a0eb41ea80e101b60cc405a4351882e166c50d81e98e760da2057c787015e15541fe80090c8e05dc32987870d9614fc396886f070207a419e85a90e1a1f8c14386ed0ee507a632987870e5a05dc365853f07fa105c20a83a700120014134835103d116a600286530f0e1b2c3d48884874f1694249435180d601b434a85a9074d07a61fe8415000a10640bb86530f0e1b2c29f872d10de0e040f488910bc6139c2e185c706460d42448c1770ca61e1c365853f0e5a21bc1c0836912fe0eb41ea80b50fff1c4429440af87fa191c3cc8750811b023405746858bc6181471c43fd82ee194c3c386cb0a7e1cb452b86850aea14a21afc6050b66140c05e41b38aaa1ffc0da41578232131c26681b302ae12c212bc4a30cc600d41b183fd0d2e095a1adc35f06b602d229bc00f0795022632a84cf0f62)))) (q (q (q (ReplayFast.packedGroup 6 0x80e1f486828197054c07481c9040606b4065873f087e09bc28080bb1b2a365c6c9828d0d362254440846109ba058422981ff1131080e20c805902b6080c49d831b198d0726074845b0392054c0ad8501101d032e00d84d115860634257851b019615e222dc01b080b085c40042ff88321a9c49d40e980ea10140a980e9016210645c18b8708b60fc400f8ceb1342336404a8cb1004a00442b482bb05fe16cc24584cd048a12c222dc41919ca016410186df196103a603a840502a606b422d83f119d61c7c34d8df3090233b432c889508322e242ba8cef0e8a11842358cb1002a018407c8e51022a0b542dc87990b0608c40744481899e0d9c3d884f9090213c44608cb08a1f197c391445b883233940ad831b19d5113e2dc87d8886f10646c9805904061b7c66343f188320bde327816c8407119c218873a82a70fc443681ad07e2113c17b83c908b6080c0a981c8840718dc317801b09a211dc21b86410abe080a0a9c15308b6113c39f83f1000201e46858cb31a12341c236874288b7113c1f883a705ed116611c82c4889f0fc4436840580f20b4e03a8cd082a7113c33683f0806b10142dc82d30a1e2d3c018803502a611621f8c3f10aca1c8440f872308b61c5c4008d9f1b3a3684661858d0e870a34440869b11291cfe10684d713ea126452c82e70eda149a396c01708151c861f8857f8832295a2b2c41907e21132240c061090214321f8c3f108b701d46734427802a176a10bc4270c86085c00d84d10afe2b0a213c643042e29cc56180f908b50fc6321889b0cc2207c2138da101770fc4121851504222714189872101761bf2213c81f0cc2367438b86431136367c661869b112a1d1421385648e2f106449d80590d96363a080c10104461e32389c50b0def16e425845cd859a173236fc02514c118ee01587148a9f0c4c16241ef836607bc3338d5c83df06cc36f8d57036618ec37b84f31a9607bc02c8d591aa61a6c42d88671b82110c2a78461094e12cc28641ef89e6191c6ac807b00ee1c7c0f78df311811bde0d986ef8cda355236fc66f1a9d14962b4804081eb11b407a85248c7719840d94027804e086a151c309054517ce22e807f0be511ce0178784836706cc096863b1aad03de017830b08e62a3c4ef80f68507123c141463b80f633ea241c037082e0c34241863b0df11b5e36b8470836706cc6a746db882a19642ba41b3900206ca368cd5b0e063572367c2d50e591b16235860d89e61cfa1fec0250f090fae087833c836706cc6af4207882e02e20d9cd531a96355c0d983fd07d635641468d5b096a35544f6820709e635721f5c3fd036601646a58d57082e19246ac828d1ab60fac292882f1972078c68b43eb908e213c6e18ddf100633742f983eb19710ff60d98d4b0c1a01042a983fd1aa906d600b83ca8367352c6ab81b5089a19343af81b31ab506d66ab864b0ed635543af8041036a154c23084511d6a13cc2b688431ab909de1598066840f119410389ed108e13c43e088b9128109ce27989ec83670a3c16582c505ea1b5c0d98dc304e609dc1448353023e1a7c3a585430f2e1b6a0d9c847112e06ca147c4b509f6154c3a187bf0ef60d040f5419b851e066a10ec5690439117600a845c87fb03146ac41ef997233ec49d8cdc837f0ff40f7416582ca06fa35dc415164501961a781370576019409f46998cba0d3c2b483bf104d16a600a866d08bb11ec015845c808f15dc023445d8b521172345c661082a192209fc0210ad204fc3fc44cb89fa0bec2234423899615120c3c4670845011e0c3804686df123c38986a086db06f41b6836e8cc7196c1cc4581868a2bca086c46d02190ca66e084f306510a0e141899d023d06d6330864b17121e1c3af81b50b0207ac34f871708060eb41be874b0f3602d230ac2fb103916ce00a84150b7216cc240847f00191206245848087e715b43a98aa507e51806279841c886712bc4c28432836f06dc03445a38b46167c03445d98a6a20ea2e2c3770e9516d630186c48b3b37ac13a459788d62d6c1b7458b8cb2157453945278da2149c367457b88020c622bcc01b0fbd149e32586ee848b141c122451b8b3a1e12288c0d90c26146a286c00300fe10e2282c021008512ae016858a87731504282410d8e0604320f0c1e10cf20ee43fb449d9632165a243c01515950f0601580150f890b46168801b081504361b78a970a2d00d60598031080a143c0918b4f0782028430185bf1586190c01a8879021905ae21e816b1ca1120624380bc88ff000c03f8e5088f31964213c01b084d043634c810d12ba0fe44874457899a21fa1fdc4ad06be12ba078c0f108690f9e26c8487002a04e2169cb4f0bc6101201ac0350a1e120426384590af602f20a2c21304790276331898708f21172000c3fb0002014e20c89348003000423f839f1b15000628684b10cd21404288847f095a178c2e28b150f8e0f9c00083f104860bb437b89630af2084c58c8457029a02d42d287d306ea1cc2000c09d0a1a12c4334850108fe12b42f180010f8e102c015841b07ce1b4c20c84ef0a7e1bec17a8e0300a604c60398cf080a7341c659805319f902760a2847f0a1a19a425886bb0bb218a43038457013a1bfc09889f516221a2c3b5414588fe143425884ad0b7616d41698d98813b14343348145013a1ec42568511099a) (ReplayFast.packedGroup 6 0xc6c6658647000a13cc0cd880b04aa0964144834107f9035e19e8569043a034402085ff03a502fe0a08a0b072a271406b864d061e1d7c07482b3017e1cbc11140e994ca0b3c08f40d7872a1e1c020897f01d21dcc247840c80472174011409d91163312011c16d006a008c04e81410596282c17a888b198102760a082cb14160bd44458cc500ee32c41478a8d1991008e01a81ed02da008c04e81410596282c17a8395138a035c6cb84f302420bf469e857706a90486279864d0cc20efc0cd83411016096206bc03503da05b4011809d02820b2c1ca89c501ae085417e81211a56351c3848461051e03a46d9412182820b2c50582f509e6114423080e902410bf6505839505fa160c2db861c824313cc228846100ee04842bb844708d20a2425a845319d903a6505830f01d20acc532421582820b2c1ca89c51416010410a828f1b65085617a84f3042a15b41aac3290f1e10ea10ac583024215dc484831a82430a3c6a240d782da05041658553008215641478d28813b36441ca8d2502820b2c04e858b141609bc2c18d410e12118453282b306a902760208da7077e13ec1a084bf0241008e0b681410596282c17a81ed072a08541bd841700620034011809f0af207640e985b701ae0274450847d0b690dee4458cc2842b05b40a082cb03da0e545058035042a366c6c7853706f6162e30e85b710110dee18d86470c9a05041658a0b04de160c1aa828f0ebe367c3a7878706f5160e112839d029a0664111453780820a3c6cf4215842a14dc06b814d09e915e62de822b03a906162f4856a824315640128ce9043603ec09084610e1211446a084f10d7104860b08453030a0a24090456599d214dc6cd455f804a03ec2e781608a2f01f40f74219882a08621fec5490b9109de6c88ce907fa33120b6c03503de07b40b6851700fa157c6a0804d1b3615dc03a8ce907d2331401283c9002e03ec080819d04ed083e018820e8a2f00d40f7807d0a2d064e326848d0325145e0b6803503de07b469285170abf21746c845179a8215640268d9b0d261c2c2308075198a33a422983c9056604020c9c015057105b601a81ef03da05b403e802d067a36440268d9b0c9a1984217807519d20f240c98cc50516119c39d8df30f9e17b42218045069213c4071822301b9064e016819301f6019c0ff82b30a350fa61f4883082db00d40f7807d0c9a00d40f681ef0a2e05b43458d9082db15640b68005082e366c03a8ce90abe33140c3c73b1026061a2afc3c9005a03ec30c82d90a36066413b451b87921a342e5451780fa34920f5c78703d50ef61ca83bd1415143e1a484a88a03065405a44f596f6076a1dec7ef077a1092238c39514161fbc21285bd07ba1c6a1dec5bd0a5907b601a847103de07b41de803508e207bc3ac81ed006a01ec6d243bd8eb2341a0f6c03508e207bc0f683bd0a02282c0a082f50596145c27a8d0910ba0a3c68044f589ea143a192c4150649145e0a0851705962174026828f1b1d145e0268d9e8a1f1e5c21d4501806a11c40f7826f0a0210fc5938a0b02820bd4196850f063114060f6804d00f6340a1dec03508e207bc0f6807b151a0dbe03b8cd083db140401a847103de0e54505814105ea0b2c28b888b198a1e5c0f687730b6e0ef43d2875f0afa0acc1b785b514c9145e5058141065a0bd421f826f06322c9c287c3df0877198421d45018c9a00d43b58d9a81cf01fc07344f98aea365a0f4c7970cce07a438e443b8ebe15f421d874a89030c143c680b488f30b6405a4471806a116e03c844d80fa3412202c417150d0f8603e80790de1028e2df87a70e1e028c17f40bb8a5632ea01ac03501761e9c38785bf07c2028e1ca8a0b0282035c05181d687c309bc1f043f18636341a1f0c5bf0e1e0e5450587f50c221de437a8318838f1e9c34880a3028102ee05d8d4b006a11e40e340c1803603041f041c78176143c23880bb006a071c67d83f11aa6106427c87db1ab90fc601a80bb09fa0bec1f8873f1ac612942808d6087e3106418d84f8838f071c1f5cd55000235720e3c73f0832355467d8d531ab60bec02c863b19720434377844d1ab100d617f80bb1a960bfc01a4085805a0fac3164035817600d4240845b010a000c003807f0f16071c66e807f00061e2c42e8b891aba35642028d5a810b01840a9808519b9054e342802d02a5021603083f11972357439d87cf1be60a2c6ac846b0d3601142218895010a145c36c80c2880b0a3420285cc806b02ec22d8481006a3552240c2ff090105ce6ef81728903120405d850f8a02354c27cc15b1ab1120622d8471817621b46aa445b85fe02ec66e82ff0176113e0398cfa886f0c6c6ac432582260c9217fc7a71416050436385d6839311ac28b41538a2a1f5c5a540e9950202d4111847081971c4c0a940bb8196072417f843701d202ec2c58d6a8177032c20c8059127632ec233873f1ae610c42278d750a1e02ea227c893063635c43818516886f032c33a44058966113c25743fb88ce10c217fc1c9019621b46b641c9819617e20a9c45707f503a607484ad096216e417640e98a26091417684f8819703a40a980cb05fe07221f4cdf30e750bfe0d6850107d2005c20c89a108b610141f48017083226840588081086e316c62b871f012a37cc660823f09e20bfa22dc4051a790fa620d815b086d)) (q (ReplayFast.packedGroup 6 0x2ea10aca81005a0e545058225151a088c0bc8195170102c609683c0814735d40588d6b00fe000c0518d6f09e61ee42bb8d77047e215442b886310ee01f40f7839514160bd4194878f0ef216ac2a8885f094d028e03f800307fa028c67e821509a201cc66f40a39aee00d40518d64816335ac6bb82811ade02c46bb82811ade13cc20a8219197601f403b81ef19be282c23982f51aca165c17b8d70850311046a585f9006a04b46b240a38d96028c003830b01ca0b143d98a8f01b203741c882f30a2607fc2f8828083cf28f417982c907f20e5a054c01b09c2079c1738a590e4a02a2200c62f0c4e17021fac3f508020c6454744538cb21d843674441838e0bfa21dc4ad096216ec22b4425892a22f2209c0b11add10362ae856305aa091437b43fd800607842ed43cd93ea296426b82e70a4d0f1e6b783c19aca00d46bb43bd92ba12aa1b1c4650c290cf60b88b88867713f417d859685730b64162425d8036137c3f4417d8cda05f4251858506c61d5a0f8c6530d9904ce1c4816703a9027e04f888f03a50276088833c812b0e24161405d812a017403f80590b52364202ec41704ba02546b783bb012a360c02e867100fe016422e8d9080bb02546b783bd082e00ac04e80951aae003400a805c812b04cc04a83c1026707c419d813305720ed603b8ce48573004c015841705710cee41b81f183e20cec1b7c05906a90cee0f880770056105c10d837b19bd07c619d809503e10cee0f880591afe01fc0ee41f18056105c10d81f100ee073467141f18056105c10d81b780f60dba0d8c5a30361042600a847b00561e042ae81b70a820424203833b119207c21cec223059101760e6802b026a01741c9814d0a5a211422f409d80fa02741ce83b51add0e7603e839d077b360c1ddc0231b550e761ce809d80fa36440158059082e086c04e43b58cba16a21cec6590b850dee0118cf086ab35ac0118d98863b00643d140bf806202fa183c2c5058e0f442bd86dc85fb105c2c44277806e19c413b80aa859f01cc6794277930e09dc50e4175847605d41fa83c685730e6403f800c856f09ac410826c81df0d1407742778c4e147a130c07b19fd0976015825c84b319ac18342558a7e13aa10ec1110779085e3328482842b174c21c41ed80fe104a0f2c38308a9078632a878a827f04fc09b41cb80ca1a620dec1110bed03c626380f0834b17bc0f0419b8ca6155a0c6c789063905c600d821680cb01942b8415980ee1ef20a4c111084904a63368148800b00143d4409987760262090c5e70395008e1278022823f19443b441178c9a0ae2074c65b104d03163148594812f01dc66f40578cd2105c0b88519076a0c4c01886fb01ba0b142a18057012e27ba05fc50910e9016e02d8035004635ba02dc05b004602c603d8cfc80b7008c3dc8059004635ac02d807f004600d403e81ef016216a46b640b1804615dc03b8cdf072a282c54689c505ea35cc6ba87030c01016e02d80230799016e0118cbb0046016c02c8d6a80b7008c3dc8023008e023c6b6405186920142022c7630e65008e058804500b6008c0f68035017e03140f78111072a282c0a0819b061e0bd44e28577087e053c03f8daf09e60ca422382610f1e01dc144828b06a633ac663815903ca1bb43bc874d056e1cca071cdd301f6063428840c580fa011205fc0450336016c01180e71b3902c6022805b0046066c03e8794812b01fc2d44045817e0a3402d805900fe002c0f680b1006a031438f869b0eb237cc3e7889503de36446318c6700ea15d46748da9008a053c3478095022a1184662847f02520582022c3c900061eb408b80e9198a11ac022888101c6369c173861881d31eb408b8d410792000c07d861905b20b9c28d8da7033222042308160818b016c01a80e71b3502fe01180351b49016e0f680bf00b6008c01a8121023e03a401a81ed0046016c05f811f082a0694675801b079636742bb873b1be6370403e80c51b5d047e20d80b118c6319c08f8da4818b0c4c50581ee817f07b402d8035037a1d640f7807d00ea364406280be837b07b402d8023006a36946c9807719d606f46ce857700fa0fa40f781a5198e0e540a08a8d000a27142e582cb1b5a36bc25a84410abe20bc0ce8d26837b008c0f680351b4a01dc6758417036a0694693866d0c921df441788130e750696675893b198d047e6748277003602541e58d9a817f33a46cd80bf036a1b5469240d78646069202dc05b0336047a02dc1ed00b600d46a0883d01ad05b603b8cea80b7047c3ac803500b6047c28b80c59b22031434d885b0ee9047e0f68023006a36946a1807d03de0e545058141044a074c17a830f06060b2c1dd80b51116331c0cc835d0f95016e01181ed00b6047c018878501ae05b40cd8cea82db07b402d811f00621e1403b80d7804600d46d2816d19d1016e0118035023e048402d8d410336350a02dc05b01ad066e01a80e880b7008c0f6803500b5035e0f68023006a36946c880bf19d206d406b869b0ab2213c0de4121804600d4090816d806a1d6403a81ee824301dc6d2411f804600d46ce8d9b01d31d6428b405b8cda00c420b85850946261c03e81ef0fe2016c1ce40d7806a349205fc5651989008e3e48022813b01d46744023804605b40a082cb14160bd40f68395138a00d405f80d7013a01341bd864d1116) (ReplayFast.packedGroup 6 0x2fe0dc80310cda04a405f80bc82731364242813880d709bc1e0825d082a35f4143806b1af10a1e6bd811d003e105401882f90a2d097613786a51aee0276032825d050d0146028809c850f04dc2b8813f066a1d72142c5bb071e076a141c2d704f70e3c05a425d8ad20aec2b88271069e1a5c0d28730807b1fcc01e423f803608fa042c41501090966318825c8443189c22940c18d960302100c025052903de07b8028827f0d3c09f41bd802e06f20b4c169005103be15780ee83e704b4014419f822211c208ec11d19f9031631280c482e7007c20b87eb00a20e920a1c4f102a1047603d811c826b01e40d9411d80520f1a084c3890e09027e36d80a280d724d40514053842a34e201fc105064500de304823a805300a467e8037007e002403d8d6f1aee028c33582010c9201e43bf403f805200dc09a80a2807b0f9c0294029813e343404f81f3007a00a401b8173007e050c09a843f1a1601ac68281091a0e0474332819e821309cc03b84b519a22a34684406b8e1e1e9c2df85350ba201ac08487e083e7027c01f803d19f6050c226810905a505fe166858e82e7027c01f8d00823b0b9419f866f06b600a414282a3050d01ae20c806a813f00fc01b803d023a01e403d88a70722027c6d5411d823a0164084807900e633741008cf0823b36641008220813f1c1c505406b82220caa029c4e105ce14a4366403d80a600f40f98a851a19014e029803d006e127c21f8b27007e230c68084510aa6153468687cd00823422029c03d1a0a00dc01e81f31966014c4618d0104f63432029c03d03e634343d384d105fd00f603d803d007e00dc0f9817300a60a0c04f8dab126a0c5c02c878700821e5c299855302fe1dcc224806b1a82096408e409f807a194c04f42838ca6027c6c8427b8e1e1e9c27884b30c55014e0298cc482e700f401f81f3006e05cc141846704f619bc2bf8daa85070ef46c8427b887e010413d855308a105ce1de8cc4807b01ec01e81f302e62a146d54173807e00f40f98a851b32333401b8293059605cc20c831b1b6100f601f81f3006e00f46668d991b560a0c27e8db68507119c379845110a2373c21084b3083215640398d2d19e218f4256403d807e07cc01b8283006e10fc13d82011b22369c02c846708a214ac2ac84bf1a4a33a401e821c85070804662427b89e21c3c59942778912115a10bc2cb0c450806220866f054907ce0f980370722106467d8cb9087e00fc6a9807319ba13146ad82011aba0a4c1658173086d080623384fd08a2152c18d83ed1ab107ce03c844d006e1064659843f007e340403a8cd1098a34240f98d0b05260b2c0b983f083e710641fd88930636341c14b83a0813f10643358648806f00dc04f8d7683bb207c6aa4037813e00dc6d14051802e15a415d8ad100a206f209ac30d0526138c1d481f3059100de04f8d0d013e00dc13c8130806f027c01b813180f636aa01bcdb1006e19c420b8001026a05446db82f509e204c416881dd1b3236d402c82010dce3332100c46d052e085a0eec6530fc906fe00d86550ab5067e014828282fb16fc3d3853103b1027e1c9809e82870164680409f813e340c35e8d03088201e46aa409f864a067c04f8d0102860134683414380ba32cc6828cfd0ce2105c324880d096a188c16581410a2d027e026819f00ba00dc20b81bf02fa09dc03c81ef141605041ca8143013e00320cfc19f0402110467d81dd196618ec16941dd9a0e00046858d0119fa19c401b815109e204d417a829708da077440682179ca609ec440419f8402067c1af8300833f085c1b88441033e19c401b815109e204d417a800100f20fac6a98cb91ab61b4423682971ca609ec34040c180fe2b0c26880c1095d0e4e03f800b1c550d7e01b840b002e1104039807919b50c0610a844100021a8a12bc2151a39085e338803702a2140c09a8713074e0e4c1af87e70179050e1cf814114160dc402686b304ee223c0a6403d8066024c32383c9002e282c0a081f506120c0401e8501028505f612b817c837f00dc3cb830d0752085c0df43cb89e636da1dec66f0afd05ce0b9882c872319bc0d9438199be01dc6b7432984561702140c6eb05010a9e2f180a6846f08dc260429581f6003c0334283854e0a0c53242158da602ca0f6c66d039b19645c4410980521c52059cd77039a07b4059805d10da33f414a8d6a816735dc0e681ed00ba00d46b280b308f6042443e41cd9aee073467e83291ad6085414ac05908820a52194c1cd19fa07b46bb8215006a3594192c671100107360f68d77039a346c65d8d65006a35bc1928d6b0ab201346b8836d00fa0bd45058d4a864b35dc0e68d65006a35bc018804d1ae2016c3c2809683db028c6b641098ce2105c23d81ed090d02860158417002a042423d80b3001a028423f42998cb220d42aa83810cf10a0630285c0826704cc0ed423f879601fc7288943106a06e442942398bce1702084c02b08320054192847b05a2003423f81090a1905e61de82988163136c23740a39aea028c02c80b11aee05e4209421580f635ba0bcc441052a33f205dc20d05ce135c52c823914f502c605180b11ade13cc6bb80bb1a6608fc03e885503de218c1f7839514160bd4371878f0ef21dcc2d58787081e35ca05dcd6f09e61ed4016822514160534111835d042a05e46b98199096a))) (q (q (ReplayFast.packedGroup 6 0x38429181a5808613742b98431112601d436881c91971040632d810081c3010c20c8ceb19da33bc672870308ca01642188253112607aa030c04501c2339c03080731a050186673804300c2047e03a8d5481c301140a3811f02ae03840398d0681c3080c23280e081e30b2c291820308ca03c20abcceb19da33bc672836319a1047e0a38045008633c403080430832047c129807500b2354a08fc26f02060b2c29184dd01e1018603082c5058e0c3c1818389016a0d1c3b1842b165a10ca030c65b05ba070c0304103858a185c181811e81e301d46a98d5b0da2163a022c04301e2339c6d18073008a340a078c04302aa0b2c008811904be131c259814702060114078815719d633b46778cd109fa0bec0e0415780ea113a097cceb19de334419d8cb081e30e5438785bf0ba2075a022c119098e008432d840d01e20d1c02241038086055416e82d70022046412f84c7004209bc0d2822108ae04bc08180b502ae064667880751abd055e2dd822d071e075a097c119098e0694110815505ba0b5c0ab80210cb604bc24d83471ca213dc05a872713be1d3209dc2d50275051e0e280438022010c69286630086004403b8cd680870bf4021412f8cb609b40db82b681c7009407140438cc6010c113411f87fe0af40c841018026051a021c1010086196c0088ce91b22047c0dc80751aae04bc1ca83ff068e2bcc5c08cc50e16350208fcdab020304040218011023e08d603b8cf083d70724658411f85c2047c02041c3868e06de3b187388203010c0e1807d00ee339466e882f19e206dc4248141025e1f0c16583470ec61ad43bd842a8087008402181eb0202369a0f5c5050202070e03b8cec83630d4416a40f181e20b5c0ff8268828f0aa408180f1828e0b740784147850e09b2097c14105ba0182081c2ad1145040611386bb0202008420a865b020601dc0dc80751aae36ac324814114160b74187822304b6228a081c1010042105403b8da5198a011c0398d411a0a373403a879282031a94010865b03d60aa408082b10386051c435848d0e4e09543504101882a196c675857519de33c467486a50042105432d810108c210e4728812f00f60b54668807d020600940d88cdc820313cc32d82a90c1a0f9414482f51146040438841eb882a08d433981ea846b32c467484150cb633ac23582910c1a15d467742279b3601dc673420b8552004c16282c715ea17f4136404f809e363a102c3950b7e10cc3bb420380e634020f5cb2319d5079600c81e4817f08fc2b180be83d3220c355842c838b196c20841a9845203620c2caf915fa10f20b6c893074105663d384bb0e1d04ee21e8e510916115a08fc09b02ed023621787870082026c0bb88ab04c610ac2d0856b0c62178404686e506d1026e04d818480ab12b42648178809f330c1b68d9c8023013c008801f1b31013e02a8059002209bc0f18321009d03be000830680ab004400e826f1b460c841a787dd0cb604dc2b88db5009e047c678853d15e607a41658289097e36c402a84650bf636da075c3e102b2355a074c3e303b6074c3d0823880c3088c16482830589015618286670f3e02243c886f8809f0d3c2b881370cb6007408f80e909ce06a2008c65b01d61064008813705ae15c400e82490732007c137807101de15d427c8da11b5e01846d98cef04ba125a008c571051204dc16b834f01d60074124853d0732007c137807101de0184008820300b2363c69e8d010aee132a008c34f0ae204dc00e8249002203a42b08567009e09140038235095a015406d40eb803e03ac09b85710a7a0c84077813b02da36843338797038a0c4418286b70b8905b6369801f06420e64274816d026e15c419a8289059603ac00e80ef027636743568d8f19ce367c02c84b700f61c0c2fd8d031206372c26e40ef86421dac077416d81d604ec6cd40eb8732007c0f58321026e15c41658289040a082c113816d00ee03ac677416d82da36ba113c07719d633b4232860c841736946d38ce902da119425f85fb1b5108161da8d9082db03ac0b68da483d7007c21f834f03d603ba101c549009d079613f8268809f102c027820502fb0e540be40f18d620e72030c10f08321044426834300c2079415e40118832094c00880f083d314f41548581016903ae23286670f2e03ac1a98e1107e61d2a075c27501d620542b687b70405071638e81e90eb503be2b882ab05620d3c07786510cc20efc3af81c50ac2210c3978797016a1d2c1b0820b14360dca0e2c661077e1d7c2b0872f016a1e6c2be874b038a1092107c1110e79018608885bf0f4e1c3c4c285210c2618940ea81f509dd007e0308023044e09c46b6811d0062083c00f8415001a016c6b8427180c2008c04f822784de072a080c6b1059103c6088853d0b02040204ec227029101962b4806501d1022618286fe80c309bc0308321013901ae116828480c301ac04486590ad20aec1388b8901e2118458a885d0cda199c110849b00c203866db8db51a1a368c30a8db080c315a415d82710cb229cc0448b15099a0184012848b0222091430f823501c2012c39a41738c4e144c21d406b9b561b6c0b9806a850f012c162417390ba0aec2308db71b6205cc6d184f31066110a0b9c85d1b620a341038db5097201f467881731abd09766a385771b4106e64538d0482530e3c254819d0169) (ReplayFast.packedGroup 6 0x105420b8067009e090c240838706fe03b2033c06d02ae02dc08e83c9082a105c03480670902013a033c009001e04140ff806680d301b40ab80b719fe10643238135016e0fdc06d84070012002c20a800f151a05041ca821d03a602640fc806700d2047c1c2818e81b72f4c109823b072a222205bc0e101b602da078c04f01e103b620a86450346067439440db81c2066406d40e180860ae428d40db80da055c004800b082a105c100816103fe146c1ae872b01da013c06bc0a31acd01b620b806d01ae036c0118d6d0146271412180e102d2066405681cf01d9036e079831301f6191c00780f300860d740cc80d901b613fc3a540f381f6374c11780f2820f0ffc0218a8e81db08040b08415082e191c3cb844503121d2a06dc009046205ec06d40e9951e0b241e980b480f301e468640d7828e3434048c419026101b6007809101b2101c1fb8009082e191c036874f06a2186c38681a30ff6035a036c00f01220364004864506ea0de41bb806d01da1054004809106f2003c1bb806d00ce041c20b8493016e0dd420c864701d212a40d240e9882a151206cc009082a105c1c283870ece1d943a340d7831e091a05bc4170c8e02b40b5874f06a2161c35580b6815b0e141c382008123055c00484170c8e035c0978091023a03ec6e980d904520d9411e8a0b02ae0d9407d800b001e06ac0564091825e035c0ab80090016105c323800f0046024407d8dd301b208a41b281ab047a02b60958ab3048602d2048c023025e055c00584190c8e003c056818b06ca20ac1ed83cf07b207e40fa81db0b82189c30181a70e92024420a8009082e057a056c023025e035c20b8647001e051407480ad057202d20d5c19b03f20a9a0cdc4190c8e066a056c00b0832191c0fb81d303aa0ebc05685e303371b042e040e9882e191c0a28023025e035c0058419071e03a20afc75f0e8d04be06b81ab0012105c32380fb0d9203640af86330479035e0ab8009001e010c0d58109060a066c1638459025e035a0cdc00b082e191c19682c1016a0f5c1ee83df0335010e007822305c6010c16341ab8832191c0d2c1b30832116a0cdc1ab0ea2076c2cd8a1a825707dc276812a83270b2454782c5079e11e20bfc8f911de094447a416d85ce1ce20b4c16902d70de41bb820082d30f3c0078591016a0ebc095416581f600241d681650bfa1a5405a416586fe0df4100415f80120f5c1ec80d882af1914323831f03e5054e1d187ba82a3000402e40dd897a10240b5401d803a195c38c824b01ba09a20a3c01100460472097c3d1065e0c62093ca0b1aed049618582c4824705940f9411f8b3e15aa06ec65701b9040e1bf838304d5040600c865b10820d340f24013853e1e240c6801304d605a41ba830b0d3900d6008803481e308546b44015802a109a071c24d01c30e2c34640dd8786092c1a540a983da02860988d0c810701ec167407180ae047200ac01503c1009618989c500e2054c28a82110b4e0094093407182a62d2c28a82110626153c39180250ede1bf406e86bf0a8d01563d385bf0e1e0e545058141108a083c310404d849e07cc0268d7f011e00f2026c071007a015465f80a91b0612d403e8d8b1a9e01340a082171b0901c601e866d024633fc02c824f014101563368d89049e017409183f500aa35fc041807080ab01741d3866d00560544281850b017a107c02c840503c6338c68f855900aa02a61038d8680ab0b3425f86c30f7e1c0c1a083bf1b0900f66c48d8100aa360c027803d01de32fc03e8d4f01c202a46c340e1882a093c17b80e08153057c05440e19b0a0494362403d809e01546c180e10caa00f407740e180aa013c6c381931b0a360c1308d890e0636046c184f30432362c33b8d4f1616282c2bb82f50839032e17a80e2809f36246c080551b0613cc6bf804f197e1bcc295807710aa12cc25a8ce307de361c1738a5905ea1b8438081f0809f35fc6c480551b0636040708d87019636146c48d7f01c2361c02780ef80ee338a027c31b0ebe1b5c3298661085e12641738a590cf60c6409583b1016a0acc5328201043e124402740e1896a362c1398d85051e0b2c0a0807d1a9d032e13984b3096e01ec671823319fd015602a824f039a05c46718d8b05fe033a02ac24f1afe032c02a8ce300b2362c22080cf80ea353a065c419063636246c38d7f1b02093c6c2870308ca05fc6718059019632fc1fd812502d9032e20c893b017733fc050c0791a9e11046c5407389320b9c22c81fd064619f2038c66d02460e9c05085f30196079c077405594b20f3426b820d13ea179453d80bb01f6033a027c37f0a89011604f8d6c80870ec409540118cc6010c20c85890022010c0228055009e34b202ac2e102aa0b1c162819b0ade0ccc1a385fc809f0114137804305c20b1417a865b041605540088411035e01540388559009e04bc0398d0c80e306bc32d82e10416055416281030606134c172839b068e1d8c39982670ad618741bb8627093a1d3202ac26f0086011417082c505ea196c10581551982364c6c78ce5008e165c1018d3d09e2015408140458cb6010c038804308320c6c0224061898e0b5413b404580860114030820501c207740708043008a01840a3820502ae148c32d81a501e2082a070c043008a018410280e1023e339a070c0610202010c0228147040a)) (q (ReplayFast.packedGroup 6 0x44c0f7404187262c2a01fc03f001a043c03f800b008201242ba80b280830e4c6c0403f872600446c0403b8d0e038a006c03f00fe002c006843f0082045400f8e2b007501060d6807f001620a43248e2b1a761984008805b1a85003669f804b0006004469d804100fe0174091847700be04fc2fa8115001a16b41c483c2801b01742fa8115001a014414e867102de01fc003800300a6189412c82ef015605d40eb81fb0309014e028812308ea11dc03f8003017a014c0eb806305ba0b7c0c2406380fe000c13682c3076e0c2408040538c26183c0554051824611d423b807f00061d5406e400d853a1a1c03f800700060c2c02883c30736003416f835680a30b7404a404b83e634ec00f804b00a601c469a404b83e634ec0118d488093008c6d14041808201fc0058e2b1a75010e16e81ba808300fc00f8035022a06b4414403f80b234f201cc1bf053100de20187aa805b196c2314017802e00a66a7802780ea338a00bc0170052005c32588b1004e00b2014c15d03e5009e0a380230022005c325874101461dac6b64017840e005c0138d810022008c6b640278052005c6c28027005b360c03b8a8d19c5009e01381591afd00a60088023028e1d04051401d80b235fa00bc3bd002e190c32b80f6802f009c0f98029005a00e41758017003900ce019802f09ea00dc11d862502cd00a632b82f10032046c0bb8af70536035408d829b00320bc41508028803b02bc00e403983e605743c382eb05e2009c04688410496035433f402d808205dc09b809a80531e1c08088730ee61e743ea4027811e105432a80271c5615d401485250166008c6c04029804e195420a85750146008c02640278042009c020878705aa16f43cc8770804f04e426c86db00dd005e38c80d4801b0c540d44009801215a408880090f0a06f4006816300a100360de8ad106fe005c0a48389071e02d403482d9064600341dc82c4802f002420a863f00a10026014802d0952002410e8a0b07920d241114009804e00b40de800900720e3c1c484a903ea005c01f80fd030500fe013802d037a002401c838f071212a416c81828013002401681bd0052009c0fa80170222177401f82e7018a01b201fc02d0952005c0fa8009037a1774013834f03e60d2413e808100ce01cc2724009805a12a401381110012086c0848049071e0d2405a82d9007d00b60138111005a0024007821b001a06740cf810901120122016c029004e07d400b811100960b9c016821d018a18d42e084010bba052a01cc7ef02921784194402d822206d4014802d00960b6431c80630072282c1ca851b0fde05240d080d11436024c323874e807304440da8029005a18e4031802703ea005c01c84010296286c2f085c10c0e1d3201cc111036a010c014802d00960b6415a82e705c618e403181f5002e1fbc0ea838f058208ac05a837f03422b4401c8091014e03fc22540918b0e176446a86e90d121d3201cc1b5002e024405380390e6e02f429f86a0812306d407f80c7092a024c32386450d3d012e014802d00c6009c0fa801702220c8c13e8141010200e42728a5907720324066809303360752021c029004e07d400b811105be060413e8081001a139401cc62f0bd2052a016c1f5002e07cc096868705be00342ea4029802e00a4016803903e610a41c6402d805212a401682d905c6060a016c4a9037a010c0138111064609f404085e909ca29641dc804b005a0dd42d74039805207d400b819500720e2405a82d904860c8c07e84588073065401487050c2202d2014c38f0139009e0fa80170222026401387ef03aa12bc258898507a6135430980bd032e08ea013c09902221cb42dd802703a20b1c164861105c614b41ee80b50122143a013c5bb02221cb420c81f5002e00a4013883f032e0bb2014c149071e04440a680990e5a02b416282df05b200a405a80a500720f140d08561037902960a4838f0222053405682c505b20292056c149071e04440a6809905820c8c13e83310772029605a83490251026608881c70e5a10640fa8017107218fc41f8099075602b40a480df01920b0405240ad81a2208c164409983aa034c2584091832a058c0a483af01130b6413d40818646150413e406d8b8218d2034c1f5002e029c19b827c809307d400b81110fde052430485c10c5e17842f181bd014e058c024814a801b044419180490019019e16282c707120c12031c1f5022220ac1b2837906ea12a202fc1031c2d010e00483268077072c36d804e801f002449d400d801e0024006403783b200dc0e940098c8a0e640368157082e013c0368157001233fc03380908013002420380670c8a153c4e28165015a05b2004c06d02ae105c0278243082e055c0368043009e019c20c85b1027a191c0d9800f010200ec00482e3151e041c16383b3023a0ec41d6890d014a23a447c817f0bbe018c02f88ff11be164c1b58152809f013406b4009816a002432383050592064c07483d511da022437c85390a5e055c0058417083233fc28e82090c162d8c69d40438212010c12183050f0602d2021c10900da055c20a8417008602d408282d9064603c2021c15700da105420b838f0592010c027811c80cf01b40ab8415082e02dc08e8067009e0f24121848080cf019c05b811d00da003c026864706ba03642614067816e04741e4806d02ae) (ReplayFast.packedGroup 6 0x100060044002811d001635aa002c0070006008c03c8004800f000c01180011b32000c00f801300461ebc002c001000600240118d99000600240118d5f011e000c00f80090046001c00986db000a009c00740058006007c0038013005a000c00f8005011e005400480231b6e36ac66686591a9213cc14580470aee01dc2ce8db119e20d4c330875f007200340d840078006007c00480230db6001c050400f844a006c14086eb007900260018011023a0024005c01f042a002c00a80571ae9002e0018011013d002600180111ad600060008003001200640118ccd0012006420d800f0006002400c80231b56000c00480190046005c0054019800600440518d75197600540108214801f1064003831b00420062004c0030022002408e8cbb004a003c1c040098006008c0048025199a005e6d5800f046900260048015083600740018023002e36aa00ec0030046002e03d8d0c8013000c011815119990006000801d00ee00a4001828b0046127c0058015083600441038db5096a01f40f780091a5a156403d8a951a1a0d040188057084636dc07a8db08053000c1bd801d801600540018011023a015c6ba82150052025a000c00b002a105c001801d004636ac103800110da0c6c0178db6803b000c008801d006a35ba00ec05d0005002e0018011003a061c0518667023a0c4c4e2802508ce3ad422881270ada13c400586ff00fa01d41ea8d7b05d2338200ec003003a152c1f4401d80060044051811d06260094093800b00fa35ba00dc02d004e05e431886290b82021200ac0030092000c0088d6c80270094003c003002202cc0038015040e000c01a801b000e081c009401b86ce17ac3d885070caa133c20c8a57035e21a458e843509421b342cc85a505b6219401b874c8027000c01a8da3035e004a00ac007040e001c0d78003006a006400a8da31b6e3334686833b1b61006600180350026368a003c0070032000c00d803504f20074015802f9a1a36c46da82fb011e04346cc402b8006004408e80351a1a36c46da8ccd05f619b4252802b0285007600180351b6d006e003886d0033000c01a8da2800f001c00180110146005e20c831b0027000c01a8d9902b636c2003c659067a001c0018011014600d46db8db5171219841668db101860a342e682f50966021c04582c505922a3c3d984af05e60cd40908920800f196419e8003006a33c2002c0030022095c0118d2c8007001c0f98007002e000c00282410cc603aa002c003000e1a1c009818d003a0b7c00c8abf063a001401f85d50b8e04dc00d401d800e000c00b812d01d5004e0098003000e005c1fb83ff15de0e5c07280ea8027000c003801700760fdc14e801d157e004c075802f024a0c2c34e83590d5e27bc314853b046d0076003829d07fe000c343801704821e2407582df0032175413283450037042c30c40038cb6001c00e803b000e05041ff83f7072a2ab438c8003003500760038033003a040418486a8803b001c0198125003900ce0038033005e006a019c2df003b005c00e80831a1d007603b807b19a9001e00b8d8304c200cc00e8d65000e362a019c65b0732005c0778d82803b00cc6a74007800e10fc3a0801c800f360400380171b063604026805704c100ce00b86768007000c019403f800628ba01ec003026500b600182188053000c0da4027800620f2010c00303c5003e001800e802f005c01681f2802f000c00b8027009a009405d40178cc6000c0108d8b002e05f40144021800600840aa82d705ba19741cc811919c600f44548061016a01ac067403d8006008432e839919c6055416e8065030a01d46a786911b15009e08e8025000e035a00ec24f03e6013a00dc2d70085003600d80b0801700440f7400785fa3592001c0590726009c00183550039000e020839300fe002c0038003057e011401e80450082008c01f800d00fe012a01fc0450046001c0208003057e368a006c04500460144020800d00fe002c2bb8ccd007e0a2c1a9859d12520f2a022c0070082000c15f8027008901460208003091a01fc00589290cc2295c08b403d925200f2020c041072636140138d71004636c2013c041072600440138d8480830e4c073804100a619cc006814f1b16016c02883c71b06019402a811480b7014c073807f00a235941cc80ee80830104029c01100b6014c02ec0111aed014e008805b00b23664146800d00a615dc008805b029e01fc0058003003e04542ba8db71a5a132c0238d0d199a01745c4817301f204ea02ec00d0aee36dc2658d0d087e000c6d584f300ee111c0658cf080a7004402d8da300220164029811d1ad6015c00f80b280a7004402d80591b320a34029801100b601fc00580b91b56077c6db8db5015212e405f8cf080a7014c008805b00b207b46cc40538022016c6d1405180fe002c2ba803c809719845c48daa808719bc021403f8cc20ce4006814f00fe000c3af835103d21d3a013c00b16450036013803f001a07b4025400d80220034089851700220eec6b7404b808200441b740418726007201fc03f004f01041c9801d0096360c0608026807f00fc03f800b002201442ba80a280a3003402580510046044c03f8dab171205c40c84051804601646cc404b80fa0106020800d009600d4414404b8022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32334 : (runProg 6 (evenMask 217) (s32334,get4 s32334 0) p32334).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h41 h50 h57 h85 h89 h105 h117 h122 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u57 (R u49 (R u41 Z2901 41) 49) 57)
  have u59 := (R u57 (R u49 (R u41 Z2907 41) 49) 57)
  have u61 := (R u57 (R u49 (R u41 Z2910 41) 49) 57)
  have u25 := (R u57 (R u49 (R u41 Z2913 41) 49) 57)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s32334 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3460,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z719,Z5184,Z719,Z719⟩,⟨(R u96 Z1649 96),Z6274,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u48 Z2411 48)⟩,⟨⟨Z247,Z3759,Z247,Z247⟩,⟨(R Z983 u81 81),Z5393,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1853,Z6546,Z1853,Z1853⟩,(R (R Z2651 u50 50) u51 51)⟩,⟨⟨Z385,Z4584,Z385,Z385⟩,⟨(R u85 Z1175 85),Z5785,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2001,(R (R Z7118 u25 25) u89 89),Z2001,Z2001⟩,Z2840⟩,⟨⟨Z563,Z4946,Z563,Z563⟩,⟨(R u96 Z1452 96),Z6052,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2233,(R (R Z7579 u25 25) u89 89),Z2233,Z2233⟩,(R (R Z3181 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3510,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z748,Z5236,Z748,Z748⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6328,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,(R u48 Z2462 48)⟩,⟨⟨Z292,Z3821,Z292,Z292⟩,⟨Z1019,Z5531,Z1019,Z1019⟩,⟨Z1873,(R Z6626 u61 61),Z1873,Z1873⟩,Z2679⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4752,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1212 32),Z5837,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2028,(R (R Z7238 u25 25) u89 89),Z2028,Z2028⟩,Z2892⟩,⟨⟨Z607,Z5056,Z607,Z607⟩,⟨(R u32 Z1530 32),Z6102,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2280 112),(R (R Z7701 u25 25) u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u123 Z3256 123)⟩⟩,⟨⟨⟨Z160,Z3619,Z160,Z160⟩,⟨(R u48 (R u32 Z793 32) 48),Z5272,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1770,(R (R Z6408 u25 25) u89 89),Z1770,Z1770⟩,(R u112 Z2487 112)⟩,⟨⟨(R u5 Z315 5),Z3866,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨(R u85 Z1070 85),Z5649,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1946,(R (R Z6829 u25 25) u89 89),Z1946,Z1946⟩,Z2777⟩,⟨⟨Z505,Z4816,Z505,Z505⟩,⟨Z1307,Z5930,Z1307,Z1307⟩,⟨(R u112 Z2071 112),(R (R Z7345 u25 25) u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u123 Z3035 123)⟩,⟨⟨(R u5 Z638 5),Z5072,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R u32 Z1574 32),Z6148,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R Z2342 u105 105),Z3331⟩⟩,⟨⟨⟨Z185,Z3661,Z185,Z185⟩,⟨Z923,Z5336,Z923,Z923⟩,⟨Z1818,(R (R Z6500 u25 25) u89 89),Z1818,Z1818⟩,(R u123 (R u113 Z2603 113) 123)⟩,⟨⟨(R Z352 u69 69),Z4124,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1128 85),Z5727,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1969,Z6951,Z1969,Z1969⟩,(R (R Z2810 u51 51) u53 53)⟩,⟨⟨Z542,Z4902,Z542,Z542⟩,⟨(R u123 Z1405 123),Z5994,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨(R u122 Z2178 122),Z7447,(R u122 Z2178 122),(R u122 Z2178 122)⟩,(R u123 (R u122 Z3081 122) 123)⟩,⟨⟨Z677,Z5133,Z677,Z677⟩,⟨(R u96 Z1608 96),Z6216,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2375 112),Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3488,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z735,Z5191,Z735,Z735⟩,⟨(R u96 Z1653 96),(R Z6290 u61 61),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u112 Z2431 112)⟩,⟨⟨(R u5 Z255 5),Z3763,(R u5 Z255 5),(R u5 Z255 5)⟩,⟨Z989,Z5415,Z989,Z989⟩,⟨Z1858,(R Z6566 u61 61),Z1858,Z1858⟩,Z2664⟩,⟨⟨Z403,Z4652,Z403,Z403⟩,⟨(R u85 Z1185 85),Z5794,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2010,(R (R Z7123 u25 25) u89 89),Z2010,Z2010⟩,Z2862⟩,⟨⟨Z573,Z4992,Z573,Z573⟩,⟨(R u85 Z1500 85),(R (R Z6060 u25 25) u89 89),(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2242,(R (R Z7584 u25 25) u89 89),Z2242,Z2242⟩,(R u122 Z3190 122)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3531,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z764,Z5248,Z764,Z764⟩,⟨Z1750,(R Z6346 u61 61),Z1750,Z1750⟩,(R u112 Z2474 112)⟩,⟨⟨(R Z296 u69 69),Z3828,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1027,Z5555,Z1027,Z1027⟩,⟨Z1899,(R Z6670 u61 61),Z1899,Z1899⟩,Z2749⟩,⟨⟨Z489,Z4767,Z489,Z489⟩,⟨(R u32 Z1219 32),Z5859,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2041 48),(R (R Z7243 u25 25) u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u122 Z2990 122)⟩,⟨⟨Z616,Z5060,Z616,Z616⟩,⟨(R u32 Z1534 32),Z6110,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2287 112),(R (R Z7708 u25 25) u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨⟨Z172,Z3635,Z172,Z172⟩,⟨(R u112 (R u96 Z819 96) 112),Z5287,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1796,Z6418,Z1796,Z1796⟩,(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121)⟩,⟨⟨Z332,Z3875,Z332,Z332⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5671,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1953,(R (R Z6834 u25 25) u89 89),Z1953,Z1953⟩,(R Z2781 u117 117)⟩,⟨⟨Z509,Z4848,Z509,Z509⟩,⟨(R u122 Z1349 122),Z5958,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨(R u41 Z2084 41),(R (R (R Z7352 u25 25) u61 61) u89 89),(R u41 Z2084 41),(R u41 Z2084 41)⟩,(R u123 (R Z3046 u121 121) 123)⟩,⟨⟨Z651,Z5087,Z651,Z651⟩,⟨(R u32 Z1579 32),Z6170,(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R Z2347 u105 105),Z3339⟩⟩,⟨⟨⟨Z189,Z3672,Z189,Z189⟩,⟨(R Z932 u81 81),Z5362,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1824,(R (R Z6504 u25 25) u89 89),Z1824,Z1824⟩,(R u113 Z2613 113)⟩,⟨⟨Z357,Z4172,Z357,Z357⟩,⟨Z1133,Z5745,Z1133,Z1133⟩,⟨Z1973,(R (R Z6984 u25 25) u89 89),Z1973,Z1973⟩,Z2820⟩,⟨⟨Z546,Z4910,Z546,Z546⟩,⟨(R u32 Z1420 32),Z6012,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u122 Z2182 122),Z7497,(R u122 Z2182 122),(R u122 Z2182 122)⟩,Z3134⟩,⟨⟨Z689,Z5145,Z689,Z689⟩,⟨(R u32 Z1629 32),Z6238,(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u112 Z2385 112),Z3430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3495,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z739,Z5198,Z739,Z739⟩,⟨(R u96 Z1657 96),(R (R Z6306 u25 25) u89 89),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u112 Z2435 112)⟩,⟨⟨Z263,Z3795,Z263,Z263⟩,⟨Z999,Z5459,Z999,Z999⟩,⟨Z1864,Z6580,Z1864,Z1864⟩,Z2671⟩,⟨⟨(R u65 Z437 65),Z4732,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u85 Z1189 85),Z5813,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2017,Z7173,Z2017,Z2017⟩,Z2870⟩,⟨⟨Z591,Z5014,Z591,Z591⟩,⟨(R u85 Z1507 85),Z6070,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2259 48),(R (R Z7689 u25 25) u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R (R Z3233 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3564,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z768,Z5261,Z768,Z768⟩,⟨Z1756,Z6362,Z1756,Z1756⟩,(R u112 Z2478 112)⟩,⟨⟨Z300,Z3854,Z300,Z300⟩,⟨Z1031,Z5583,Z1031,Z1031⟩,⟨(R (R Z1923 u69 69) u117 117),(R (R Z6720 u25 25) u89 89),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R (R Z2756 u50 50) u53 53)⟩,⟨⟨Z497,Z4776,Z497,Z497⟩,⟨(R u96 Z1235 96),Z5869,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2048 48),(R Z7306 u61 61),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u122 (R Z2995 u121 121) 122)⟩,⟨⟨Z621,Z5064,Z621,Z621⟩,⟨(R u96 Z1548 96),(R (R Z6128 u25 25) u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u41 Z2313 41),(R (R (R Z7722 u25 25) u61 61) u89 89),(R u41 Z2313 41),(R u41 Z2313 41)⟩,(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨⟨Z176,Z3642,Z176,Z176⟩,⟨Z894,Z5304,Z894,Z894⟩,⟨Z1808,Z6432,Z1808,Z1808⟩,(R u113 Z2552 113)⟩,⟨⟨Z343,Z3879,Z343,Z343⟩,⟨(R Z1119 u21 21),Z5692,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1957,(R (R Z6890 u25 25) u89 89),Z1957,Z1957⟩,(R Z2785 u117 117)⟩,⟨⟨Z518,Z4862,Z518,Z518⟩,⟨(R Z1354 u89 89),Z5966,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u41 (R (R Z2105 u9 9) u33 33) 41),(R Z7422 u61 61),(R u41 (R (R Z2105 u9 9) u33 33) 41),(R u41 (R (R Z2105 u9 9) u33 33) 41)⟩,(R u123 (R Z3051 u121 121) 123)⟩,⟨⟨Z660,Z5101,Z660,Z660⟩,⟨(R u96 Z1600 96),Z6182,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u48 Z2351 48),Z3357⟩⟩,⟨⟨⟨Z193,Z3680,Z193,Z193⟩,⟨(R (R Z957 u3 3) u17 17),Z5375,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1843,(R (R Z6516 u25 25) u89 89),Z1843,Z1843⟩,(R u113 Z2617 113)⟩,⟨⟨Z374,Z4308,Z374,Z374⟩,⟨Z1140,Z5757,Z1140,Z1140⟩,⟨Z1977,(R (R (R Z6991 u25 25) u61 61) u89 89),Z1977,Z1977⟩,Z2831⟩,⟨⟨Z551,Z4921,Z551,Z551⟩,⟨(R u32 Z1431 32),(R Z6028 u61 61),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u41 Z2193 41),(R (R Z7516 u25 25) u89 89),(R u41 Z2193 41),(R u41 Z2193 41)⟩,(R (R Z3152 u117 117) u121 121)⟩,⟨⟨Z695,Z5150,Z695,Z695⟩,⟨(R u32 Z1638 32),(R (R Z6250 u25 25) u89 89),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u112 Z2389 112),Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3501,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z743,Z5217,Z743,Z743⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6314,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u48 Z2456 48)⟩,⟨⟨Z287,Z3813,Z287,Z287⟩,⟨Z1015,Z5505,Z1015,Z1015⟩,⟨Z1868,(R Z6598 u61 61),Z1868,Z1868⟩,Z2675⟩,⟨⟨Z471,Z4741,Z471,Z471⟩,⟨Z1199,Z5832,Z1199,Z1199⟩,⟨Z2022,(R Z7201 u61 61),Z2022,Z2022⟩,Z2887⟩,⟨⟨Z599,Z5028,Z599,Z599⟩,⟨(R u32 Z1520 32),Z6084,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2273 112),(R (R (R Z7696 u25 25) u61 61) u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u123 Z3249 123)⟩⟩,⟨⟨⟨Z139,Z3615,Z139,Z139⟩,⟨Z774,Z5266,Z774,Z774⟩,⟨Z1761,Z6384,Z1761,Z1761⟩,(R u112 Z2482 112)⟩,⟨⟨Z308,Z3861,Z308,Z308⟩,⟨Z1038,Z5603,Z1038,Z1038⟩,⟨Z1934,(R (R Z6782 u25 25) u89 89),Z1934,Z1934⟩,Z2773⟩,⟨⟨Z501,Z4789,Z501,Z501⟩,⟨(R u96 Z1242 96),Z5874,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2064 112),Z7316,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u123 Z3030 123)⟩,⟨⟨Z628,Z5068,Z628,Z628⟩,⟨(R u96 Z1558 96),Z6136,(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2335,Z3320⟩⟩,⟨⟨⟨Z181,Z3649,Z181,Z181⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5312,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1813,(R (R Z6494 u25 25) u89 89),Z1813,Z1813⟩,(R u122 (R u113 Z2556 113) 122)⟩,⟨⟨(R Z347 u69 69),Z3886,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1124 85),Z5706,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1962,(R (R Z6921 u25 25) u89 89),Z1962,Z1962⟩,Z2797⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4874,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1394,(R (R Z5986 u25 25) u89 89),Z1394,Z1394⟩,⟨(R u41 Z2145 41),(R (R Z7438 u25 25) u89 89),(R u41 Z2145 41),(R u41 Z2145 41)⟩,(R (R Z3075 u58 58) u59 59)⟩,⟨⟨(R Z669 u69 69),Z5122,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1604 96),Z6198,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u48 Z2361 48),Z3393⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z3708,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨Z967,Z5381,Z967,Z967⟩,⟨Z1847,(R (R (R Z6532 u25 25) u61 61) u89 89),Z1847,Z1847⟩,Z2647⟩,⟨⟨Z379,Z4452,Z379,Z379⟩,⟨Z1166,Z5765,Z1166,Z1166⟩,⟨Z1993,(R (R Z7057 u25 25) u89 89),Z1993,Z1993⟩,(R Z2835 u117 117)⟩,⟨⟨Z559,Z4931,Z559,Z559⟩,⟨(R u96 Z1445 96),Z6038,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u123 Z2223 123),(R Z7538 u61 61),(R u123 Z2223 123),(R u123 Z2223 123)⟩,(R (R Z3157 u117 117) u121 121)⟩,⟨⟨Z706,Z5164,Z706,Z706⟩,⟨(R u96 Z1645 96),Z6262,(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u48 Z2405 48),Z3454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3462,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z720,Z5185,Z720,Z720⟩,⟨(R u96 Z1650 96),Z6276,(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u112 Z2428 112)⟩,⟨⟨(R u5 Z249 5),Z3760,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨(R Z985 u81 81),Z5394,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1854,Z6548,Z1854,Z1854⟩,(R (R Z2652 u50 50) u51 51)⟩,⟨⟨Z386,Z4608,Z386,Z386⟩,⟨(R u85 Z1177 85),Z5786,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2004,(R (R Z7119 u25 25) u89 89),Z2004,Z2004⟩,Z2841⟩,⟨⟨Z564,Z4951,Z564,Z564⟩,⟨(R u96 Z1456 96),(R (R Z6057 u25 25) u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u123 Z2234 123),(R (R Z7580 u25 25) u89 89),(R u123 Z2234 123),(R u123 Z2234 123)⟩,(R Z3182 u61 61)⟩⟩,⟨⟨⟨Z87,Z3512,Z87,Z87⟩,⟨Z749,Z5237,Z749,Z749⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6330,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R u48 Z2471 48)⟩,⟨⟨Z293,Z3823,Z293,Z293⟩,⟨Z1021,Z5537,Z1021,Z1021⟩,⟨(R u5 Z1880 5),(R Z6628 u61 61),(R u5 Z1880 5),(R u5 Z1880 5)⟩,Z2680⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4758,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1215 32),Z5849,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2030,(R (R Z7239 u25 25) u89 89),Z2030,Z2030⟩,(R u122 Z2984 122)⟩,⟨⟨Z611,Z5057,Z611,Z611⟩,⟨(R u32 Z1531 32),Z6104,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2281 112),(R (R (R Z7704 u25 25) u61 61) u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3261⟩⟩,⟨⟨⟨Z161,Z3620,Z161,Z161⟩,⟨(R u48 (R u32 Z796 32) 48),Z5280,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6410,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R u113 Z2506 113)⟩,⟨⟨(R u5 Z316 5),Z3868,(R u5 Z316 5),(R u5 Z316 5)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5652,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1948,(R (R Z6830 u25 25) u89 89),Z1948,Z1948⟩,Z2778⟩,⟨⟨Z506,Z4819,Z506,Z506⟩,⟨(R Z1333 u58 58),Z5934,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u112 Z2073 112),(R (R Z7347 u25 25) u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u123 Z3042 123)⟩,⟨⟨Z645,Z5078,Z645,Z645⟩,⟨(R u32 Z1575 32),Z6152,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R Z2343 u105 105),Z3333⟩⟩,⟨⟨⟨Z186,Z3665,Z186,Z186⟩,⟨Z926,Z5337,Z926,Z926⟩,⟨Z1820,(R (R Z6501 u25 25) u89 89),Z1820,Z1820⟩,(R u113 Z2604 113)⟩,⟨⟨Z353,Z4148,Z353,Z353⟩,⟨(R u85 Z1129 85),Z5733,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1970,(R (R Z6960 u25 25) u89 89),Z1970,Z1970⟩,(R (R Z2813 u51 51) u53 53)⟩,⟨⟨Z543,Z4903,Z543,Z543⟩,⟨(R u123 Z1406 123),Z5996,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨(R u122 Z2179 122),Z7448,(R u122 Z2179 122),(R u122 Z2179 122)⟩,(R u123 (R u122 Z3082 122) 123)⟩,⟨⟨Z678,Z5137,Z678,Z678⟩,⟨Z1624,Z6218,Z1624,Z1624⟩,(R u112 Z2376 112),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3489,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z736,Z5192,Z736,Z736⟩,⟨(R u96 Z1654 96),Z6294,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u112 Z2432 112)⟩,⟨⟨(R u5 Z256 5),Z3764,(R u5 Z256 5),(R u5 Z256 5)⟩,⟨Z992,Z5416,Z992,Z992⟩,⟨Z1859,(R Z6568 u61 61),Z1859,Z1859⟩,Z2666⟩,⟨⟨Z404,Z4688,Z404,Z404⟩,⟨(R u85 Z1186 85),Z5798,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2014,(R (R Z7124 u25 25) u89 89),Z2014,Z2014⟩,Z2864⟩,⟨⟨Z586,Z4994,Z586,Z586⟩,⟨(R u85 Z1501 85),Z6062,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2248 48),(R (R (R Z7587 u25 25) u61 61) u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u122 Z3191 122)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3533,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z765,Z5250,Z765,Z765⟩,⟨Z1751,Z6350,Z1751,Z1751⟩,(R u112 Z2475 112)⟩,⟨⟨(R Z297 u69 69),Z3829,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1028,Z5557,Z1028,Z1028⟩,⟨(R Z1919 u69 69),(R Z6672 u61 61),(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2750⟩,⟨⟨Z491,Z4769,Z491,Z491⟩,⟨(R u32 Z1221 32),Z5862,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2044 48),(R (R Z7244 u25 25) u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u122 Z2992 122)⟩,⟨⟨Z617,Z5061,Z617,Z617⟩,⟨(R u32 Z1535 32),Z6114,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2295,(R (R (R Z7711 u25 25) u61 61) u89 89),Z2295,Z2295⟩,(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨⟨Z173,Z3637,Z173,Z173⟩,⟨(R u112 (R u96 Z822 96) 112),Z5293,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1797,Z6426,Z1797,Z1797⟩,(R u113 Z2549 113)⟩,⟨⟨Z333,Z3876,Z333,Z333⟩,⟨Z1095,Z5679,Z1095,Z1095⟩,⟨Z1954,(R (R Z6835 u25 25) u89 89),Z1954,Z1954⟩,(R Z2782 u117 117)⟩,⟨⟨Z510,Z4854,Z510,Z510⟩,⟨Z1350,Z5960,Z1350,Z1350⟩,⟨(R u57 (R u41 Z2086 41) 57),(R (R Z7400 u25 25) u89 89),(R u57 (R u41 Z2086 41) 57),(R u57 (R u41 Z2086 41) 57)⟩,(R u123 (R Z3047 u121 121) 123)⟩,⟨⟨Z654,Z5090,Z654,Z654⟩,⟨(R u32 Z1580 32),Z6174,(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2348,Z3341⟩⟩,⟨⟨⟨Z190,Z3675,Z190,Z190⟩,⟨(R Z933 u81 81),Z5368,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1828,(R (R Z6510 u25 25) u89 89),Z1828,Z1828⟩,(R u113 Z2614 113)⟩,⟨⟨Z359,Z4212,Z359,Z359⟩,⟨Z1134,Z5746,Z1134,Z1134⟩,⟨Z1974,(R (R Z6986 u25 25) u89 89),Z1974,Z1974⟩,Z2821⟩,⟨⟨Z547,Z4911,Z547,Z547⟩,⟨(R u32 Z1425 32),Z6014,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2184 u105 105),(R (R Z7512 u25 25) u89 89),(R Z2184 u105 105),(R Z2184 u105 105)⟩,Z3135⟩,⟨⟨Z692,Z5146,Z692,Z692⟩,⟨(R u32 Z1632 32),Z6240,(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u112 Z2386 112),Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3496,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z740,Z5201,Z740,Z740⟩,⟨(R u96 Z1658 96),(R (R Z6308 u25 25) u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u112 Z2436 112)⟩,⟨⟨Z267,Z3799,Z267,Z267⟩,⟨Z1001,Z5466,Z1001,Z1001⟩,⟨Z1865,Z6582,Z1865,Z1865⟩,Z2672⟩,⟨⟨(R u65 Z443 65),Z4733,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1190 85),Z5814,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2018,(R (R Z7177 u25 25) u89 89),Z2018,Z2018⟩,Z2872⟩,⟨⟨Z593,Z5015,Z593,Z593⟩,⟨Z1508,Z6078,Z1508,Z1508⟩,⟨(R u48 Z2260 48),(R (R Z7691 u25 25) u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3566,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z771,Z5263,Z771,Z771⟩,⟨Z1757,Z6366,Z1757,Z1757⟩,(R u112 Z2479 112)⟩,⟨⟨(R u5 Z302 5),Z3858,(R u5 Z302 5),(R u5 Z302 5)⟩,⟨Z1035,Z5584,Z1035,Z1035⟩,⟨Z1924,(R (R Z6737 u25 25) u89 89),Z1924,Z1924⟩,(R (R Z2757 u50 50) u53 53)⟩,⟨⟨Z498,Z4779,Z498,Z498⟩,⟨(R u96 Z1236 96),Z5870,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2050 48),(R (R Z7309 u25 25) u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u122 (R Z2996 u121 121) 122)⟩,⟨⟨Z622,Z5065,Z622,Z622⟩,⟨(R u96 Z1549 96),Z6130,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2329,(R (R Z7723 u25 25) u89 89),Z2329,Z2329⟩,(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨⟨Z177,Z3644,Z177,Z177⟩,⟨(R (R Z904 u2 2) u17 17),Z5305,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1809,Z6434,Z1809,Z1809⟩,(R u122 (R u113 Z2553 113) 122)⟩,⟨⟨Z344,Z3880,Z344,Z344⟩,⟨(R Z1120 u21 21),Z5697,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨Z1958,Z6893,Z1958,Z1958⟩,Z2787⟩,⟨⟨Z519,Z4863,Z519,Z519⟩,⟨Z1360,Z5968,Z1360,Z1360⟩,⟨Z2136,(R (R Z7434 u25 25) u89 89),Z2136,Z2136⟩,Z3052⟩,⟨⟨(R Z665 u69 69),Z5105,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1601 96),Z6184,(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u48 Z2352 48),Z3359⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z3697,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5376,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1844,(R (R Z6518 u25 25) u89 89),Z1844,Z1844⟩,Z2628⟩,⟨⟨Z375,Z4348,Z375,Z375⟩,⟨Z1147,Z5759,Z1147,Z1147⟩,⟨Z1989,(R Z7015 u61 61),Z1989,Z1989⟩,Z2832⟩,⟨⟨Z554,Z4926,Z554,Z554⟩,⟨(R u32 Z1432 32),Z6030,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u41 Z2200 41),(R (R Z7517 u25 25) u89 89),(R u41 Z2200 41),(R u41 Z2200 41)⟩,(R (R Z3153 u117 117) u121 121)⟩,⟨⟨Z697,Z5152,Z697,Z697⟩,⟨(R u32 Z1642 32),(R (R Z6252 u25 25) u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u48 Z2402 48),Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3505,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z745,Z5225,Z745,Z745⟩,⟨Z1712,Z6318,Z1712,Z1712⟩,(R u48 Z2457 48)⟩,⟨⟨Z288,Z3816,Z288,Z288⟩,⟨Z1016,Z5507,Z1016,Z1016⟩,⟨Z1869,Z6606,Z1869,Z1869⟩,Z2676⟩,⟨⟨Z472,Z4745,Z472,Z472⟩,⟨(R u32 Z1203 32),Z5833,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2024,(R (R Z7204 u25 25) u89 89),Z2024,Z2024⟩,Z2888⟩,⟨⟨Z600,Z5030,Z600,Z600⟩,⟨(R u32 Z1521 32),Z6086,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2274 112),(R (R Z7697 u25 25) u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u123 Z3250 123)⟩⟩,⟨⟨⟨Z141,Z3616,Z141,Z141⟩,⟨Z775,Z5267,Z775,Z775⟩,⟨Z1762,Z6386,Z1762,Z1762⟩,(R u112 Z2483 112)⟩,⟨⟨Z309,Z3862,Z309,Z309⟩,⟨Z1039,Z5610,Z1039,Z1039⟩,⟨Z1936,(R (R Z6795 u25 25) u89 89),Z1936,Z1936⟩,Z2774⟩,⟨⟨Z502,Z4792,Z502,Z502⟩,⟨(R u96 Z1244 96),Z5879,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2065 112),(R (R Z7321 u25 25) u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u123 Z3031 123)⟩,⟨⟨(R u5 Z632 5),Z5069,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u96 Z1559 96),Z6138,(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2336,Z3322⟩⟩,⟨⟨⟨Z182,Z3651,Z182,Z182⟩,⟨Z920,Z5317,Z920,Z920⟩,⟨Z1814,(R (R Z6495 u25 25) u89 89),Z1814,Z1814⟩,(R u122 (R u113 Z2557 113) 122)⟩,⟨⟨(R Z348 u69 69),Z4028,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 Z1125 85),Z5707,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1963,Z6932,Z1963,Z1963⟩,Z2807⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4875,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u123 Z1395 123),(R (R Z5988 u25 25) u89 89),(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R Z2162 u58 58),(R (R Z7439 u25 25) u89 89),(R Z2162 u58 58),(R Z2162 u58 58)⟩,(R Z3077 u59 59)⟩,⟨⟨(R Z670 u69 69),Z5127,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1605 96),Z6202,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u48 Z2362 48),Z3394⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z3710,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨Z968,Z5386,Z968,Z968⟩,⟨Z1848,Z6534,Z1848,Z1848⟩,Z2648⟩,⟨⟨Z380,Z4512,Z380,Z380⟩,⟨Z1167,Z5770,Z1167,Z1167⟩,⟨Z1994,(R (R Z7071 u25 25) u89 89),Z1994,Z1994⟩,(R Z2836 u117 117)⟩,⟨⟨Z560,Z4932,Z560,Z560⟩,⟨(R u96 Z1446 96),Z6040,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2224,(R Z7545 u61 61),Z2224,Z2224⟩,Z3158⟩,⟨⟨Z707,Z5173,Z707,Z707⟩,⟨(R u96 Z1646 96),Z6264,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u48 Z2407 48),Z3455⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3463,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z721,Z5186,Z721,Z721⟩,⟨(R u96 Z1651 96),Z6278,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u112 Z2429 112)⟩,⟨⟨(R u5 Z250 5),Z3761,(R u5 Z250 5),(R u5 Z250 5)⟩,⟨(R Z986 u81 81),Z5413,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1856,Z6552,Z1856,Z1856⟩,Z2659⟩,⟨⟨Z391,Z4620,Z391,Z391⟩,⟨(R u85 Z1178 85),Z5787,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2006,(R (R Z7120 u25 25) u89 89),Z2006,Z2006⟩,Z2843⟩,⟨⟨Z565,Z4972,Z565,Z565⟩,⟨(R u96 Z1457 96),(R (R Z6058 u25 25) u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u123 Z2235 123),(R (R Z7582 u25 25) u89 89),(R u123 Z2235 123),(R u123 Z2235 123)⟩,(R Z3184 u58 58)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3527,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z761,Z5242,Z761,Z761⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6332,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R u112 Z2472 112)⟩,⟨⟨(R Z294 u69 69),Z3825,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1023,Z5547,Z1023,Z1023⟩,⟨(R u5 Z1886 5),Z6656,(R u5 Z1886 5),(R u5 Z1886 5)⟩,Z2734⟩,⟨⟨Z486,Z4759,Z486,Z486⟩,⟨(R u32 Z1216 32),Z5851,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2038 48),(R (R Z7240 u25 25) u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u122 Z2985 122)⟩,⟨⟨Z612,Z5058,Z612,Z612⟩,⟨(R u32 Z1532 32),Z6106,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2285 112),(R (R Z7706 u25 25) u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3264⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3632,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u48 (R u32 Z797 32) 48),Z5284,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6412,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R u113 Z2509 113)⟩,⟨⟨Z320,Z3873,Z320,Z320⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5658,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1950,(R (R Z6831 u25 25) u89 89),Z1950,Z1950⟩,Z2779⟩,⟨⟨Z507,Z4839,Z507,Z507⟩,⟨Z1347,Z5954,Z1347,Z1347⟩,⟨(R u112 Z2074 112),(R (R Z7348 u25 25) u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R u123 Z3043 123)⟩,⟨⟨Z647,Z5081,Z647,Z647⟩,⟨(R u32 Z1576 32),Z6156,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R Z2344 u105 105),Z3335⟩⟩,⟨⟨⟨Z187,Z3668,Z187,Z187⟩,⟨(R Z930 u81 81),Z5342,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1821,(R (R Z6502 u25 25) u89 89),Z1821,Z1821⟩,(R u113 Z2605 113)⟩,⟨⟨Z354,Z4164,Z354,Z354⟩,⟨(R u85 Z1130 85),Z5743,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1971,(R (R Z6982 u25 25) u89 89),Z1971,Z1971⟩,Z2818⟩,⟨⟨Z544,Z4904,Z544,Z544⟩,⟨(R Z1407 u89 89),Z6006,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2180,(R (R Z7490 u25 25) u89 89),Z2180,Z2180⟩,(R u123 Z3087 123)⟩,⟨⟨Z679,Z5141,Z679,Z679⟩,⟨(R u32 Z1627 32),Z6220,(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u112 Z2377 112),Z3420⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3491,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z737,Z5194,Z737,Z737⟩,⟨(R u96 Z1655 96),Z6298,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u112 Z2433 112)⟩,⟨⟨Z261,Z3793,Z261,Z261⟩,⟨Z993,Z5417,Z993,Z993⟩,⟨Z1860,Z6570,Z1860,Z1860⟩,Z2667⟩,⟨⟨Z405,Z4704,Z405,Z405⟩,⟨(R u85 Z1187 85),Z5811,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2015,(R (R (R Z7127 u25 25) u61 61) u89 89),Z2015,Z2015⟩,Z2865⟩,⟨⟨Z588,Z5001,Z588,Z588⟩,⟨Z1502,Z6064,Z1502,Z1502⟩,⟨(R u48 Z2254 48),(R Z7611 u61 61),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3208⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3534,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z766,Z5253,Z766,Z766⟩,⟨Z1753,(R (R Z6358 u25 25) u89 89),Z1753,Z1753⟩,(R u112 Z2476 112)⟩,⟨⟨(R Z298 u69 69),Z3830,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1029,Z5558,Z1029,Z1029⟩,⟨(R (R Z1920 u69 69) u117 117),Z6676,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,Z2754⟩,⟨⟨Z492,Z4773,Z492,Z492⟩,⟨(R u96 Z1229 96),Z5865,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2045 48),(R (R (R Z7247 u25 25) u61 61) u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u122 (R Z2993 u121 121) 122)⟩,⟨⟨Z618,Z5062,Z618,Z618⟩,⟨(R u96 Z1546 96),Z6118,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u41 Z2306 41),(R (R Z7718 u25 25) u89 89),(R u41 Z2306 41),(R u41 Z2306 41)⟩,(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨⟨Z174,Z3639,Z174,Z174⟩,⟨(R u112 (R u96 Z823 96) 112),Z5298,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1798,Z6428,Z1798,Z1798⟩,(R u122 (R u113 Z2550 113) 122)⟩,⟨⟨Z334,Z3877,Z334,Z334⟩,⟨Z1114,Z5681,Z1114,Z1114⟩,⟨Z1955,(R (R (R Z6838 u25 25) u61 61) u89 89),Z1955,Z1955⟩,(R Z2783 u117 117)⟩,⟨⟨Z511,Z4859,Z511,Z511⟩,⟨(R u122 Z1351 122),Z5962,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u57 (R u41 Z2089 41) 57),Z7407,(R u57 (R u41 Z2089 41) 57),(R u57 (R u41 Z2089 41) 57)⟩,(R u123 (R Z3048 u121 121) 123)⟩,⟨⟨Z656,Z5096,Z656,Z656⟩,⟨(R u32 Z1582 32),Z6178,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u48 Z2349 48),Z3351⟩⟩,⟨⟨⟨Z191,Z3677,Z191,Z191⟩,⟨(R Z934 u81 81),Z5373,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1834,(R (R Z6512 u25 25) u89 89),Z1834,Z1834⟩,(R u123 (R u113 Z2615 113) 123)⟩,⟨⟨Z360,Z4236,Z360,Z360⟩,⟨Z1138,Z5749,Z1138,Z1138⟩,⟨Z1975,(R (R Z6987 u25 25) u89 89),Z1975,Z1975⟩,Z2822⟩,⟨⟨Z548,Z4915,Z548,Z548⟩,⟨(R u32 Z1426 32),Z6016,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2189,(R (R Z7513 u25 25) u89 89),Z2189,Z2189⟩,Z3141⟩,⟨⟨Z693,Z5147,Z693,Z693⟩,⟨(R u32 Z1633 32),Z6242,(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u112 Z2387 112),Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3498,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z741,Z5203,Z741,Z741⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6310,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u112 Z2437 112)⟩,⟨⟨Z284,Z3800,Z284,Z284⟩,⟨Z1004,Z5480,Z1004,Z1004⟩,⟨Z1866,Z6584,Z1866,Z1866⟩,Z2673⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4734,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,⟨Z1191,Z5815,Z1191,Z1191⟩,⟨Z2019,(R Z7187 u61 61),Z2019,Z2019⟩,Z2876⟩,⟨⟨Z594,Z5019,Z594,Z594⟩,⟨(R u85 Z1512 85),Z6080,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u48 Z2261 48),(R (R Z7692 u25 25) u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R Z3235 u61 61)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z772,Z5264,Z772,Z772⟩,⟨Z1759,Z6378,Z1759,Z1759⟩,(R u112 Z2480 112)⟩,⟨⟨(R u5 Z303 5),Z3859,(R u5 Z303 5),(R u5 Z303 5)⟩,⟨Z1036,Z5586,Z1036,Z1036⟩,⟨Z1930,(R (R Z6753 u25 25) u89 89),Z1930,Z1930⟩,(R (R Z2759 u50 50) u53 53)⟩,⟨⟨Z499,Z4780,Z499,Z499⟩,⟨(R u96 Z1238 96),Z5871,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2058 112),Z7311,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u122 (R Z2997 u121 121) 122)⟩,⟨⟨(R u5 Z626 5),Z5066,(R u5 Z626 5),(R u5 Z626 5)⟩,⟨(R u96 Z1556 96),Z6132,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2330,(R (R (R Z7726 u25 25) u61 61) u89 89),Z2330,Z2330⟩,(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨⟨Z179,Z3645,Z179,Z179⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5306,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1810,Z6436,Z1810,Z1810⟩,(R u113 Z2554 113)⟩,⟨⟨Z345,Z3881,Z345,Z345⟩,⟨Z1121,Z5701,Z1121,Z1121⟩,⟨Z1959,(R Z6900 u61 61),Z1959,Z1959⟩,Z2795⟩,⟨⟨Z522,Z4866,Z522,Z522⟩,⟨Z1368,Z5970,Z1368,Z1368⟩,⟨(R u41 Z2138 41),(R (R Z7435 u25 25) u89 89),(R u41 Z2138 41),(R u41 Z2138 41)⟩,(R (R Z3073 u58 58) u59 59)⟩,⟨⟨(R Z666 u69 69),Z5110,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u96 Z1602 96),(R (R Z6190 u25 25) u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u48 Z2359 48),Z3361⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z3699,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5377,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1845,(R (R Z6520 u25 25) u89 89),Z1845,Z1845⟩,Z2645⟩,⟨⟨Z377,Z4352,Z377,Z377⟩,⟨Z1148,Z5760,Z1148,Z1148⟩,⟨Z1990,(R (R Z7042 u25 25) u89 89),Z1990,Z1990⟩,Z2833⟩,⟨⟨Z557,Z4927,Z557,Z557⟩,⟨(R u96 Z1440 96),Z6034,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u41 Z2202 41),(R (R Z7518 u25 25) u89 89),(R u41 Z2202 41),(R u41 Z2202 41)⟩,(R Z3154 u121 121)⟩,⟨⟨Z702,Z5156,Z702,Z702⟩,⟨(R u96 Z1643 96),Z6254,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u48 Z2403 48),Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3506,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z746,Z5228,Z746,Z746⟩,⟨Z1723,Z6320,Z1723,Z1723⟩,(R u48 Z2458 48)⟩,⟨⟨Z289,Z3817,Z289,Z289⟩,⟨Z1017,Z5508,Z1017,Z1017⟩,⟨Z1870,Z6608,Z1870,Z1870⟩,Z2677⟩,⟨⟨Z475,Z4750,Z475,Z475⟩,⟨(R u32 Z1209 32),Z5834,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2025,Z7211,Z2025,Z2025⟩,Z2890⟩,⟨⟨Z605,Z5053,Z605,Z605⟩,⟨(R u32 Z1522 32),Z6088,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2275 112),(R (R Z7699 u25 25) u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3252⟩⟩,⟨⟨⟨Z158,Z3617,Z158,Z158⟩,⟨Z777,Z5269,Z777,Z777⟩,⟨Z1763,(R Z6400 u61 61),Z1763,Z1763⟩,(R u112 Z2484 112)⟩,⟨⟨Z310,Z3863,Z310,Z310⟩,⟨Z1040,Z5621,Z1040,Z1040⟩,⟨Z1941,Z6800,Z1941,Z1941⟩,Z2775⟩,⟨⟨Z503,Z4793,Z503,Z503⟩,⟨(R u96 Z1245 96),Z5887,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2067 112),(R (R Z7343 u25 25) u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u123 Z3032 123)⟩,⟨⟨(R u5 Z633 5),Z5070,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u96 Z1560 96),Z6140,(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2337,Z3326⟩⟩,⟨⟨⟨Z183,Z3656,Z183,Z183⟩,⟨Z921,Z5330,Z921,Z921⟩,⟨Z1815,(R (R Z6496 u25 25) u89 89),Z1815,Z1815⟩,(R u113 Z2558 113)⟩,⟨⟨(R Z349 u69 69),Z4044,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1126 85),Z5712,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1966,(R (R Z6935 u25 25) u89 89),Z1966,Z1966⟩,(R (R Z2808 u51 51) u53 53)⟩,⟨⟨Z539,Z4900,Z539,Z539⟩,⟨(R u123 Z1396 123),Z5990,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨(R u122 Z2176 122),(R (R Z7440 u25 25) u89 89),(R u122 Z2176 122),(R u122 Z2176 122)⟩,(R Z3078 u58 58)⟩,⟨⟨Z671,Z5128,Z671,Z671⟩,⟨(R u96 Z1606 96),Z6212,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u48 Z2363 48),Z3395⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z3756,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨Z969,Z5388,Z969,Z969⟩,⟨Z1850,Z6536,Z1850,Z1850⟩,(R (R Z2649 u50 50) u51 51)⟩,⟨⟨Z382,Z4536,Z382,Z382⟩,⟨Z1168,Z5778,Z1168,Z1168⟩,⟨Z1996,(R (R Z7084 u25 25) u89 89),Z1996,Z1996⟩,(R Z2837 u117 117)⟩,⟨⟨Z561,Z4942,Z561,Z561⟩,⟨(R u96 Z1450 96),Z6042,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u123 Z2225 123),(R Z7560 u61 61),(R u123 Z2225 123),(R u123 Z2225 123)⟩,(R (R Z3179 u58 58) u61 61)⟩,⟨⟨Z714,Z5177,Z714,Z714⟩,⟨(R u96 Z1647 96),Z6270,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u48 Z2408 48),Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3465,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z723,Z5189,Z723,Z723⟩,⟨(R u96 Z1652 96),Z6280,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u112 Z2430 112)⟩,⟨⟨(R u5 Z251 5),Z3762,(R u5 Z251 5),(R u5 Z251 5)⟩,⟨(R Z988 u81 81),Z5414,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1857,Z6554,Z1857,Z1857⟩,Z2661⟩,⟨⟨Z392,Z4644,Z392,Z392⟩,⟨Z1181,Z5788,Z1181,Z1181⟩,⟨Z2007,(R (R Z7122 u25 25) u89 89),Z2007,Z2007⟩,Z2847⟩,⟨⟨Z567,Z4981,Z567,Z567⟩,⟨(R u96 Z1458 96),(R (R Z6059 u25 25) u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2237 u105 105),(R (R Z7583 u25 25) u89 89),(R Z2237 u105 105),(R Z2237 u105 105)⟩,(R u122 Z3189 122)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3528,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z762,Z5247,Z762,Z762⟩,⟨Z1749,Z6334,Z1749,Z1749⟩,(R u112 Z2473 112)⟩,⟨⟨(R Z295 u69 69),Z3827,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1025,Z5548,Z1025,Z1025⟩,⟨(R (R Z1892 u33 33) u53 53),Z6660,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,Z2748⟩,⟨⟨Z488,Z4763,Z488,Z488⟩,⟨(R u32 Z1218 32),Z5852,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2039 48),(R (R Z7242 u25 25) u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u122 Z2988 122)⟩,⟨⟨Z614,Z5059,Z614,Z614⟩,⟨(R u32 Z1533 32),Z6108,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2286 112),(R (R Z7707 u25 25) u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3633,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u112 (R u96 Z813 96) 112),Z5286,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6414,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R u113 Z2513 113)⟩,⟨⟨Z331,Z3874,Z331,Z331⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5666,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1951,(R (R Z6833 u25 25) u89 89),Z1951,Z1951⟩,Z2780⟩,⟨⟨Z508,Z4843,Z508,Z508⟩,⟨(R u122 Z1348 122),Z5956,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u112 Z2076 112),(R (R Z7349 u25 25) u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,(R u123 Z3044 123)⟩,⟨⟨Z650,Z5083,Z650,Z650⟩,⟨(R u32 Z1578 32),(R Z6166 u61 61),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R Z2346 u105 105),Z3337⟩⟩,⟨⟨⟨Z188,Z3670,Z188,Z188⟩,⟨(R Z931 u81 81),Z5353,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1822,(R (R Z6503 u25 25) u89 89),Z1822,Z1822⟩,(R u123 (R u113 Z2612 113) 123)⟩,⟨⟨Z356,Z4168,Z356,Z356⟩,⟨(R u85 Z1131 85),Z5744,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1972,(R (R Z6983 u25 25) u89 89),Z1972,Z1972⟩,Z2819⟩,⟨⟨Z545,Z4906,Z545,Z545⟩,⟨(R u32 Z1419 32),Z6008,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u122 Z2181 122),Z7492,(R u122 Z2181 122),(R u122 Z2181 122)⟩,(R u123 Z3088 123)⟩,⟨⟨Z680,Z5143,Z680,Z680⟩,⟨(R u32 Z1628 32),(R Z6230 u61 61),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u112 Z2378 112),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3493,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z738,Z5197,Z738,Z738⟩,⟨(R u96 Z1656 96),Z6300,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u112 Z2434 112)⟩,⟨⟨Z262,Z3794,Z262,Z262⟩,⟨Z996,Z5453,Z996,Z996⟩,⟨Z1863,Z6578,Z1863,Z1863⟩,Z2670⟩,⟨⟨(R u65 Z434 65),Z4720,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 Z1188 85),Z5812,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2016,(R Z7151 u61 61),Z2016,Z2016⟩,Z2866⟩,⟨⟨Z590,Z5007,Z590,Z590⟩,⟨(R u85 Z1506 85),Z6066,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2255 48),(R (R Z7688 u25 25) u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3536,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z767,Z5257,Z767,Z767⟩,⟨Z1755,(R (R Z6360 u25 25) u89 89),Z1755,Z1755⟩,(R u112 Z2477 112)⟩,⟨⟨Z299,Z3831,Z299,Z299⟩,⟨Z1030,Z5581,Z1030,Z1030⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6686 u61 61),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R (R Z2755 u50 50) u53 53)⟩,⟨⟨Z495,Z4774,Z495,Z495⟩,⟨(R u96 Z1232 96),Z5868,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2047 48),(R (R Z7296 u25 25) u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u122 (R Z2994 u121 121) 122)⟩,⟨⟨(R u5 Z620 5),Z5063,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u96 Z1547 96),(R (R Z6126 u25 25) u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u41 Z2308 41),(R (R Z7719 u25 25) u89 89),(R u41 Z2308 41),(R u41 Z2308 41)⟩,(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨⟨Z175,Z3641,Z175,Z175⟩,⟨Z883,Z5303,Z883,Z883⟩,⟨Z1800,Z6430,Z1800,Z1800⟩,(R u113 Z2551 113)⟩,⟨⟨Z336,Z3878,Z336,Z336⟩,⟨(R Z1116 u21 21),Z5686,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1956,Z6886,Z1956,Z1956⟩,(R Z2784 u117 117)⟩,⟨⟨Z512,Z4861,Z512,Z512⟩,⟨(R u122 Z1353 122),Z5964,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u57 (R u41 Z2095 41) 57),(R (R Z7412 u25 25) u89 89),(R u57 (R u41 Z2095 41) 57),(R u57 (R u41 Z2095 41) 57)⟩,(R u123 (R Z3049 u121 121) 123)⟩,⟨⟨Z657,Z5097,Z657,Z657⟩,⟨(R u96 Z1599 96),Z6180,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u48 Z2350 48),Z3352⟩⟩,⟨⟨⟨Z192,Z3679,Z192,Z192⟩,⟨Z936,Z5374,Z936,Z936⟩,⟨Z1839,(R (R Z6514 u25 25) u89 89),Z1839,Z1839⟩,(R u123 (R u113 Z2616 113) 123)⟩,⟨⟨Z366,Z4296,Z366,Z366⟩,⟨Z1139,Z5752,Z1139,Z1139⟩,⟨Z1976,(R (R Z6988 u25 25) u89 89),Z1976,Z1976⟩,Z2823⟩,⟨⟨Z550,Z4916,Z550,Z550⟩,⟨(R u32 Z1430 32),(R Z6026 u61 61),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u41 Z2191 41),(R (R Z7514 u25 25) u89 89),(R u41 Z2191 41),(R u41 Z2191 41)⟩,Z3147⟩,⟨⟨Z694,Z5148,Z694,Z694⟩,⟨(R u32 Z1636 32),Z6244,(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u112 Z2388 112),Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3500,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z742,Z5211,Z742,Z742⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6312,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2453⟩,⟨⟨Z285,Z3811,Z285,Z285⟩,⟨Z1005,Z5493,Z1005,Z1005⟩,⟨Z1867,Z6586,Z1867,Z1867⟩,Z2674⟩,⟨⟨Z459,Z4739,Z459,Z459⟩,⟨Z1192,Z5816,Z1192,Z1192⟩,⟨Z2021,(R (R Z7191 u25 25) u89 89),Z2021,Z2021⟩,Z2879⟩,⟨⟨Z595,Z5020,Z595,Z595⟩,⟨(R Z1515 u89 89),Z6082,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2269 112),(R (R Z7693 u25 25) u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u123 Z3248 123)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z773,Z5265,Z773,Z773⟩,⟨Z1760,Z6380,Z1760,Z1760⟩,(R u112 Z2481 112)⟩,⟨⟨(R u5 Z304 5),Z3860,(R u5 Z304 5),(R u5 Z304 5)⟩,⟨Z1037,Z5597,Z1037,Z1037⟩,⟨Z1931,(R (R Z6768 u25 25) u89 89),Z1931,Z1931⟩,Z2771⟩,⟨⟨Z500,Z4785,Z500,Z500⟩,⟨(R u96 Z1241 96),Z5872,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2061 112),Z7312,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u122 Z2998 122)⟩,⟨⟨(R u5 Z627 5),Z5067,(R u5 Z627 5),(R u5 Z627 5)⟩,⟨(R u96 Z1557 96),Z6134,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2331,(R (R (R Z7729 u25 25) u61 61) u89 89),Z2331,Z2331⟩,Z3318⟩⟩,⟨⟨⟨Z180,Z3647,Z180,Z180⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5309,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1812,(R (R Z6493 u25 25) u89 89),Z1812,Z1812⟩,(R u113 Z2555 113)⟩,⟨⟨Z346,Z3882,Z346,Z346⟩,⟨(R u85 Z1122 85),Z5704,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1960,(R (R Z6906 u25 25) u89 89),Z1960,Z1960⟩,Z2796⟩,⟨⟨Z531,Z4867,Z531,Z531⟩,⟨Z1377,Z5974,Z1377,Z1377⟩,⟨(R u41 Z2141 41),(R (R Z7436 u25 25) u89 89),(R u41 Z2141 41),(R u41 Z2141 41)⟩,(R (R Z3074 u58 58) u59 59)⟩,⟨⟨(R Z668 u69 69),Z5116,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1603 96),Z6194,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u48 Z2360 48),Z3392⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z3703,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5378,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1846,(R (R (R Z6530 u25 25) u61 61) u89 89),Z1846,Z1846⟩,Z2646⟩,⟨⟨Z378,Z4364,Z378,Z378⟩,⟨Z1155,Z5764,Z1155,Z1155⟩,⟨Z1991,Z7054,Z1991,Z1991⟩,(R Z2834 u117 117)⟩,⟨⟨Z558,Z4929,Z558,Z558⟩,⟨(R u96 Z1444 96),Z6036,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u41 Z2204 41),(R (R (R Z7521 u25 25) u61 61) u89 89),(R u41 Z2204 41),(R u41 Z2204 41)⟩,(R (R Z3156 u117 117) u121 121)⟩,⟨⟨Z705,Z5160,Z705,Z705⟩,⟨(R u96 Z1644 96),Z6260,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u48 Z2404 48),Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3509,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z747,Z5230,Z747,Z747⟩,⟨(R (R Z1734 u2 2) u33 33),Z6326,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,(R u48 Z2461 48)⟩,⟨⟨Z290,Z3820,Z290,Z290⟩,⟨Z1018,Z5511,Z1018,Z1018⟩,⟨Z1871,Z6614,Z1871,Z1871⟩,Z2678⟩,⟨⟨Z478,Z4751,Z478,Z478⟩,⟨(R u32 Z1210 32),Z5835,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2027,(R (R Z7216 u25 25) u89 89),Z2027,Z2027⟩,Z2891⟩,⟨⟨Z606,Z5055,Z606,Z606⟩,⟨(R u32 Z1523 32),(R Z6098 u61 61),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2279 112),(R (R Z7700 u25 25) u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u123 Z3255 123)⟩⟩,⟨⟨⟨Z159,Z3618,Z159,Z159⟩,⟨(R u48 (R u32 Z787 32) 48),Z5271,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1765,(R (R Z6406 u25 25) u89 89),Z1765,Z1765⟩,(R u112 Z2485 112)⟩,⟨⟨(R u5 Z314 5),Z3864,(R u5 Z314 5),(R u5 Z314 5)⟩,⟨Z1041,Z5624,Z1041,Z1041⟩,⟨Z1943,(R (R Z6807 u25 25) u89 89),Z1943,Z1943⟩,Z2776⟩,⟨⟨Z504,Z4812,Z504,Z504⟩,⟨(R u96 Z1247 96),Z5891,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2070 112),(R (R Z7344 u25 25) u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u123 Z3034 123)⟩,⟨⟨Z634,Z5071,Z634,Z634⟩,⟨(R u32 Z1573 32),Z6146,(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2341,Z3328⟩⟩,⟨⟨⟨Z184,Z3658,Z184,Z184⟩,⟨Z922,Z5333,Z922,Z922⟩,⟨Z1817,(R (R Z6498 u25 25) u89 89),Z1817,Z1817⟩,(R u113 Z2602 113)⟩,⟨⟨(R Z350 u69 69),Z4104,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 Z1127 85),Z5720,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1968,(R (R Z6948 u25 25) u89 89),Z1968,Z1968⟩,(R (R Z2809 u51 51) u53 53)⟩,⟨⟨Z541,Z4901,Z541,Z541⟩,⟨(R u123 Z1404 123),Z5992,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨Z2177,(R (R (R Z7443 u25 25) u61 61) u89 89),Z2177,Z2177⟩,(R u123 (R u122 Z3080 122) 123)⟩,⟨⟨Z676,Z5132,Z676,Z676⟩,⟨(R u96 Z1607 96),Z6214,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u48 Z2364 48),Z3397⟩⟩,⟨⟨⟨(R (R u5 Z218 5) u21 21),Z3758,(R (R u5 Z218 5) u21 21),(R (R u5 Z218 5) u21 21)⟩,⟨Z972,Z5389,Z972,Z972⟩,⟨Z1852,Z6538,Z1852,Z1852⟩,(R (R Z2650 u50 50) u51 51)⟩,⟨⟨Z383,Z4572,Z383,Z383⟩,⟨(R Z1170 u21 21),Z5784,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1997,(R (R Z7096 u25 25) u89 89),Z1997,Z1997⟩,(R Z2839 u117 117)⟩,⟨⟨Z562,Z4945,Z562,Z562⟩,⟨(R u96 Z1451 96),Z6050,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u123 Z2232 123),(R (R Z7578 u25 25) u89 89),(R u123 Z2232 123),(R u123 Z2232 123)⟩,(R (R Z3180 u58 58) u61 61)⟩,⟨⟨Z715,Z5183,Z715,Z715⟩,⟨(R u96 Z1648 96),Z6272,(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u48 Z2410 48),Z3458⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32334 ok32334)
