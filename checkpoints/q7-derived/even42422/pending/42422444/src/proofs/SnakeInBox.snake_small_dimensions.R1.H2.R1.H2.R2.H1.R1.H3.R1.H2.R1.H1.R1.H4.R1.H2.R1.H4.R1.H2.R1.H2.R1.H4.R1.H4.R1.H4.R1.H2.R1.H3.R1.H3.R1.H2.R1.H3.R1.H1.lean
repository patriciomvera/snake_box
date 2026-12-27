import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s36730 : Store4 := (node (node (node (node (node (node (lf 22541666230281) (lf 9371900831738748370960) (lf 22541666230281) (lf 22541666230281)) (node (lf 134152768102578) (lf 9371873823335123632168) (lf 134152768102578) (lf 134152768102578)) (node (lf 6040485971) (lf 135250735710228) (lf 6040485971) (lf 6040485971)) (node (lf 69277286588470) (lf 1998868) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 963870386419859607) (lf 9150548914451132366872) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 67623924949035) (lf 8855274924974350483510) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564384921) (lf 15972810785) (lf 14564384921) (lf 14564384921)) (node (lf 69827243729007) (lf 135251071254566) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 7010483411371519295630) (lf 8855337961075482624028) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819226783) (lf 9372062992111659581512) (lf 12819226783) (lf 12819226783)) (node (lf 6376054863) (lf 945864784204152902) (lf 6376054863) (lf 6376054863)) (node (lf 3424597) (lf 1108019660161204266) (lf 3424597) (lf 3424597))) (node (node (lf 25841409253391) (lf 8043618172535514284062) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132458688525) (lf 17247141900) (lf 51132458688525) (lf 51132458688525)) (node (lf 1135039063399170220) (lf 1933320) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 8855139796094808195088))) (node (node (node (lf 1171471) (lf 6198817661073102192664) (lf 1171471) (lf 1171471)) (node (lf 101717107957911) (lf 9372080988917983051816) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704738771155) (lf 1157555956185153558) (lf 134704738771155) (lf 134704738771155)) (node (lf 135805189939383) (lf 15838920726) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1269787) (lf 7895918118056491204636) (lf 1269787) (lf 1269787)) (node (lf 138001528610971) (lf 9150566945342316298294) (lf 138001528610971) (lf 138001528610971)) (node (lf 104576584825608357357961242) (lf 891803996489564198) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056893) (lf 16376021042) (lf 1056893) (lf 1056893))) (node (node (lf 29689901285415) (lf 9371927859933582409756) (lf 29689901285415) (lf 29689901285415)) (node (lf 1515681) (lf 9372081009808703979598) (lf 1515681) (lf 1515681)) (node (lf 778329) (lf 1157555959674814538) (lf 778329) (lf 778329)) (lf 3482023)) (node (node (lf 131403384971407) (lf 8043735266125826129950) (lf 131403384971407) (lf 131403384971407)) (node (lf 43435743043599) (lf 130852689133580) (lf 43435743043599) (lf 43435743043599)) (node (lf 140203773452495) (lf 11140382732) (lf 140203773452495) (lf 140203773452495)) (lf 6420223621556246741008))) (node (node (node (lf 1187857) (lf 8855193843688383250456) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925158) (lf 9371765740242601426990) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215052822) (lf 1157536165243994138) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69827377979451) (lf 108861986488346) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1286173) (lf 7600833263271384809500) (lf 1286173) (lf 1286173)) (node (lf 4094074909) (lf 9371873833230728282170) (lf 4094074909) (lf 4094074909)) (node (lf 138003407790235) (lf 801734202965245994) (lf 138003407790235) (lf 138003407790235)) (node (lf 3375385) (lf 15839412306) (lf 3375385) (lf 3375385))) (node (node (lf 2751782921) (lf 6862963501421172195358) (lf 2751782921) (lf 2751782921)) (node (lf 5772001351) (lf 9372063002007264231514) (lf 5772001351) (lf 5772001351)) (node (lf 2105561) (lf 1157562557281550418) (lf 2105561) (lf 2105561)) (lf 3408255)) (node (node (lf 7583703081) (lf 9150368779262130241576) (lf 7583703081) (lf 7583703081)) (node (lf 131405532717199) (lf 891801246435426318) (lf 131405532717199) (lf 131405532717199)) (node (lf 1153054011731837104) (lf 7748308128972945932302) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 9371720687753653223440))) (node (node (node (lf 28589181566997) (lf 8855256894083166552088) (lf 28589181566997) (lf 28589181566997)) (node (lf 12416622761) (lf 9298086850338686091310) (lf 12416622761) (lf 12416622761)) (node (lf 8191327264458147414166) (lf 11409563690) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1144052310303523002) (lf 7748524308352129875994) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 52228882915351) (lf 9150404801462079504412) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228341807) (lf 9298086864632337252424) (lf 4228341807) (lf 4228341807)) (node (lf 8389369885) (lf 891810593559330866) (lf 8389369885) (lf 8389369885)) (node (lf 3359031) (lf 1062942981688213542) (lf 3359031) (lf 3359031))) (node (node (lf 12483657899) (lf 8043591150937750011934) (lf 12483657899) (lf 12483657899)) (node (lf 118761216090310) (lf 88521021014024) (lf 118761216090310) (lf 118761216090310)) (node (lf 925737) (lf 141304023384186) (lf 925737) (lf 925737)) (lf 8855121781696298680336)) (node (node (lf 3892740147) (lf 8855274917277769089064) (lf 3892740147) (lf 3892740147)) (node (lf 7583965201) (lf 88521021014036) (lf 7583965201) (lf 7583965201)) (node (lf 139104664576181) (lf 137448483930126) (lf 139104664576181) (lf 139104664576181)) (lf 8043618164838932889616)))) (node (node (node (node (lf 21991843299337) (lf 5829873772398985314328) (lf 21991843299337) (lf 21991843299337)) (node (lf 31339772796967) (lf 8043744278822639026216) (lf 31339772796967) (lf 31339772796967)) (node (lf 1089990970954121427) (lf 10805755926) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 140204444672231) (lf 909820588183601172) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 13745439023113) (lf 9298239960631389061144) (lf 13745439023113) (lf 13745439023113)) (node (lf 94905178124558541550665754) (lf 9150485880549023481910) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885001) (lf 1999009) (lf 16711885001) (lf 16711885001)) (node (lf 140204578889967) (lf 111062083518506) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 8191210140627843072142) (lf 7896134290838605381660) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 516145) (lf 8043744299713359953998) (lf 516145) (lf 516145)) (node (lf 6375989279) (lf 1071965573770756166) (lf 6375989279) (lf 6375989279)) (node (lf 3424599) (lf 9224281872839343685702) (lf 3424599) (lf 3424599))) (node (node (lf 61026049777679) (lf 9371783745845017919518) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323595) (lf 2105356) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129856700463) (lf 16778215432) (lf 62129856700463) (lf 62129856700463)) (lf 6198817656675055681552))) (node (node (node (lf 43433863667727) (lf 7379409281792660979736) (lf 43433863667727) (lf 43433863667727)) (node (lf 135802102669463) (lf 9297996777246626889772) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443449557) (lf 1157562553255018518) (lf 16443449557) (lf 16443449557)) (node (lf 9150697582724241866934) (lf 137449020801046) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 50031738740763) (lf 9297870667660967264284) (lf 50031738740763) (lf 50031738740763)) (node (lf 138001260044443) (lf 9298239977124063477814) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003542139083) (lf 945847192018108454) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105597) (lf 115462009143366) (lf 2105597) (lf 2105597))) (node (node (lf 100617059377319) (lf 6346436652957855711262) (lf 100617059377319) (lf 100617059377319)) (node (lf 2105505) (lf 9298239993616737894484) (lf 2105505) (lf 2105505)) (node (lf 729121) (lf 1157560357721391178) (lf 729121) (lf 729121)) (lf 3449251)) (node (node (lf 7010555477762724118670) (lf 9371909846634584522782) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364644900102929465414) (lf 725162012908371982) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144046262788341966) (lf 13556596748) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 7600815242275805528080))) (node (node (node (lf 82209907429036952849072140) (lf 8043555118842196099096) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 9076653868811560468630) (lf 9150422825756193669166) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415303) (lf 141303083122714) (lf 135804250415303) (lf 135804250415303)) (node (lf 68177976049722) (lf 130852219371546) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 33537051025421) (lf 9371720694350722990108) (lf 33537051025421) (lf 33537051025421)) (node (lf 8389107741) (lf 9150548933142830039098) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956933029609626) (lf 909820594022334506) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3490073) (lf 137453047332946) (lf 3490073) (lf 3490073))) (node (node (lf 12349415590) (lf 8043555122140730982430) (lf 12349415590) (lf 12349415590)) (node (lf 127008023109831) (lf 9372081032898448162936) (lf 127008023109831) (lf 127008023109831)) (node (lf 9445732885817342951584) (lf 135255769227382) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 5829855753602429288464)) (node (node (lf 11879702673) (lf 6863008542915004121128) (lf 11879702673) (lf 11879702673)) (node (lf 8781650092566125297862) (lf 945844441963970574) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577896691) (lf 7453178238191565750286) (lf 16577896691) (lf 16577896691)) (lf 7600842263873569800208))) (node (node (node (lf 1237015) (lf 7379535382582227583000) (lf 1237015) (lf 1237015)) (node (lf 16711622825) (lf 9150548926545760272430) (lf 16711622825) (lf 16711622825)) (node (lf 9076798001593970114710) (lf 11946434610) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020102025499227422780) (lf 1071986464021921818) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 34636696838159) (lf 7600896313666168111132) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228309023) (lf 9298113886230101524552) (lf 4228309023) (lf 4228309023)) (node (lf 14832853149) (lf 945853789087875122) (lf 14832853149) (lf 14832853149)) (node (lf 3408193) (lf 7305712385186817523750) (lf 3408193) (lf 3408193))) (node (node (lf 11068316686594672508940) (lf 7822239229252087496734) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 49483258363979) (lf 97867339808776) (lf 49483258363979) (lf 49483258363979)) (node (lf 8121098313) (lf 9529573384) (lf 8121098313) (lf 8121098313)) (lf 6198808649475800924176)) (node (node (lf 133603213631667) (lf 7896107275837910876200) (lf 133603213631667) (lf 133603213631667)) (node (lf 14027448465) (lf 2105364) (lf 14027448465) (lf 14027448465)) (node (lf 139104664330421) (lf 909809593067159572) (lf 139104664330421) (lf 139104664330421)) (lf 9150485859658302554128)))) (node (node (node (node (lf 24740957921293) (lf 6715317487938654404632) (lf 24740957921293) (lf 24740957921293)) (node (lf 30239992635415) (lf 9371909852132142661672) (lf 30239992635415) (lf 30239992635415)) (node (lf 133055538446547) (lf 1157522970835828758) (lf 133055538446547) (lf 133055538446547)) (node (lf 136905775440055) (lf 84672461881366) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 48929945329673) (lf 6420178592157042720796) (lf 48929945329673) (lf 48929945329673)) (node (lf 103916399583387) (lf 7896161326730020814902) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398278219) (lf 16509837430) (lf 51133398278219) (lf 51133398278219)) (node (lf 140204578824383) (lf 16375955498) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 270361) (lf 8043735265026314502172) (lf 270361) (lf 270361)) (node (lf 1564849) (lf 9371909873022863589454) (lf 1564849) (lf 1564849)) (node (lf 17114587355) (lf 1107994370789785670) (lf 17114587355) (lf 17114587355)) (lf 3408225)) (node (node (lf 97318524510351) (lf 7600977379558972555294) (lf 97318524510351) (lf 97318524510351)) (node (lf 15906513101) (lf 141298653020172) (lf 15906513101) (lf 15906513101)) (node (lf 61580100878382) (lf 909820588183601160) (lf 61580100878382) (lf 61580100878382)) (lf 6862900443329807499280))) (node (node (node (lf 42884040736783) (lf 7895918115857467949080) (lf 42884040736783) (lf 42884040736783)) (node (lf 100617327796375) (lf 9298122878036193493036) (lf 100617327796375) (lf 100617327796375)) (node (lf 65427317907539) (lf 1157516374034399258) (lf 65427317907539) (lf 65427317907539)) (node (lf 13872528070710259286072) (lf 7748398205363540017174) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 49481915809819) (lf 7600815248872875294748) (lf 49481915809819) (lf 49481915809819)) (node (lf 9224227824150619963546) (lf 8855337977568157040698) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138003676356819) (lf 1071947981584711718) (lf 138003676356819) (lf 138003676356819)) (node (lf 3449251) (lf 135253218738246) (lf 3449251) (lf 3449251))) (node (node (lf 100067236446375) (lf 7600815249972386922526) (lf 100067236446375) (lf 100067236446375)) (node (lf 1745097) (lf 9298140915524447191126) (lf 1745097) (lf 1745097)) (node (lf 1827025) (lf 141303083581522) (lf 1827025) (lf 1827025)) (lf 3391869)) (node (node (lf 8781505959783715618958) (lf 9371927861033094037534) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912858300559) (lf 10805690382) (lf 114912858300559) (lf 114912858300559)) (node (lf 1144045712428351662) (lf 1998860) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 9297915697060171284496))) (node (node (node (lf 114359947894926) (lf 7600842268271616311320) (lf 114359947894926) (lf 114359947894926)) (node (lf 3825639449) (lf 8855337970971087274030) (lf 3825639449) (lf 3825639449)) (node (lf 122609976631447) (lf 141303619993626) (lf 122609976631447) (lf 122609976631447)) (node (lf 139105067032763) (lf 6272640667264605274138) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 85837127663781805736280076) (lf 7600842270470639566876) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091067) (lf 9150566947541339553850) (lf 16980091067) (lf 16980091067)) (node (lf 6241869901) (lf 141303083253802) (lf 6241869901) (lf 6241869901)) (node (lf 3522845) (lf 16779149434) (lf 3522845) (lf 3522845))) (node (node (lf 32438747504683) (lf 7379481342685233922078) (lf 32438747504683) (lf 32438747504683)) (node (lf 126458200129735) (lf 1319041) (lf 126458200129735) (lf 126458200129735)) (node (lf 16040911047) (lf 141303620681838) (lf 16040911047) (lf 16040911047)) (lf 6715299469142098378768)) (node (node (lf 16174686381) (lf 8043600163634562908200) (lf 16174686381) (lf 16174686381)) (node (lf 8781650092566125265038) (lf 1157555955648282638) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846348531) (lf 97866064740366) (lf 16846348531) (lf 16846348531)) (lf 8855220860888101011472))) (node (node (node (lf 47832447049751) (lf 9298059816646293913624) (lf 47832447049751) (lf 47832447049751)) (node (lf 33539064487979) (lf 9298140893534214635566) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973401625) (lf 13288611910) (lf 5973401625) (lf 5973401625)) (node (lf 139105067180221) (lf 93469628776486) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 86441664369572614550765582) (lf 8855274910680699322396) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8523341855) (lf 9298122893429356281928) (lf 8523341855) (lf 8523341855)) (node (lf 16980353229) (lf 1157555958064201778) (lf 16980353229) (lf 16980353229)) (node (lf 3522881) (lf 1062958374851231782) (lf 3522881) (lf 3522881))) (node (node (lf 103365905588394) (lf 9150404802561591132190) (lf 103365905588394) (lf 103365905588394)) (node (lf 120410416455883) (lf 130852689133576) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104396091597) (lf 10066509832) (lf 139104396091597) (lf 139104396091597)) (lf 6715317483540607893520)) (node (node (lf 133053390700723) (lf 9298059825442386935848) (lf 133053390700723) (lf 133053390700723)) (node (lf 16174948553) (lf 141298653020180) (lf 16174948553) (lf 16174948553)) (node (lf 1135041812513849524) (lf 11140382740) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 9371864802941729341456)))) (node (node (node (node (lf 24191134990349) (lf 7895909108658213191704) (lf 24191134990349) (lf 24191134990349)) (node (lf 65424633159703) (lf 9298239969427482083368) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544200349672429731860) (lf 945844442500841494) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 135805995245751) (lf 97866601611286) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 119309428007063) (lf 7379409283991684235292) (lf 119309428007063) (lf 119309428007063)) (node (lf 105015911276699) (lf 9150548930943806783542) (lf 105015911276699) (lf 105015911276699)) (node (lf 67626072694859) (lf 765703206922960934) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445881521099197104318) (lf 111062620389426) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1319065) (lf 9371909845535072895004) (lf 1319065) (lf 1319065)) (node (lf 1548465) (lf 9150666037728258162766) (lf 1548465) (lf 1548465)) (node (lf 14967038111) (lf 945866983227408458) (lf 14967038111) (lf 14967038111)) (lf 3514795)) (node (node (lf 105015105904807) (lf 8043708244528061857822) (lf 105015105904807) (lf 105015105904807)) (node (lf 44535523139655) (lf 115459526115340) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507192058031) (lf 9529573388) (lf 132507192058031) (lf 132507192058031)) (lf 7822131135164449013776))) (node (node (node (lf 113260302041231) (lf 9371657641756916432920) (lf 113260302041231) (lf 113260302041231)) (node (lf 135802505322663) (lf 7822239238048180518958) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232641372183) (lf 1157522971104264218) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153058410315055288) (lf 1099009161029337110) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 119857371906203) (lf 9297915703657241051164) (lf 119857371906203) (lf 119857371906203)) (node (lf 4094124077) (lf 8043708259921224646714) (lf 4094124077) (lf 4094124077)) (node (lf 138003676356763) (lf 1107976778603741222) (lf 138003676356763) (lf 138003676356763)) (node (lf 3440913) (lf 130855440597066) (lf 3440913) (lf 3440913))) (node (node (lf 126456052433063) (lf 8855193846986918133790) (lf 126456052433063) (lf 126456052433063)) (node (lf 47834058006599) (lf 9372081014206750490710) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810641) (lf 141303620452434) (lf 1810641) (lf 1810641)) (lf 3506557)) (node (node (lf 3288719377) (lf 7822203205952626606120) (lf 3288719377) (lf 3288719377)) (node (lf 122609439695047) (lf 1157516373229092878) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507192107185) (lf 891790796242714638) (lf 132507192107185) (lf 132507192107185)) (lf 7527046280379342618640))) (node (node (node (lf 29139004497941) (lf 7379517368183718068248) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639157) (lf 7896134300734210031662) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068487) (lf 1157562553523453978) (lf 135804653068487) (lf 135804653068487)) (node (lf 1144052860663513306) (lf 1098969578878582810) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 120958896832669) (lf 8043591149838238384156) (lf 120958896832669) (lf 120958896832669)) (node (lf 12684992669) (lf 9298239979323086733370) (lf 12684992669) (lf 12684992669)) (node (lf 8389369941) (lf 141303620124714) (lf 8389369941) (lf 8389369941)) (node (lf 3457325) (lf 16510779510) (lf 3457325) (lf 3457325))) (node (node (lf 102816082665643) (lf 8043564129339985739806) (lf 102816082665643) (lf 102816082665643)) (node (lf 4899528713) (lf 17247076360) (lf 4899528713) (lf 4899528713)) (node (lf 15503777959) (lf 1157562559160598638) (lf 15503777959) (lf 15503777959)) (lf 7600743184681767469072)) (node (node (lf 8855234388183685070992) (lf 7600896320263237877800) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436465169) (lf 1157560353694859278) (lf 5436465169) (lf 5436465169)) (node (lf 16846315699) (lf 15838855182) (lf 16846315699) (lf 16846315699)) (lf 7822239221555506102288))) (node (node (node (lf 47282624118807) (lf 7896161310237346398232) (lf 47282624118807) (lf 47282624118807)) (node (lf 67624193450035) (lf 8043618184630142189620) (lf 67624193450035) (lf 67624193450035)) (node (lf 8120901657) (lf 14093533217) (lf 8120901657) (lf 8120901657)) (node (lf 9445872513900345000124) (lf 115459861659686) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 105014032031887) (lf 7527172387765978988572) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325179) (lf 9371927884122838220872) (lf 17114325179) (lf 17114325179)) (node (lf 6376087639) (lf 1157560356110778418) (lf 6376087639) (lf 6376087639)) (node (lf 3359055) (lf 1108015261846257702) (lf 3359055) (lf 3359055))) (node (node (lf 129754989985965) (lf 7527109338470707314718) (lf 129754989985965) (lf 129754989985965)) (node (lf 14631403723) (lf 141303753916424) (lf 14631403723) (lf 14631403723)) (node (lf 138554573168844) (lf 11945787400) (lf 138554573168844) (lf 138554573168844)) (lf 7600761199080276983824)) (node (node (lf 134702591025331) (lf 8043708250025619996712) (lf 134702591025331) (lf 134702591025331)) (node (lf 1728595) (lf 115459526115348) (lf 1728595) (lf 1728595)) (node (lf 69827109511223) (lf 13556596756) (lf 69827109511223) (lf 69827109511223)) (lf 9371873810140984098832))))) (node (node (node (node (node (lf 40133852274697) (lf 9298122862643030704144) (lf 40133852274697) (lf 40133852274697)) (node (lf 134153036538034) (lf 7896161319033439420456) (lf 134153036538034) (lf 134153036538034)) (node (lf 6040502355) (lf 137449758998548) (lf 6040502355) (lf 6040502355)) (node (lf 65978684325942) (lf 16509747220) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 117659959230615) (lf 9298122867041077215256) (lf 117659959230615) (lf 117659959230615)) (node (lf 67623924949019) (lf 9150422830154240180278) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564368585) (lf 15972966510) (lf 14564368585) (lf 14564368585)) (node (lf 115457138711704186634616894) (lf 137450094542886) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8191075032088930599054) (lf 9298059818845317169180) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325167) (lf 9372026965513663807564) (lf 17114325167) (lf 17114325167)) (node (lf 8523604055) (lf 1157540566243360838) (lf 8523604055) (lf 8523604055)) (node (lf 3490133) (lf 1126034058670719018) (lf 3490133) (lf 3490133))) (node (node (lf 61026049810471) (lf 8855274911780210950174) (lf 61026049810471) (lf 61026049810471)) (node (lf 1495245659191222346) (lf 88520752545804) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 1957999) (lf 15972810760) (lf 1957999) (lf 1957999)) (lf 9150287701274697891856))) (node (node (node (lf 25840603766799) (lf 6346391613663047041048) (lf 25840603766799) (lf 25840603766799)) (node (lf 135802102669491) (lf 7527055302971760164908) (lf 135802102669491) (lf 135802102669491)) (node (lf 14832804051) (lf 141303619960854) (lf 14832804051) (lf 14832804051)) (node (lf 9372063017957968363734) (lf 130851950936086) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 32437673631771) (lf 8043492070646436053020) (lf 32437673631771) (lf 32437673631771)) (node (lf 102816351084699) (lf 9298140897932261146678) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733439179) (lf 1157533967026012198) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056889) (lf 135251876560946) (lf 1056889) (lf 1056889))) (node (node (lf 3087335463) (lf 9372026939125384740892) (lf 3087335463) (lf 3087335463)) (node (lf 2105529) (lf 8855401042256591503444) (lf 2105529) (lf 2105529)) (node (lf 778321) (lf 134153975898186) (lf 778321) (lf 778321)) (lf 3375481)) (node (node (lf 105015105872015) (lf 8043744273325080887326) (lf 105015105872015) (lf 105015105872015)) (node (lf 61029271330891) (lf 135250735710220) (lf 61029271330891) (lf 61029271330891)) (node (lf 140203773452463) (lf 11408850956) (lf 140203773452463) (lf 140203773452463)) (lf 6715371526736136437776))) (node (node (node (lf 9346855575561) (lf 6420241640352802766872) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651925142) (lf 7896044228741662457902) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748167) (lf 945844442769276954) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727731871803) (lf 111061009776666) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 15944730714125) (lf 7895981168451274506268) (lf 15944730714125) (lf 15944730714125)) (node (lf 8389107765) (lf 8043735281518988918842) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956933029675210) (lf 1157522972178006058) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3408153) (lf 130855977467986) (lf 3408153) (lf 3408153))) (node (node (lf 101166882300070) (lf 7527046288075924013086) (lf 101166882300070) (lf 101166882300070)) (node (lf 118211393167559) (lf 9298276037806919712880) (lf 118211393167559) (lf 118211393167559)) (node (lf 1777825) (lf 130857722716270) (lf 1777825) (lf 1777825)) (lf 3506559)) (node (node (lf 7583703057) (lf 9297942731852075089960) (lf 7583703057) (lf 7583703057)) (node (lf 122609439662223) (lf 1157533965415399438) (lf 122609439662223) (lf 122609439662223)) (node (lf 9445818464107209818288) (lf 8781325797102559870990) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 6715398548333900709904))) (node (node (node (lf 46181367611413) (lf 9150404799263056248856) (lf 46181367611413) (lf 46181367611413)) (node (lf 12416622745) (lf 9371873826633658515502) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061571222) (lf 17248370730) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072701) (lf 8781541976481743814682) (lf 2072701) (lf 2072701))) (node (node (lf 34636696870927) (lf 9297978754052024352796) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228341791) (lf 9371873840927309676616) (lf 4228341791) (lf 4228341791)) (node (lf 14832853205) (lf 1157533967831318578) (lf 14832853205) (lf 14832853205)) (node (lf 3522871) (lf 1098971778707177510) (lf 3522871) (lf 3522871))) (node (node (lf 12483674283) (lf 6863008537417445982238) (lf 12483674283) (lf 12483674283)) (node (lf 1663051) (lf 1318920) (lf 1663051) (lf 1663051)) (node (lf 991305) (lf 1126035157578367094) (lf 991305) (lf 991305)) (lf 9297843639466133225488)) (node (node (lf 3892756531) (lf 9150422822457658785832) (lf 3892756531) (lf 3892756531)) (node (lf 14027448525) (lf 270356) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028053) (lf 7748380186566983991310) (lf 139104933028053) (lf 139104933028053)) (lf 7527172381168909221904)))) (node (node (node (node (lf 39584029343753) (lf 6198808653873847435288) (lf 39584029343753) (lf 39584029343753)) (node (lf 65424767508531) (lf 8855401018067335692328) (lf 65424767508531) (lf 65424767508531)) (node (lf 119861130461395) (lf 17248206870) (lf 119861130461395) (lf 119861130461395)) (node (lf 140204444672215) (lf 945864778902454292) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 31337759301653) (lf 9372026936926361485336) (lf 31337759301653) (lf 31337759301653)) (node (lf 103916399648939) (lf 7896134305132256542774) (lf 103916399648939) (lf 103916399648939)) (node (lf 14564270233) (lf 1998977) (lf 14564270233) (lf 14564270233)) (node (lf 140204578889951) (lf 115460130095146) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1318945) (lf 8855364982673246896156) (lf 1318945) (lf 1318945)) (node (lf 96718788214909369626001440) (lf 8855401038958056620110) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523603999) (lf 1157555959406379078) (lf 8523603999) (lf 8523603999)) (node (lf 3473751) (lf 9224317901636362715206) (lf 3473751) (lf 3473751))) (node (node (lf 91277957943850287122169870) (lf 7600959365160463040542) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14832738507) (lf 91270269943820) (lf 14832738507) (lf 14832738507)) (node (lf 69826438094895) (lf 891803990382395400) (lf 69826438094895) (lf 69826438094895)) (lf 6346391609265000529936))) (node (node (node (lf 25290780835855) (lf 7526983234382605828120) (lf 25290780835855) (lf 25290780835855)) (node (lf 105015642841255) (lf 7527172396562072010796) (lf 105015642841255) (lf 105015642841255)) (node (lf 16443482325) (lf 10805788698) (lf 16443482325) (lf 16443482325)) (node (lf 9372063017957162926262) (lf 1062940781591183382) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 31887850700827) (lf 9371657643955939688476) (lf 31887850700827) (lf 31887850700827)) (node (lf 7010609527555859234970) (lf 9372026953419035902006) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 121510733373595) (lf 1157540564095877158) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105593) (lf 15839313990) (lf 2105593) (lf 2105593))) (node (node (lf 127005338443943) (lf 6420223629252828135454) (lf 127005338443943) (lf 127005338443943)) (node (lf 9445588753034933305504) (lf 9372026969911710318676) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 106390194915959185433296928) (lf 1126010968322555978) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3506553)) (node (node (lf 8781505959783715651750) (lf 8855419026968287068190) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364644900102929432590) (lf 725164211931660302) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1144046262788341934) (lf 14093533196) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 7822176171160722800656))) (node (node (node (lf 82209907429036952849072136) (lf 8855211858086892765208) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825655861) (lf 9297996778346138517550) (lf 3825655861) (lf 3825655861)) (node (lf 119311441649815) (lf 1071945232335880218) (lf 119311441649815) (lf 119311441649815)) (node (lf 69277487677498) (lf 16375824410) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 51129237069837) (lf 6715398554930970476572) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685107381) (lf 9298122885732774887482) (lf 12685107381) (lf 12685107381)) (node (lf 9224362949183415074970) (lf 1157536166317735978) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522841) (lf 15973843054) (lf 3522841) (lf 3522841))) (node (node (lf 101166882300070) (lf 9297933719155262193694) (lf 101166882300070) (lf 101166882300070)) (node (lf 1035945575865450695) (lf 10805583884) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1990887) (lf 141303754883190) (lf 1990887) (lf 1990887)) (lf 6198790635077291409424)) (node (node (lf 16174686383) (lf 7379517376979811090472) (lf 16174686383) (lf 16174686383)) (node (lf 8191291231262545068174) (lf 1157540562485264398) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846332147) (lf 8781343811501069385742) (lf 16846332147) (lf 16846332147)) (lf 7822203192758487072784))) (node (node (node (lf 30238650343447) (lf 8043618169236979400728) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622809) (lf 9371909855430677545006) (lf 16711622809) (lf 16711622809)) (node (lf 1777753) (lf 17248436274) (lf 1777753) (lf 1777753)) (node (lf 1711438235534327868) (lf 1099009161297772570) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 52228882882575) (lf 7822257242551085383708) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341879) (lf 8043744296414825070664) (lf 8523341879) (lf 8523341879)) (node (lf 14832804045) (lf 1157540564901183538) (lf 14832804045) (lf 14832804045)) (node (lf 3440961) (lf 7453286337776762372134) (lf 3440961) (lf 3440961))) (node (node (lf 1351112876781576204) (lf 7896026205547059920926) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 5235114059) (lf 108862456250376) (lf 5235114059) (lf 5235114059)) (node (lf 8121098281) (lf 747675606019325960) (lf 8121098281) (lf 8121098281)) (lf 6346382602065745772560)) (node (node (lf 102266796671155) (lf 8043681228427855724584) (lf 102266796671155) (lf 102266796671155)) (node (lf 14027432137) (lf 91270269943828) (lf 14027432137) (lf 14027432137)) (node (lf 1135043461982863572) (lf 945838390622994452) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 7600977371862391160848)))) (node (node (node (node (lf 42333143965709) (lf 6862891440528599253016) (lf 42333143965709) (lf 42333143965709)) (node (lf 65424633258023) (lf 8855419032465845207080) (lf 65424633258023) (lf 65424633258023)) (node (lf 1744981) (lf 1157533965952270358) (lf 1744981) (lf 1744981)) (node (lf 136905775308983) (lf 6567734527049943171094) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 84628054252200188107210772) (lf 6641539521041959993372) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 138001394393259) (lf 9371900852629469298742) (lf 138001394393259) (lf 138001394393259)) (node (lf 51133398278171) (lf 17248993398) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445881521099734106334) (lf 135251339690026) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 270353) (lf 8043744272225569259548) (lf 270353) (lf 270353)) (node (lf 1564833) (lf 8855419053356566134862) (lf 1564833) (lf 1564833)) (node (lf 14967070879) (lf 1157560357452955718) (lf 14967070879) (lf 14967070879)) (lf 3440993)) (node (node (lf 97318524477583) (lf 8043699237328807100446) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906611405) (lf 97867339808780) (lf 15906611405) (lf 15906611405)) (node (lf 69276682272814) (lf 134151827439624) (lf 69276682272814) (lf 69276682272814)) (lf 7379409277394614468624))) (node (node (node (lf 113810124972175) (lf 8043492068447412797464) (lf 113810124972175) (lf 113810124972175)) (node (lf 135801968418983) (lf 6863008546213539004462) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426781003847) (lf 765700457674129434) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775554777) (lf 1098971777633435670) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 120409073885339) (lf 7822176177757792567324) (lf 120409073885339) (lf 120409073885339)) (node (lf 9224218816401005428890) (lf 9150485882748046737466) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122610245066907) (lf 1157555957258895398) (lf 122610245066907) (lf 122610245066907)) (node (lf 3482023) (lf 137452242026566) (lf 3482023) (lf 3482023))) (node (node (lf 1035927981531660455) (lf 7822176178857304195102) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1745101) (lf 9371927891819419615318) (lf 1745101) (lf 1745101)) (node (lf 2105567) (lf 1071972170840522834) (lf 2105567) (lf 2105567)) (lf 3416479)) (node (node (lf 8781505959233624260750) (lf 6862972514117985091624) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405666967751) (lf 9530515470) (lf 131405666967751) (lf 131405666967751)) (node (lf 1974385) (lf 16509747212) (lf 1974385) (lf 1974385)) (lf 6420241635954756255760))) (node (node (node (lf 936845490254913678) (lf 7895990173451506008088) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 8120639541) (lf 9150485876150976970798) (lf 8120639541) (lf 8120639541)) (node (lf 135804116164807) (lf 1107974029354909722) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204578857147) (lf 7748380193164053757978) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 85837127663781805736230924) (lf 7895990175650529263644) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685058221) (lf 9298140900131284402234) (lf 12685058221) (lf 12685058221)) (node (lf 8389369947) (lf 1071950180607967274) (lf 8389369947) (lf 8389369947)) (node (lf 3359007) (lf 16376512622) (lf 3359007) (lf 3359007))) (node (node (lf 3087368235) (lf 7600842271570151194654) (lf 3087368235) (lf 3087368235)) (node (lf 126458200178887) (lf 141303753916449) (lf 126458200178887) (lf 126458200178887)) (node (lf 16040911015) (lf 1108016361022341230) (lf 16040911015) (lf 16040911015)) (lf 6862873421732043227152)) (node (node (lf 11879653521) (lf 8855256902879259574312) (lf 11879653521) (lf 11879653521)) (node (lf 8781650092016033906830) (lf 134151224279054) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880275) (lf 108861181181966) (lf 16577880275) (lf 16577880275)) (lf 9371729694952907980816))) (node (node (node (lf 29688827412503) (lf 7896134288639582126104) (lf 29688827412503) (lf 29688827412503)) (node (lf 67624059232307) (lf 9371927869829187059758) (lf 67624059232307) (lf 67624059232307)) (node (lf 5973385289) (lf 17248600134) (lf 5973385289) (lf 5973385289)) (node (lf 139104664527069) (lf 97867675353126) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 87421577519247) (lf 9150422815860589019164) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325111) (lf 9371909869724328706120) (lf 12819325111) (lf 12819325111)) (node (lf 14832738461) (lf 134152365285426) (lf 14832738461) (lf 14832738461)) (node (lf 3547567) (lf 1062964971921096742) (lf 3547567) (lf 3547567))) (node (node (lf 129754184655018) (lf 9297978755151535980574) (lf 129754184655018) (lf 129754184655018)) (node (lf 119860593524939) (lf 16375881736) (lf 119860593524939) (lf 119860593524939)) (node (lf 139104396091565) (lf 10334978056) (lf 139104396091565) (lf 139104396091565)) (lf 6862891436130552741904)) (node (node (lf 1482805) (lf 9371846801737359360040) (lf 1482805) (lf 1482805)) (node (lf 14027399313) (lf 97867339808788) (lf 14027399313) (lf 14027399313)) (node (lf 1135043461982617780) (lf 11408850964) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 7822347307946563190800)))) (node (node (node (node (lf 41783321034765) (lf 8043483061248158040088) (lf 41783321034765) (lf 41783321034765)) (node (lf 93696104730989123407757334) (lf 9372026945722454507560) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12544200349672429731860) (lf 1157540563022135318) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 140204310323415) (lf 108861718052886) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 118757994471574) (lf 7526983236581629083676) (lf 118757994471574) (lf 118757994471574)) (node (lf 138001528610995) (lf 9298122883533751631926) (lf 138001528610995) (lf 138001528610995)) (node (lf 50033349713947) (lf 1157518573862993958) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445881518900173848766) (lf 115460666966066) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1319057) (lf 8855419025868775440412) (lf 1319057) (lf 1319057)) (node (lf 1548449) (lf 9298239990318203011150) (lf 1548449) (lf 1548449)) (node (lf 17114587343) (lf 1157540566511796298) (lf 17114587343) (lf 17114587343)) (lf 3539297)) (node (node (lf 96218744414351) (lf 8855364983772758523934) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028331806795) (lf 141301337702412) (lf 61028331806795) (lf 61028331806795)) (node (lf 140203907735759) (lf 163852) (lf 140203907735759) (lf 140203907735759)) (lf 7895918111459421437968))) (node (node (node (lf 113261375783055) (lf 6715371531134182948888) (lf 113261375783055) (lf 113261375783055)) (node (lf 135802505322647) (lf 7896026214343152943150) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426780905495) (lf 891801247240732698) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153058410180837560) (lf 91269800181786) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 981886983952629915) (lf 9371702679952213475356) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4094124061) (lf 8855364999165921312826) (lf 4094124061) (lf 4094124061)) (node (lf 138003407855819) (lf 1157560355305472038) (lf 138003407855819) (lf 138003407855819)) (node (lf 3457297) (lf 16376217674) (lf 3457297) (lf 3457297))) (node (node (lf 1384489) (lf 9150341752166807830558) (lf 1384489) (lf 1384489)) (node (lf 47284235075655) (lf 9150666044325327929434) (lf 47284235075655) (lf 47284235075655)) (node (lf 2105565) (lf 1108000967859552338) (lf 2105565) (lf 2105565)) (lf 3539325)) (node (node (lf 3288703017) (lf 7895990182247599030312) (lf 3288703017) (lf 3288703017)) (node (lf 131405532717255) (lf 765700456868823054) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507191877809) (lf 82472901722126) (lf 132507191877809) (lf 132507191877809)) (lf 7600833256674315042832))) (node (node (node (lf 46731190542357) (lf 7600878297068635340824) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639145) (lf 8043708253324154880046) (lf 12416639145) (lf 12416639145)) (node (lf 122609976533143) (lf 11141390374) (lf 122609976533143) (lf 122609976533143)) (node (lf 1144052860663513274) (lf 9076545766473557393434) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 1302559) (lf 6863008536317934354460) (lf 1302559) (lf 1302559)) (node (lf 16980091053) (lf 9372062984415078187066) (lf 16980091053) (lf 16980091053)) (node (lf 6241820701) (lf 1107978977626996778) (lf 6241820701) (lf 6241820701)) (node (lf 3457327) (lf 16779214970) (lf 3457327) (lf 3457327))) (node (node (lf 102266259734699) (lf 8855220868584682405918) (lf 102266259734699) (lf 102266259734699)) (node (lf 12101460473106039095304) (lf 88520215609352) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1108016365720617126) (lf 135256306098294) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 7822104113566684741648)) (node (node (lf 1466419) (lf 7822257249148155150376) (lf 1466419) (lf 1466419)) (node (lf 5436448841) (lf 1125988427059118094) (lf 5436448841) (lf 5436448841)) (node (lf 16309182643) (lf 130851414065166) (lf 16309182643) (lf 16309182643)) (lf 7896026197850478526480))) (node (node (node (lf 118209782210711) (lf 8855392002071987912728) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638576050203) (lf 8043744285419708792884) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564384981) (lf 14093918290) (lf 14564384981) (lf 14564384981)) (node (lf 9445872513899808129212) (lf 15839051814) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 122606218076303) (lf 7600959364060951412764) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819292335) (lf 9298239987019668127816) (lf 12819292335) (lf 12819292335)) (node (lf 6376087631) (lf 1157562555134066738) (lf 6376087631) (lf 6376087631)) (node (lf 3457359) (lf 1108019659892768806) (lf 3457359) (lf 3457359))) (node (node (lf 1433647) (lf 7600896314765679738910) (lf 1433647) (lf 1433647)) (node (lf 14631420107) (lf 137449758998536) (lf 14631420107) (lf 14631420107)) (node (lf 138554573168812) (lf 13288128520) (lf 138554573168812) (lf 138554573168812)) (lf 7822122127965194256400)) (node (node (lf 134702859460787) (lf 8855364989270316662824) (lf 134702859460787) (lf 134702859460787)) (node (lf 50033618231379) (lf 15839010836) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528440148023) (lf 14093533204) (lf 66528440148023) (lf 66528440148023)) (lf 7896161305839299887120))))) (node (node (node (node (node (lf 40134926016521) (lf 9372026932528314974224) (lf 40134926016521) (lf 40134926016521)) (node (lf 134153036562613) (lf 9298113868637915480104) (lf 134153036562613) (lf 134153036562613)) (node (lf 120410953392339) (lf 725164212468531222) (lf 120410953392339) (lf 120410953392339)) (node (lf 69277219209270) (lf 16778215444) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 117659959279767) (lf 9371909843336049639448) (lf 117659959279767) (lf 117659959279767)) (node (lf 67623924883483) (lf 9297996782744185028662) (lf 67623924883483) (lf 67623924883483)) (node (lf 16711885013) (lf 17248927854) (lf 16711885013) (lf 16711885013)) (node (lf 115457138711704186097745982) (lf 97867943788586) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 8191210140627843104918) (lf 7600977378459460927516) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114325151) (lf 9372062994310682837068) (lf 17114325151) (lf 17114325151)) (node (lf 6376054815) (lf 129755660951622) (lf 6376054815) (lf 6376054815)) (node (lf 3539285) (lf 1099009162908385330) (lf 3539285) (lf 3539285))) (node (node (lf 34637770743823) (lf 9150422816960100646942) (lf 34637770743823) (lf 34637770743823)) (node (lf 12249052440094493458444) (lf 88521021014028) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 69826572574799) (lf 1998856) (lf 69826572574799) (lf 69826572574799)) (lf 9297861653864642740240))) (node (node (node (lf 43432789811215) (lf 6420178589958019465240) (lf 43432789811215) (lf 43432789811215)) (node (lf 101717107859607) (lf 9297978762848117375020) (lf 101717107859607) (lf 101717107859607)) (node (lf 134705007206611) (lf 1157560354231730198) (lf 134705007206611) (lf 134705007206611)) (node (lf 9372063017957968363702) (lf 16375791638) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 50029859676187) (lf 8855148809891132719132) (lf 50029859676187) (lf 50029859676187)) (node (lf 138001260109995) (lf 9371927874227233570870) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003542139091) (lf 909818394999078950) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056881) (lf 137450899849266) (lf 1056881) (lf 1056881))) (node (node (lf 3624206375) (lf 9372062967922403770396) (lf 3624206375) (lf 3624206375)) (node (lf 1450145) (lf 9298122900026426048596) (lf 1450145) (lf 1450145)) (node (lf 761945) (lf 141303620386890) (lf 761945) (lf 761945)) (lf 3408249)) (node (node (lf 131404458746023) (lf 8855401012569777553438) (lf 131404458746023) (lf 131404458746023)) (node (lf 61028197556239) (lf 137449758998540) (lf 61028197556239) (lf 61028197556239)) (node (lf 131407143362735) (lf 11945787404) (lf 131407143362735) (lf 131407143362735)) (lf 7379454313390888255504))) (node (node (node (lf 44531361898505) (lf 7527046284777389129752) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076626847213796245654) (lf 8043618181331607306286) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415315) (lf 1157540563290570778) (lf 135804250415315) (lf 135804250415315)) (node (lf 69827243499579) (lf 115459056353306) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 33537051025429) (lf 8043555121041219354652) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094009373) (lf 8043744288718243676218) (lf 4094009373) (lf 4094009373)) (node (lf 8191345281055680184474) (lf 891806195512819754) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3424537) (lf 16376283218) (lf 3424537) (lf 3424537))) (node (node (lf 101166882300070) (lf 7600833264370896437278) (lf 101166882300070) (lf 101166882300070)) (node (lf 127007486189767) (lf 9372063014101892137072) (lf 127007486189767) (lf 127007486189767)) (node (lf 2105553) (lf 141303218012270) (lf 2105553) (lf 2105553)) (lf 3539327)) (node (node (lf 11879702701) (lf 9371729708147047514152) (lf 11879702701) (lf 11879702701)) (node (lf 131405532684431) (lf 909815644944941070) (lf 131405532684431) (lf 131405532684431)) (node (lf 1153054011731607728) (lf 84671925010446) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 7379481334988652527632))) (node (node (node (lf 46182978224149) (lf 9297978751853001097240) (lf 46182978224149) (lf 46182978224149)) (node (lf 16711622837) (lf 7896161322331974303790) (lf 16711622837) (lf 16711622837)) (node (lf 9076770979996205891734) (lf 11945787425) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1711438235534573660) (lf 9224263834251578359834) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 52228882915343) (lf 7379535384781250838556) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341883) (lf 7896161336625625464904) (lf 8523341883) (lf 8523341883)) (node (lf 14832853197) (lf 909824992068845618) (lf 14832853197) (lf 14832853197)) (node (lf 3359035) (lf 9076563787469136674854) (lf 3359035) (lf 3359035))) (node (node (lf 1417261) (lf 7379517371482252951582) (lf 1417261) (lf 1417261)) (node (lf 50033081294923) (lf 91270269943816) (lf 50033081294923) (lf 50033081294923)) (node (lf 991273) (lf 1157562559697469558) (lf 991273) (lf 991273)) (lf 9371630615761105649680)) (node (node (lf 102816619602099) (lf 9371783751342576058408) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027448521) (lf 1318932) (lf 14027448521) (lf 14027448521)) (node (lf 139104933028021) (lf 10066509844) (lf 139104933028021) (lf 139104933028021)) (lf 7600959357463881646096)))) (node (node (node (node (lf 39585103085577) (lf 6346382606463792283672) (lf 39585103085577) (lf 39585103085577)) (node (lf 65424767508503) (lf 9150548923247225389096) (lf 65424767508503) (lf 65424767508503)) (node (lf 133055269994707) (lf 747686058896179222) (lf 133055269994707) (lf 133055269994707)) (node (lf 140204444672183) (lf 945866977925742612) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 48929945346069) (lf 6198817663272125448220) (lf 48929945346069) (lf 48929945346069)) (node (lf 103916399648923) (lf 8855364996966898057270) (lf 103916399648923) (lf 103916399648923)) (node (lf 16711884953) (lf 2105588) (lf 16711884953) (lf 16711884953)) (node (lf 140204578889919) (lf 15839084586) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 270367) (lf 9298086840443081441308) (lf 270367) (lf 270367)) (node (lf 1564861) (lf 9150548944137946316878) (lf 1564861) (lf 1564861)) (node (lf 14967070935) (lf 134153707462726) (lf 14967070935) (lf 14967070935)) (node (lf 3539291) (lf 1108019664724607086) (lf 3539291) (lf 3539291))) (node (node (lf 91277957943850287122137102) (lf 8043681222930297585694) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15906480331) (lf 141298384551948) (lf 15906480331) (lf 15906480331)) (node (lf 69276749652046) (lf 1071947978161569800) (lf 69276749652046) (lf 69276749652046)) (lf 6420178585559972954128))) (node (node (node (lf 42882966880271) (lf 7600770210677578252312) (lf 42882966880271) (lf 42882966880271)) (node (lf 105015642841239) (lf 7600977387255553949740) (lf 105015642841239) (lf 105015642841239)) (node (lf 1761367) (lf 17248239642) (lf 1761367) (lf 1761367)) (node (lf 9372058511608756486326) (lf 1098969578610147350) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 49480036745243) (lf 6862945485923151052828) (lf 49480036745243) (lf 49480036745243)) (node (lf 9224227824150620029098) (lf 9372062982216054931510) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003542139035) (lf 129753513467942) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105585) (lf 130855172161606) (lf 2105585) (lf 2105585))) (node (node (lf 127005875314855) (lf 6715371534432717832222) (lf 127005875314855) (lf 127005875314855)) (node (lf 14295867593) (lf 8855419057754612645974) (lf 14295867593) (lf 14295867593)) (node (lf 1827037) (lf 1157562556744679498) (lf 1827037) (lf 1827037)) (lf 3539321)) (node (node (lf 8781442908838841073806) (lf 9150566932148176764958) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912858300615) (lf 1157509776159227918) (lf 114912858300615) (lf 114912858300615)) (node (lf 1080995317645164718) (lf 1933324) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 7895963147455695224848))) (node (node (node (lf 82209907429036952849055752) (lf 6715398552731947221016) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825655833) (lf 9371783754641110941742) (lf 3825655833) (lf 3825655833)) (node (lf 122609976631495) (lf 1157555956453589018) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204713140443) (lf 135250265948186) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 51131384569883) (lf 6862972507520915324956) (lf 51131384569883) (lf 51131384569883)) (node (lf 12685107373) (lf 9371909862027747311674) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956382669815962) (lf 945849391041364010) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3391773) (lf 1999084) (lf 3391773) (lf 3391773))) (node (node (lf 12349472937) (lf 6715398556030482104350) (lf 12349472937) (lf 12349472937)) (node (lf 117661570236615) (lf 88520216551438) (lf 117661570236615) (lf 117661570236615)) (node (lf 1982694) (lf 137454792482938) (lf 1982694) (lf 1982694)) (lf 6346364587667236257808)) (node (node (lf 11879686313) (lf 7600878305864728363048) (lf 11879686313) (lf 11879686313)) (node (lf 8781587041621250719886) (lf 141303083024398) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16443662547) (lf 91268994875406) (lf 16443662547) (lf 16443662547)) (lf 7895990169053459496976))) (node (node (node (lf 47830836387863) (lf 7896107267041817853976) (lf 47830836387863) (lf 47830836387863)) (node (lf 9150418326558640242840) (lf 8855419035764380090414) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 5973401685) (lf 13288128545) (lf 5973401685) (lf 5973401685)) (node (lf 139105067245805) (lf 9076870025646728658970) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 86441664369572614550798358) (lf 7896044218846057807900) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228243487) (lf 8855401035659521736776) (lf 4228243487) (lf 4228243487)) (node (lf 16980353237) (lf 141303083319346) (lf 16980353237) (lf 16980353237)) (node (lf 3473729) (lf 1062947379734790182) (lf 3473729) (lf 3473729))) (node (node (lf 130304007577771) (lf 8043600158137004769310) (lf 130304007577771) (lf 130304007577771)) (node (lf 6040420427) (lf 111061479538696) (lf 6040420427) (lf 6040420427)) (node (lf 7583899689) (lf 1071934784021839880) (lf 7583899689) (lf 7583899689)) (lf 6420169578360718196752)) (node (node (lf 133053122248883) (lf 8855337967672552390696) (lf 133053122248883) (lf 133053122248883)) (node (lf 16174948557) (lf 141298384551956) (lf 16174948557) (lf 16174948557)) (node (lf 1135043461982863540) (lf 1071939182068416532) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 7896125277042280857616)))) (node (node (node (node (lf 42334217707533) (lf 7379400274593406222360) (lf 42334217707533) (lf 42334217707533)) (node (lf 65424633258007) (lf 9150566937645734903848) (lf 65424633258007) (lf 65424633258007)) (node (lf 48933972369429) (lf 909815645481811990) (lf 48933972369429) (lf 48933972369429)) (node (lf 140204310421719) (lf 91269531746326) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 84628054252200188107210760) (lf 6715326497336932417564) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138001394393243) (lf 8043744286519220420662) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626206978075) (lf 16778535034) (lf 67626206978075) (lf 67626206978075)) (node (lf 9445881521099734106302) (lf 137450362978346) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1319071) (lf 8855401011470265925660) (lf 1319071) (lf 1319071)) (node (lf 2105535) (lf 9150566958536455831630) (lf 2105535) (lf 2105535)) (node (lf 14967038159) (lf 1126008769299300422) (lf 14967038159) (lf 14967038159)) (lf 3473761)) (node (node (lf 131403519221927) (lf 7822347315643144585246) (lf 131403519221927) (lf 131403519221927)) (node (lf 1062970472298815690) (lf 108862456250380) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 140203907735783) (lf 1107978974740693000) (lf 140203907735783) (lf 140203907735783)) (lf 7526983229984559317008))) (node (node (node (lf 113811198828687) (lf 8855148807692109463576) (lf 113811198828687) (lf 113811198828687)) (node (lf 135801968418967) (lf 7379517380278345973806) (lf 135801968418967) (lf 135801968418967)) (node (lf 47834326425623) (lf 1157518573057687578) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153058410315284696) (lf 9224173760060007530518) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 120409073901723) (lf 7895963154052764991516) (lf 120409073901723) (lf 120409073901723)) (node (lf 9224227823600260169882) (lf 8043699252721969889338) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138003676356811) (lf 134151559979046) (lf 138003676356811) (lf 138003676356811)) (node (lf 3514795) (lf 115462277578826) (lf 3514795) (lf 3514795))) (node (node (lf 126455515512999) (lf 7895963155152276619294) (lf 126455515512999) (lf 126455515512999)) (node (lf 14228750536) (lf 9150666042126304673878) (lf 14228750536) (lf 14228750536)) (node (lf 1826977) (lf 1157555960211685458) (lf 1826977) (lf 1826977)) (lf 3441021)) (node (node (lf 1450033) (lf 7379481348182792060968) (lf 1450033) (lf 1450033)) (node (lf 114912858267791) (lf 17248141326) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577380161132323012656) (lf 16778215436) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 6715389541134645952528))) (node (node (node (lf 936845490254913678) (lf 8043564126041450856472) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 3825541145) (lf 9371846805035894243374) (lf 3825541145) (lf 3825541145)) (node (lf 118211661586583) (lf 1157560354500165658) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204578660539) (lf 1062940781859618842) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 103364831715482) (lf 9297942725255005323292) (lf 103364831715482) (lf 103364831715482)) (node (lf 12685058205) (lf 9371927876426256826426) (lf 12685058205) (lf 12685058205)) (node (lf 6241869853) (lf 1157555957527330858) (lf 6241869853) (lf 6241869853)) (node (lf 3490079) (lf 135255903092846) (lf 3490079) (lf 3490079))) (node (node (lf 3892674603) (lf 7822203200455068467230) (lf 3892674603) (lf 3892674603)) (node (lf 1646665) (lf 137449759055994) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 1157560360137310318) (lf 16577781959) (lf 16577781959)) (lf 7379382255796850196496)) (node (node (lf 16174686377) (lf 9150404808059149271080) (lf 16174686377) (lf 16174686377)) (node (lf 5436465229) (lf 141303619895310) (lf 5436465229) (lf 5436465229)) (node (lf 16577880243) (lf 111060204470286) (lf 16577880243) (lf 16577880243)) (lf 7379517363785671557136))) (node (node (node (lf 47281013456919) (lf 8855364980474223640600) (lf 47281013456919) (lf 47281013456919)) (node (lf 67624059232283) (lf 9150666020136072118318) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973385241) (lf 13557309514) (lf 5973385241) (lf 5973385241)) (node (lf 139104664527037) (lf 108862791794726) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 105014032031895) (lf 9297996768450533867548) (lf 105014032031895) (lf 105014032031895)) (node (lf 12819325103) (lf 8855419050058031251528) (lf 12819325103) (lf 12819325103)) (node (lf 16980353181) (lf 141303620190258) (lf 16980353181) (lf 16980353181)) (node (lf 3457353) (lf 8781596026274342125606) (lf 3457353) (lf 3457353))) (node (node (lf 1062952877965025450) (lf 9371765731446508404766) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 119860593524939) (lf 17248976904) (lf 119860593524939) (lf 119860593524939)) (node (lf 132507057627309) (lf 11140382728) (lf 132507057627309) (lf 132507057627309)) (lf 7379400270195359711248)) (node (node (lf 31339638579221) (lf 9371864816135868874792) (lf 31339638579221) (lf 31339638579221)) (node (lf 16174948497) (lf 108862456250388) (lf 16174948497) (lf 16174948497)) (node (lf 2023543) (lf 11945787412) (lf 2023543) (lf 2023543)) (lf 7896134284241535614992)))) (node (node (node (node (lf 41784394776589) (lf 8855139800492854706200) (lf 41784394776589) (lf 41784394776589)) (node (lf 93696104730988573316399126) (lf 9298275998224501112872) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1531274456747122708) (lf 129753177833494) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 140204310323383) (lf 111060741341206) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 972878685320454294) (lf 7600770212876601507868) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 105015911211163) (lf 9371909859828724056118) (lf 105015911211163) (lf 105015911211163)) (node (lf 67626072694811) (lf 801732003941990438) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105473) (lf 15839150130) (lf 2105473) (lf 2105473))) (node (node (lf 1368103) (lf 9150566931048665137180) (lf 1368103) (lf 1368103)) (node (lf 2105533) (lf 9298276019115222040654) (lf 2105533) (lf 2105533)) (node (lf 14966972575) (lf 141303083515978) (lf 14966972575) (lf 14966972575)) (lf 3375473)) (node (node (lf 131403384971431) (lf 9371873817837565493278) (lf 131403384971431) (lf 131403384971431)) (node (lf 52232104534087) (lf 15839010828) (lf 52232104534087) (lf 52232104534087)) (node (lf 140203907735727) (lf 10066509836) (lf 140203907735727) (lf 140203907735727)) (lf 8043492064049366286352))) (node (node (node (lf 927837191354318991) (lf 7379454317788934766616) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 135801968320663) (lf 8855256906177794457646) (lf 135801968320663) (lf 135801968320663)) (node (lf 103366625961301253300994070) (lf 1157533966220705818) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2056315) (lf 93468823470106) (lf 2056315) (lf 2056315))) (node (node (lf 119859250954395) (lf 6862963500321660567580) (lf 119859250954395) (lf 119859250954395)) (node (lf 8389107771) (lf 9150512904345811009594) (lf 8389107771) (lf 8389107771)) (node (lf 120410684874907) (lf 1125991177113255974) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490065) (lf 135253487173706) (lf 3490065) (lf 3490065))) (node (node (lf 26940786663433) (lf 9371702681051725103134) (lf 26940786663433) (lf 26940786663433)) (node (lf 5235081287) (lf 9298239996915272777818) (lf 5235081287) (lf 5235081287)) (node (lf 1810593) (lf 1157560358258262098) (lf 1810593) (lf 1810593)) (lf 3359103)) (node (node (lf 3288702993) (lf 8043564134837543878696) (lf 3288702993) (lf 3288702993)) (node (lf 113813078204559) (lf 801729253887852558) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057660081) (lf 7305586271203111387150) (lf 132507057660081) (lf 132507057660081)) (lf 7895981161854204739600))) (node (node (node (lf 46732801155093) (lf 7822239225953552613400) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639129) (lf 8855364992568851546158) (lf 12416639129) (lf 12416639129)) (node (lf 135804116066455) (lf 17248337958) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144052860663316666) (lf 1098971777901871130) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 17044242358287) (lf 7896026204447548293148) (lf 17044242358287) (lf 17044242358287)) (node (lf 16980091037) (lf 8855365006862502707272) (lf 16980091037) (lf 16980091037)) (node (lf 8389369933) (lf 1157560355573907498) (lf 8389369933) (lf 8389369933)) (node (lf 3506479) (lf 137455463252086) (lf 3506479) (lf 3506479))) (node (node (lf 102266259734699) (lf 9371729702649489375262) (lf 102266259734699) (lf 102266259734699)) (node (lf 14027399367) (lf 17247141896) (lf 14027399367) (lf 14027399367)) (node (lf 991345) (lf 141303754948726) (lf 991345) (lf 991345)) (lf 7895891089861657165840)) (node (node (lf 32439284441139) (lf 7896044225443127574568) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436448785) (lf 1157562552718147598) (lf 5436448785) (lf 5436448785)) (node (lf 9224480056519836713138) (lf 16375726094) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 9297978747454954586128))) (node (node (node (lf 100066162573463) (lf 8043744270026546003992) (lf 100066162573463) (lf 100066162573463)) (node (lf 67624193450011) (lf 7896044233139708969014) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564384969) (lf 17248698450) (lf 14564384969) (lf 14564384969)) (node (lf 9445872510601273245884) (lf 130853024677926) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 105014031999119) (lf 7822320292945868685340) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819292319) (lf 9372026963314640552008) (lf 12819292319) (lf 12819292319)) (node (lf 8523604059) (lf 909835987185123398) (lf 8523604059) (lf 8523604059)) (node (lf 3375445) (lf 7453286339975785627690) (lf 3375445) (lf 3375445))) (node (node (lf 26941189349391) (lf 7822257243650597011486) (lf 26941189349391) (lf 26941189349391)) (node (lf 1679437) (lf 88520215609356) (lf 1679437) (lf 1679437)) (node (lf 131957301805228) (lf 13556596744) (lf 131957301805228) (lf 131957301805228)) (lf 7895909104260166680592)) (node (node (lf 103366442524850) (lf 9150512894450206359592) (lf 103366442524850) (lf 103366442524850)) (node (lf 49483795300435) (lf 17248911380) (lf 49483795300435) (lf 49483795300435)) (node (lf 69826975031351) (lf 1933332) (lf 69826975031351) (lf 69826975031351)) (lf 8855391997673941401616))))) (node (node (node (node (node (lf 40134926082057) (lf 9372080975723843518480) (lf 40134926082057) (lf 40134926082057)) (node (lf 1499191) (lf 9371900844932887904296) (lf 1499191) (lf 1499191)) (node (lf 133605361377491) (lf 1157509776696098838) (lf 133605361377491) (lf 133605361377491)) (node (lf 140204444672243) (lf 1107976775717404692) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1253401) (lf 9371927857734559154200) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665770) (lf 8855337975369133785142) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564368537) (lf 1998881) (lf 14564368537) (lf 14564368537)) (node (lf 115457138711701987074490430) (lf 108863060230186) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 8191210140627843104910) (lf 8043699236229295472668) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 516153) (lf 7896161339924160348238) (lf 516153) (lf 516153)) (node (lf 8523604047) (lf 141303083483206) (lf 8523604047) (lf 8523604047)) (node (lf 3359063) (lf 7748542346939895201862) (lf 3359063) (lf 3359063))) (node (node (lf 61026049810447) (lf 9297996769550045495326) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027432139) (lf 1318924) (lf 14027432139) (lf 14027432139)) (node (lf 69826572574767) (lf 16509747208) (lf 69826572574767) (lf 69826572574767)) (lf 9371648630159615164432))) (node (node (node (lf 43433863553039) (lf 6862900447727854010392) (lf 43433863553039) (lf 43433863553039)) (node (lf 135802102669479) (lf 8043618180232095678508) (lf 135802102669479) (lf 135802102669479)) (node (lf 16443416787) (lf 1125988427595989014) (lf 16443416787) (lf 16443416787)) (node (lf 9372063017957968232630) (lf 135249997512726) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 50031738724379) (lf 9150296715071022415900) (lf 50031738724379) (lf 50031738724379)) (node (lf 138001260109979) (lf 9150666024534118629430) (lf 138001260109979) (lf 138001260109979)) (node (lf 121510733439131) (lf 1157536166049300518) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105599) (lf 111063962566726) (lf 2105599) (lf 2105599))) (node (node (lf 3624255527) (lf 9372080982320913285148) (lf 3624255527) (lf 3624255527)) (node (lf 2105521) (lf 9371909876321398472788) (lf 2105521) (lf 2105521)) (node (lf 1056857) (lf 1107996569813041226) (lf 1056857) (lf 1056857)) (lf 3424633)) (node (node (lf 131403384938639) (lf 9298122870339612098590) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197523471) (lf 88520215658510) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203773255855) (lf 13288128524) (lf 140203773255855) (lf 140203773255855)) (lf 7527028265980833103888))) (node (node (node (lf 44531361882121) (lf 7895981166252251250712) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651826838) (lf 8855274920576303972398) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748119) (lf 129753177866266) (lf 119311441748119) (lf 119311441748119)) (node (lf 69277555056730) (lf 15838953498) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 51129237069845) (lf 9297933718055750565916) (lf 51129237069845) (lf 51129237069845)) (node (lf 8389107757) (lf 8855401027962940342330) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956933029675162) (lf 1157533967294447658) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3473689) (lf 135254024044626) (lf 3473689) (lf 3473689))) (node (node (lf 11812544678) (lf 7895981169550786134046) (lf 11812544678) (lf 11812544678)) (node (lf 127008023060679) (lf 9372081028500401651824) (lf 127008023060679) (lf 127008023060679)) (node (lf 1712289) (lf 17248977132) (lf 1712289) (lf 1712289)) (lf 5756068777307456864272)) (node (node (lf 11879702697) (lf 7379508369780556333096) (lf 11879702697) (lf 11879702697)) (node (lf 131406606491791) (lf 1157536164438687758) (lf 131406606491791) (lf 131406606491791)) (node (lf 1153054011597390000) (lf 7305604285601620901902) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 7527055287578597376016))) (node (node (node (lf 46182978256917) (lf 9371765728147973521432) (lf 46182978256917) (lf 46182978256917)) (node (lf 12416524441) (lf 8855401021365870575662) (lf 12416524441) (lf 12416524441)) (node (lf 9076798002144061472918) (lf 11946696754) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1711438235534573628) (lf 8781596019677272358938) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 52231030431771) (lf 7527109337371195686940) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228309039) (lf 8855392028460266979400) (lf 4228309039) (lf 4228309039)) (node (lf 16980353243) (lf 1157536166854606898) (lf 16980353243) (lf 16980353243)) (node (lf 3375425) (lf 9224137740059081523238) (lf 3375425) (lf 3375425))) (node (node (lf 26941055131661) (lf 7600878300367170224158) (lf 26941055131661) (lf 26941055131661)) (node (lf 49483258363979) (lf 93469293232136) (lf 49483258363979) (lf 49483258363979)) (node (lf 598057) (lf 98312) (lf 598057) (lf 598057)) (lf 5829873768000938803216)) (node (node (lf 133602945179827) (lf 7600959370658021179432) (lf 133602945179827) (lf 133602945179827)) (node (lf 16174948559) (lf 1056788) (lf 16174948559) (lf 16174948559)) (node (lf 136905641074869) (lf 891795194289242132) (lf 136905641074869) (lf 136905641074869)) (lf 7822320286348798918672)))) (node (node (node (node (lf 39585103151113) (lf 6420169582758764707864) (lf 39585103151113) (lf 39585103151113)) (node (lf 34638307680279) (lf 9298122875837170237480) (lf 34638307680279) (lf 34638307680279)) (node (lf 133055538430163) (lf 1157516373765963798) (lf 133055538430163) (lf 133055538430163)) (node (lf 136905775440087) (lf 1071972167417741332) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 31337759285257) (lf 6346391615862070296604) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001394393267) (lf 9150512902146787754038) (lf 138001394393267) (lf 138001394393267)) (node (lf 1794139) (lf 16509747233) (lf 1794139) (lf 1794139)) (node (lf 140204578824415) (lf 130853293113386) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 270365) (lf 7896161312436369653788) (lf 270365) (lf 270365)) (node (lf 1564857) (lf 9298122896727891165262) (lf 1564857) (lf 1564857)) (node (lf 14967070927) (lf 141303620354118) (lf 14967070927) (lf 14967070927)) (node (lf 3375457) (lf 1126034063234121838) (lf 3375457) (lf 3375457))) (node (node (lf 97318524510375) (lf 9150485867354883948574) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306960629963) (lf 93469293232140) (lf 130306960629963) (lf 130306960629963)) (node (lf 69276749652014) (lf 1107976775717404680) (lf 69276749652014) (lf 69276749652014)) (lf 6715326490739862650896))) (node (node (node (lf 42884040622095) (lf 7822131139562495524888) (lf 42884040622095) (lf 42884040622095)) (node (lf 135802505322675) (lf 7896161321232462676012) (lf 135802505322675) (lf 135802505322675)) (node (lf 48934106587159) (lf 747686059164614682) (lf 48934106587159) (lf 48934106587159)) (node (lf 2039929) (lf 7453250300183650320406) (lf 2039929) (lf 2039929))) (node (node (lf 49481915793435) (lf 7379454319987958022172) (lf 49481915793435) (lf 49481915793435)) (node (lf 9224227824150620029082) (lf 8043681238323460374586) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122610245066955) (lf 141303083221030) (lf 122610245066955) (lf 122610245066955)) (node (lf 3416479) (lf 16376184902) (lf 3416479) (lf 3416479))) (node (node (lf 127005875364007) (lf 6862945487022662680606) (lf 127005875364007) (lf 127005875364007)) (node (lf 1679561) (lf 9150566962934502342742) (lf 1679561) (lf 1679561)) (node (lf 1827033) (lf 129756466258002) (lf 1827033) (lf 1827033)) (lf 3375485)) (node (node (lf 8781505959783715651726) (lf 9298140884738121613342) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131405666967755) (lf 9529729038) (lf 131405666967755) (lf 131405666967755)) (node (lf 1144046262788145326) (lf 15972810764) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 9150341744470226436112))) (node (node (node (lf 114910844559503) (lf 7379481339386699038744) (lf 114910844559503) (lf 114910844559503)) (node (lf 3825639465) (lf 7600959373956556062766) (lf 3825639465) (lf 3825639465)) (node (lf 135804653068499) (lf 134151224377370) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204713140411) (lf 137449289236506) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 85837127663781805736280084) (lf 7527055294175667142684) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685107357) (lf 8855419042361449857082) (lf 12685107357) (lf 12685107357)) (node (lf 6241869909) (lf 1157540564364312618) (lf 6241869909) (lf 6241869909)) (node (lf 3490077) (lf 16510713974) (lf 3490077) (lf 3490077))) (node (node (lf 1400875) (lf 6862972508620426952734) (lf 1400875) (lf 1400875)) (node (lf 126457663258823) (lf 10805583892) (lf 126457663258823) (lf 126457663258823)) (node (lf 16577847527) (lf 141304023318650) (lf 16577847527) (lf 16577847527)) (lf 6420151563962208682000)) (node (node (lf 11879686289) (lf 7896026211044618059816) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092566125297806) (lf 1071945231530573838) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16443662515) (lf 93468018163726) (lf 16443662515) (lf 16443662515)) (lf 8043564121643404345360))) (node (node (node (lf 47832447000599) (lf 8855337958876459368472) (lf 47832447000599) (lf 47832447000599)) (node (lf 1531963) (lf 9150566940944269787182) (lf 1531963) (lf 1531963)) (node (lf 5973401673) (lf 13288874054) (lf 5973401673) (lf 5973401673)) (node (lf 139105067245757) (lf 1108019659087462426) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 86441664369572614550798350) (lf 8043618171436002656284) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8523341871) (lf 9150548940839411433544) (lf 8523341871) (lf 8523341871)) (node (lf 14832803997) (lf 1071954578654478386) (lf 14832803997) (lf 14832803997)) (node (lf 3506497) (lf 1098976176753754150) (lf 3506497) (lf 3506497))) (node (node (lf 130304812884139) (lf 8855256897381701435422) (lf 130304812884139) (lf 130304812884139)) (node (lf 6040436811) (lf 115459526115336) (lf 6040436811) (lf 6040436811)) (node (lf 8120770601) (lf 163848) (lf 8120770601) (lf 8120770601)) (lf 6641530507245635469328)) (node (node (lf 133053390684339) (lf 9150485872852442087464) (lf 133053390684339) (lf 133053390684339)) (node (lf 14027432081) (lf 93469293232148) (lf 14027432081) (lf 14027432081)) (node (lf 1117027414004367540) (lf 891797393312530452) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 9150503874056812068880)))) (node (node (node (node (lf 42334217805837) (lf 7526974227183351070744) (lf 42334217805837) (lf 42334217805837)) (node (lf 65425170161687) (lf 9371927866530652176424) (lf 65425170161687) (lf 65425170161687)) (node (lf 51132995624981) (lf 1157536164975558678) (lf 51132995624981) (lf 51132995624981)) (node (lf 140204310421687) (lf 93468555034646) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 84628054252200188107194376) (lf 6862900449926877265948) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 105015911276715) (lf 8855401025763917086774) (lf 105015911276715) (lf 105015911276715)) (node (lf 67626341195803) (lf 17249026170) (lf 67626341195803) (lf 67626341195803)) (node (lf 9445881521099733975230) (lf 108863597101106) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1319069) (lf 9298122869240100470812) (lf 1319069) (lf 1319069)) (node (lf 1548473) (lf 9371927887421373104206) (lf 1548473) (lf 1548473)) (node (lf 17114587351) (lf 1157562556476244038) (lf 17114587351) (lf 17114587351)) (lf 3490145)) (node (node (lf 131403519221903) (lf 7896134291938117009438) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695823) (lf 111061479538700) (lf 1695823) (lf 1695823)) (node (lf 132507192058063) (lf 1108016358136594440) (lf 132507192058063) (lf 132507192058063)) (lf 7600770206279531741200))) (node (node (node (lf 95668115996815) (lf 9297870665461944008728) (lf 95668115996815) (lf 95668115996815)) (node (lf 105015642742935) (lf 7600878309163263246382) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426781003799) (lf 801729254693158938) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445854497302812229816) (lf 8781596017478249103382) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 102265185861787) (lf 8043537106642709839900) (lf 102265185861787) (lf 102265185861787)) (node (lf 4094124085) (lf 7896134307331279798330) (lf 4094124085) (lf 4094124085)) (node (lf 122610245001371) (lf 141303620091942) (lf 122610245001371) (lf 122610245001371)) (node (lf 3547567) (lf 15839346762) (lf 3547567) (lf 3547567))) (node (node (lf 126456052383911) (lf 8043537107742221467678) (lf 126456052383911) (lf 126456052383911)) (node (lf 1630279) (lf 9372062999808240975958) (lf 1630279) (lf 1630279)) (node (lf 1810649) (lf 134154512769106) (lf 1810649) (lf 1810649)) (lf 3473789)) (node (node (lf 3288719405) (lf 7600842277067709333544) (lf 3288719405) (lf 3288719405)) (node (lf 131405666967695) (lf 747686058359308302) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192107217) (lf 9529622542) (lf 132507192107217) (lf 132507192107217)) (lf 7379472327789397770256))) (node (node (node (lf 114361021759633) (lf 7896017195049270280216) (lf 114361021759633) (lf 114361021759633)) (node (lf 8120639513) (lf 7822347324439237607470) (lf 8120639513) (lf 8120639513)) (node (lf 135804116164759) (lf 1125988427864424474) (lf 135804116164759) (lf 135804116164759)) (node (lf 138005018534075) (lf 8781397861293667696666) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 990895282853224602) (lf 6862999529118679597084) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 16980091061) (lf 9150666026733141884986) (lf 16980091061) (lf 16980091061)) (node (lf 6241820749) (lf 134151828414506) (lf 6241820749) (lf 6241820749)) (node (lf 3522847) (lf 137454926381166) (lf 3522847) (lf 3522847))) (node (node (lf 3892690987) (lf 7895990176750040891422) (lf 3892690987) (lf 3892690987)) (node (lf 48933166964745) (lf 10804625416) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781927) (lf 1126030759531855982) (lf 16577781927) (lf 16577781927)) (lf 7526956208386795044880)) (node (node (lf 16174686353) (lf 7379535391378320605224) (lf 16174686353) (lf 16174686353)) (node (lf 5436465225) (lf 1107974028549603342) (lf 5436465225) (lf 5436465225)) (node (lf 16846315731) (lf 115458251046926) (lf 16846315731) (lf 16846315731)) (lf 7527091316375616405520))) (node (node (node (lf 47282624069655) (lf 9371873814539030609944) (lf 47282624069655) (lf 47282624069655)) (node (lf 34638576115755) (lf 9372062977818008420398) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973286937) (lf 17248632906) (lf 5973286937) (lf 5973286937)) (node (lf 9445872513900345131196) (lf 111061815083046) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 122606218076311) (lf 9371783744745506291740) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819325087) (lf 9150566955237920948296) (lf 12819325087) (lf 12819325087)) (node (lf 1826911) (lf 1107983375673507890) (lf 1826911) (lf 1826911)) (node (lf 3391821) (lf 134156257640486) (lf 3391821) (lf 3391821))) (node (node (lf 129754989961386) (lf 7379535385880762466334) (lf 129754989961386) (lf 129754989961386)) (node (lf 13826097355) (lf 135250735710216) (lf 13826097355) (lf 13826097355)) (node (lf 139104127393965) (lf 11408850952) (lf 139104127393965) (lf 139104127393965)) (lf 7526974222785304559632)) (node (node (lf 11363464596172608782356) (lf 7896134297435675148328) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 8855378520966094717072) (lf 111061479538708) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 69827109511255) (lf 13288128532) (lf 69827109511255) (lf 69827109511255)) (lf 8043708236831480463376)))) (node (node (node (node (lf 41784394874893) (lf 9371648634557661675544) (lf 41784394874893) (lf 41784394874893)) (node (lf 101717107957927) (lf 9372062974519473537064) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564368595) (lf 141303083089942) (lf 14564368595) (lf 14564368595)) (node (lf 140204310192311) (lf 115458787917846) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118759605141657) (lf 7822131141761518780444) (lf 118759605141657) (lf 118759605141657)) (node (lf 138001528610987) (lf 8855419040162426601526) (lf 138001528610987) (lf 138001528610987)) (node (lf 67626072629275) (lf 1157522971909570598) (lf 67626072629275) (lf 67626072629275)) (node (lf 1056895) (lf 130853829984306) (lf 1056895) (lf 1056895))) (node (node (lf 30239724216359) (lf 9298140883638609985564) (lf 30239724216359) (lf 30239724216359)) (node (lf 1515697) (lf 9372062995410194464846) (lf 1515697) (lf 1515697)) (node (lf 17114587295) (lf 1071967772794011722) (lf 17114587295) (lf 17114587295)) (lf 3457393)) (node (node (lf 105015105904783) (lf 7896161313535881281566) (lf 105015105904783) (lf 105015105904783)) (node (lf 61028197556295) (lf 17248911372) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507191861423) (lf 10334978060) (lf 132507191861423) (lf 132507191861423)) (lf 8855148803294062952464))) (node (node (node (lf 113261375897743) (lf 7895963151853741735960) (lf 113261375897743) (lf 113261375897743)) (node (lf 7010591510958326464662) (lf 9150404811357684154414) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151126) (lf 909815645750247450) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69827377979483) (lf 97866870046746) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 119859250970779) (lf 7379472334386467536924) (lf 119859250970779) (lf 119859250970779)) (node (lf 4094074925) (lf 9298086856935755857978) (lf 4094074925) (lf 4094074925)) (node (lf 138003407855771) (lf 1157562554328760358) (lf 138003407855771) (lf 138003407855771)) (node (lf 3522833) (lf 137452510462026) (lf 3522833) (lf 3522833))) (node (node (lf 31338833174537) (lf 6420241643651337650206) (lf 31338833174537) (lf 31338833174537)) (node (lf 5771952199) (lf 9372026973210245202010) (lf 5771952199) (lf 5771952199)) (node (lf 1777873) (lf 1126015366369067090) (lf 1777873) (lf 1777873)) (lf 3383707)) (node (node (lf 3288670225) (lf 8855220874082240544808) (lf 3288670225) (lf 3288670225)) (node (lf 122609439694991) (lf 1157522970298957838) (lf 122609439694991) (lf 122609439694991)) (node (lf 1153054011731837136) (lf 7453160223793056235534) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 9150359758868735950864))) (node (node (node (lf 46732801187861) (lf 7896026202248525037592) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622839) (lf 9150512897748741242926) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061571270) (lf 11409825834) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135045111048782010) (lf 7453376403172240179226) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 34636696870935) (lf 8043600157037493141532) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228341815) (lf 9150512912042392404040) (lf 4228341815) (lf 4228341815)) (node (lf 6241755165) (lf 1157562554597195818) (lf 6241755165) (lf 6241755165)) (node (lf 3391797) (lf 7748398214159633039398) (lf 3391797) (lf 3391797))) (node (node (lf 11678351531) (lf 6862999530218191224862) (lf 11678351531) (lf 11678351531)) (node (lf 14564270279) (lf 88520752545800) (lf 14564270279) (lf 14564270279)) (node (lf 925769) (lf 137455329353850) (lf 925769) (lf 925769)) (lf 8043465042451602014224)) (node (node (lf 3624304691) (lf 8043618178033072422952) (lf 3624304691) (lf 3624304691)) (node (lf 5436416017) (lf 88520752545812) (lf 5436416017) (lf 5436416017)) (node (lf 139104664576213) (lf 135249460641806) (lf 139104664576213) (lf 139104664576213)) (lf 7896044212248988041232))) (node (node (node (lf 117658348617879) (lf 8855401009271242670104) (lf 117658348617879) (lf 117658348617879)) (node (lf 32439015923739) (lf 8043618185729653817398) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885015) (lf 2105580) (lf 16711885015) (lf 16711885015)) (node (lf 2089087) (lf 16375922726) (lf 2089087) (lf 2089087))) (node (node (lf 122606218043535) (lf 7896107269240841109532) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325175) (lf 9298276015816687157320) (lf 17114325175) (lf 17114325175)) (node (lf 6376087583) (lf 1157536168196784198) (lf 6376087583) (lf 6376087583)) (node (lf 3391829) (lf 1099009162371514410) (lf 3391829) (lf 3391829))) (node (node (lf 34637770743847) (lf 7896044219945569435678) (lf 34637770743847) (lf 34637770743847)) (node (lf 44535388921869) (lf 10804690956) (lf 44535388921869) (lf 44535388921869)) (node (lf 138554371571884) (lf 14093533192) (lf 138554371571884) (lf 138554371571884)) (lf 8043483056850111528976)) (node (node (lf 1098981675520925874) (lf 9298086847040151207976) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 5772050515) (lf 130852689133588) (lf 5772050515) (lf 5772050515)) (node (lf 69277286588502) (lf 15972810772) (lf 69277286588502) (lf 69277286588502)) (lf 9298113855443775946768))))))
set_option maxRecDepth 524288 in
private def p36730 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1aac3538323062a08fc12085c90aaa11743114d079a0e34c42198d4a9fdb12642014f458ade286a4f9c56b13e52c1667c8f4519752c0e0d881628d7f1adc35f49f58d4e1aac58286ad16060c9c191856b029a27d27f5c21315551b3636687330d851c7e359871e9fd315647f3c14d026d3f9635686a90ab215ec6a58219195d1bd639086f49fc70c9c19181449fc3127c68d4fdf8e661cc27eec5cd1e513f6e39487348d971adc3654aad864e0c8c2a6855902892aae35386ab155a1ab45554fd99ac233641408cf49faf0a8c0f54fd5863a0c5447082ae9f7b175c7de4fd38bb20a9c0f84fd199a235140c18cae9f9f345c1cf8d589f9b0a9c05b4fcb8aa20d4a7e4c0f301713f1e2a785a89f8b00e47e1c5451f830ca419380569f7f036405c4fbd8d521a9c32c84bf11c13eee1738d449f73126420042e78d5a1aa42bc424b85ce092c18548c7839a053245ec8bd057a0ae446348bd917a0b1c47a462b8a661a9c3154fb7862a14cc0834fb388fa3eca7cbc52b1f2e10727dac52b0d063e443874fb387ca0d0c1b04fb1838e04a40a54faf9f263dca7d1cfa309893eb6013802510493eae2e5854c8b8f1ab42e34be997d22f941954fa9905a008c4284fa78dd20c2a7d2c07110b53e8e205840d0bae13224c5c371072925464c58027004a25424c5c98b0046293a7c9cf93061518ae2d583d08c4f189c2a5862a9f4317540f74f9f8502078a7cec6b70e351c9e35887269f3714ac36687330e213e6608b84f301ad3e5e38886ff8e661bfa38bc6b50e2e14aa7caceb1086a3b1a7c9c6e71f231cfc39e4f8f86e213127c6cec909363afa36fc7330dbd3e2e2448638992f0a6c1158b898bb207c25c3cb89170e0caa64acc95192e0caa7c4c119013a15041954f878ba215327c2c5590a993e0e16981cd0655040608a810097db2fac5f6832a9f03045408c88209eff326464d832a813b046404e4f7d822a0bdc0804f7b8aa215327bcc54f0a993dde344854f0c591b9639f86e49eeb0a940b14f738d3e141c3434f718d3e1a1a7b7c5d50a991c1e39f87068df31cfc37c4f6d8a9e18a2590c6ad0d521a9c590858716353d26193831d02f131462a28329064e014a4ebc6ad0d56278c4eb856913c12fc62e98f4891c331442ec854d11c230b25c8c18102ad238647086a90d4e31442ec865b04de1ab47b685af02f6055c62886a90d4e176432d82a50cb2123c1378b911ec62fc27b6cf6d072e31442ec86a90d4e1964247836f18ed3db67b688e10a9e314435486a70bb2196c1528659091e3dbc7af8f709ecb1ab43558f649ee33dc47b481229ee31ab4353817b0b5e0e5c1e08b7519ba06045ec4f6f91c21aa43538c510bb2196425d865b054a09bc3568ccf1ede05ec0c085af07822f2a7b7c157199d3db6470855118e53146470811d0d5a1aac35486a70a7614cc62885d10a9e196432d8f490b52188c312826f098a0e5c21682070776078c1a08ce29e8311540424c51862a238435686a90d4e0c746288f410b5216bc2a5817b0cb60aac0ac857b024e084c6a54f6982822de27a0cc5111c21aa435383971e82197432c826f0bae3da45528d3d18aa344c1dd8d291ed7126c1b74f41872e314408e83150646090447086ad0d523dac1dd83710af2341c7ac82131e813dae1cb8c5111c21aa4353853b0a6613142eb865b04de15342a88f69154a344a7b4caa51eb33d6419e4f678af2352a7acc35916f13d06092833d154f1ab4355856d0ade2a9a628c8e10d521a9c67c8cf50b9619642478f591e820e5c25d83bb18a233aa7acc8e10d521a9c67a85cb0cb2123c35585eb19f21ab42d4855119c63d6425d8f5f19d53d962b6856f16693d6629d8533084e13127a0cce71e7f0e5c1b74c5199c62dd6219834091c31aa43538f3f0cb2172c2e885d70bb2238469c4aa58426078a470c8e119ea084c6ae48e19aa20c5408e83230482357447084031eb2349424d8c5091c30c7408e853b06522dd41bc837b01ae2a944708c50954b1aac3538aa10bee2a92470c6ad0d560c9c18a83fb1e8217dc55388e10b0e029451f8971006a06c27a0c6a706662a4a5bacc2d023a0c8c193814b1a4a2dd424d814113a13cfe79f8f410a9a172c2ec8cf49eb717642a64f418d521a9c2a5865b1e8232141528c631e8709bc78c4f419e7e33d42a58f409e7f3d0c24786ab0d52076c7ad854b1ec23cfc69c4f63818602ba546c58b0b0e2a327b0c54b0d561aa420084130bd63232555c55d15553d7e21984029eb73d0c2a685cb1eb53d7635686ab0d4e2ab45538585151d3d6e29d8533098a3d6635686a91e9e351a7abc58515153d5635686a91e9d3d4e0c181529ea31ab43548d451e9f0e342bc4f4d8312049a7a5cd55073e344a7a4c6ab0d4e0c8c18a86230c4a115c11f4f438976123c7a14f478186019a7a2c21118493d0e63b86ad0d520db41be857918fd3d0635586a91e7f0c8c18e8f3d83fa17b279dc37d06d93ce60aa81650af6351279bc5fd14ed3cd62fd8b1e9e670e7c1b74f3184fe078a797c54106520c8c22a8f2d813e020a795c207024d3ca621385ea9e4f030c00f4f25989a348424d8d349e472c5c2c38b129e43188c11a84609e3f11542084f1d873e0d0278dc6ad0d4e06742d54f198306055a78bc183024d3c5635586a90d4e189c789c1e50bd93c4669a81831955) (ReplayFast.packedGroup 6 0xc7418a81f1048e03cc8064ffd9ffa31da806c0d9016d3ff635686a70b5e0e5c6658c7e968710b41a04afb968628642b78afa99b315142a0836099971ab4354857906fa0daa61accaf1a96084c6764a858d522aac53f863f15092e7e2198cea93eb191432189f496b3152c191831503e202fc079824696431aac35386af0ac2157450f4abf9fba351a514c6ad0d520dac1be85791a9d00ce0198a2919be332c61a849f0d5a1aa46688f3b0af128a635686a914522ae62bd816502a528a64918b9f02ad248e1938323063a0c5464a40338a7614cc264831d062a0ac40bd803319be332c61a849f1246335480a8abf14522ae255fccd50d561a9c2a28533079215541a28cdd0d022be42b18b40945340543538b210c822c5a491c6ad0d4e153c2a885af19ba331c1cb8b75199e3f7466c4033863a1ab43548327100a00cc29d853309920c7418a82b10a8a248c5148b9f1a8a060c80a8abf16b20f2255fc6a90d4e2ae4560863f157d2e7e1428c4894534034491c31d064e05d2019c327063a1ab4354900b02f61a9c2d78033100b05c42bd40338a760c7419480d70a66132418a82b10a8a0c9c0ba8395006620140a8892320363472491c8ef1ffa2ad2402c53b0a6613243549019144e28a480d863f1a5900ce29d831d0652035c29984c9062a0ac43538805173e00cc4918c4892b71a9c4fa8a730c8629323e8c5850fa200944ad501d8a8a14cc2a985590791406e624849f1a9d406662482851a9d405e2a2853320160f3a80ac58b0b121aba809cc4d093e3562808cc4d050a35623e3c7c70fd600a43ca47cfa01e1e7401487cea01f00940138958a01b1ab4354857b1a9d266e35686a7133a266c2c38952a017151429990050aa20f2a804ca4f15c6161c56e47e592a21f92803c0dd0061401635686a7064e0c542d785a90aa606a2801c10f00b6095404b5001800606f400887029f13177c2a64f4585b22e3279bc5110d3530e651f8f3714d118062c7856b0c012ff616e867a87d70fac272854889e713cc5c6c11701b12bf62ea84108e1b0b2433446e988fa14541f285488daf15642a881b08d7704341ea8029058714ac35d80f084970b0c35081b704961ba457e44a181da128438686d69703044c00984df01a52d2608782c50022034a57ec6a109b219aa402c5450a760c9c18e8175072a2012510c19b02c527d635486a70d562d243578327064605342b58a20924b12f422f46bd8e321af2024c1c307c2012245dc4e11e8a249433542e785ce1a9c2a2853b06520c9c18e80d9117627d457e80570f812d1622a807e95fb1ab43548afc91771aac3548323063a2d1445d42e7864e0c74173817096bb1384164866b019e249639c86cf8e321b3a47bc5c90a990b9e173831d0a760ca406c86ab0d520c8c46488f70ab215342e788ba91ef0c9c191831511ee173c151854d016e07c40b185550aa2091c07981b091ef1aac3548323063a22ee0fe83330be50b9e35586a9064e0c8c18e831511ee0b9c15785cf0a9a15642f5814516ba22ea374cfdf0dd122ee7f8853b063a0ca406b86af0d561a9c49288ba96b31ab43548559168f15ec65742e78b96153435788e10b961aac173853b063a0ca406b86a7064e0c8c18a8559155a2e345f680c311750b9e17388e10b963e1461842e7968e0b9c6244b47862a0c7447b82af168b173c35586a9066617aa47bc53b063a0ca406b86a7168a2d645a38b810a96058c5fe8c39185a22ae491892111ee02a44554c3986523edc01a832f069d248e4918989014a2b525fec53b063a0ca406b86ad0d5215e44928b9f8d521a9c493892111ee190c6a74b81968a1aac35481610bd62d7619988c896b31aa435385cb0cb52d1e29d85331fba131a5a2c31d064e05c47f88c7e96572cac5a28283050a330a5a2ccdf04fe33ea35bc6b70dad2cae61a8c59050230e2402c6ad0d5227d42c08804924b31245cf80c317f922ee492856b1175279635786ab0d4e2b6c2b589e49247029c05189b091930c9c18e888b85ce05e2402c6a7064e0c745cf81750f8320143c380170f812016009801511911abe35686a70a760ca418e86af01b2248a398c31d0a760ca406c46af8d4e1ab42a28329064e0c8c18e83150d5e01a402b8f89100a222c39889f500262d640448b8095fb16045cf4a1b86460c5411f855704851ac6358870108391cc635686a7065e0ccc57e8b2b168a2d72357c6a90d4e1ab45a382c909c21a7450d86af0e6219aa7fec017173d2d7635386ad0a8a0c9c1948057100a1504191809f16ba000c4454b458d5a1a9c2a083290646016c04f888a94371a9c356810f0d562d142a28329064e1b0c7fe888b08f2095c04a8057100a00047f98a1a9fff17242f54ffd8a820ca4191809e9ff7094c087847900b2024a7f7c1111fdd3f7635586a91fb91b1639486c48dd71bac18547038222025c02686b98d8a1ca435c46b58d6a1c0a7fcc18719651b8639f86e09f37043c05284ff1f360342364c7190d913fde6518cc70306342a7fac6ad0d561a9c5a28b01163e2cdc53b83390b12342a7a2c2c901a527ce35686a713e615a47a249f38d5a1a9c4f98afc9fe70c9c191814c9fe31ab4354857a8d771b4c38746b38d661aea386c6b70e191b4e39f86d29fb73f6c3804fef812e1b340694c1f983e33b419183150486352c10a8aaa9a63)) (q (ReplayFast.packedGroup 6 0x2f445ec8bbf14921a041408a4c92b700cc4028a81063a0c5415689b31582155c2a08533148e29f44ad8abf08be28cc521812b13ba1a044f28a1105022e7c67149dd8a8214cc22f86ad0d56344c67c8d3d184a0a0421a8ac913ba15ac5634a438a8214cc22f8c3915b6344c69e8c25086a290a4adc327062a06bc4ad8bd894fb00cc4028a81063a0c5415689b31582291c2ab86ad0a8214cc5248abf08be28cc53e86810b0e344c67c8d3d184a0a0421a8ac694fb155c35686a91e9e307a524c5450a660f445df82811575291e2ab85410a662f4453e8abf08be28ce079808494231aac35386af166e15ac50849b38066201418e8315055a0c9c0d58ac10d5a1aac5198adb1492291c2b58fe313652b6e14086ad0d523d3c676495b8a8214cc3408c39124a256a56cc0f3017d2afe25e901e95032014019831d062a0ac455f8a8115b633ac62482850a961ab43558ad903e204bc0968a49148e15ac4d94f67886a100a56cc55715b1312635686a91e9e3122675c5570ab2152c35585410a66342c6aa901119b207c4118812d08ce30844f289d7087629a42b58ac895b72cac0ab8abf0aae2a04595831d062a0ac40198ceb15b32aec35686a915b61a042c38ad90c7e2b3c7a8c3711ecd2b6e35586a70d5e157456d4ceb900a3d440194a7d9aaa1504299846714f92a06560803294d31ab435585410a662b5c2fc85f715022b1c1188466937729a44dd856b14cd30b621d834093c31ab43558ad70bf22a04096856513c12b0635686a91e9e353a55fc31d062a0ac440286ad0d560c9c19181ab157e2b041428c2c958328cc5248a470ad605144d94a33900a00cc519838d1fa12aee80a86ad0d4e2aec2c38ac0957f0c5418e82b11ab232fc79c8f1916563cac5434aa7877a2a2602b803a950f152c0f84a338d5a1aa42bc8fd093930c5419182410d5a1aa43538a4d149628cc31f8a4506e215e461a480598c6154c2a78033176a0f041bd89c9100a403405a8fc493a71ab435589d3154e2a1c2b58a88900b0f041bd853b0a66131c35686a9064e0c744028abe93930f041bd85530aa2153c18e8315055a40fc25e90391392303c65f8cbb1946327c10a8cea9393154c2a78551062a0c8c1208c111392411468b828119c541162a786ad0d4e16bc0bd904319d7153c2a885410a66117c2a98315064609043548aab13920a043208cf919d610cc54d50439aca33ec820c213024d40fe35686a70b5e05ec5958156950707840f985ed196d27262a986ad0d562a04541856b1fc62722608cb050426086460849d58abe27ba4e9c6ad0d56274c4ea8569139540ee2a88cd8806700cc81d502b99b240ac527503b8d5a1aa4193831d100a334281ac3290a820c8c819c09f00f940c654b8fd9939e15ac54c4033806631da60bcd2919fe1a9c2a08533205a305c233843b14d517ee2a285410a660c8c18a83c9205a119c1238c38806700cc7ec85450a660c9c18a85fb0aae15540d583c9206633648189035190a0e7c63950358d521a9c5318a610c7e0dba819c5570aaa1ab43558fe319b2321480a902ba06a161c4fd8b190ade2b7280ecf151aa127f64fd89fd0ad2279a50fc6ab0d4e27cc50f5019950215745414f399ab2060c65f4b2d99962f322fdc0331fb2406479c8559203a17ec8198b2d025640ac81d503d8d02164a81dcfcf145140e6079853b063a3fd65c680b6965b40742ac85410a660c8c18a902d007e119c61c8243025a33648188b2d0d023fd2818cfcf149d30e635586a71871293e35686ab14be29742b48a4e8bf7156435586a70a8214cc0bd902d007e119c81890330bf6336459690150d022c7c357856915c52cb62ac854b0d5a1aac6858c21087640e405a84111a6a12645758b2d0ad22cba81cc5590a961ab435581f1025a3fd481b8641158e2b242b589d6a06f1aa45078f6515e13fd64f98ff48bf71aac353831d062a0ab450d8a7d202a1a045558b1f0bf62c4253ecd0b184233c421d8281042a29f2819c5591e9640ca81ac6ab0d4e27cc58f50339996352a818c5330a82119c35686a71ab2359468b8fcf185210ec817cb110b0e2c2a79cc0331fb23ce480c4c39987240bc2fc85f7147540be35386ab18722aac2fd8a6aa05b03cc01f4f399fb2248c79c8fe320572c843408c84a0531abc53b856b1fc6271279ccfd9064e0c540d589231e723554815902916b209bc0ab502b8d5a1a9c191831d062a0ab41208cf9050229345238a330b0a332c61a50278666103a79ccfd9124640948138fe31e721a045904f39864e0c540d586ad0d5240a45ac826f1e7140a62478f3f2045409e7ec9025062a248c191831d055a09047f190271966327c340828113c9409e35686ab030633c4109828115022a0c2b589c8a04b35540c18cbaa04700fc05a900ca033152c35686ab0d521a9c193831517ba405c5e88bd9035e1a043578aad202a2c7c5ea85690bd62f34571832d0af12ab6357854b0d561a9c53b8a63073e2f0c2b58aad13893ff62b48a0c9fb33ff40bd85512016153c2a9892320323f640ab5021842633aa80fc54b0a8214cc20880bf01e6119a80dcd5d1fba34f27ecc6a90d4e1504299826f050227d47ec8b5919c633e4675845f08662cc65988641166540668058ffd02f6153c2a9853b0a66130c0ab8fd984de40347ee8fd8a01b152c194853b0646) (q (ReplayFast.packedGroup 6 0x26cc2b68f4b8ad62aca79cccfb042230a2676c31d062a0abc35686ab19da32fc64f8c3105064062676c21d02c52926524855a95370c5419182410d5235646598d5519e234d410984331556312454d4ceb818602aa4eec315064609046858d171a26328c4ee8ce298c7049c65d4b359aaa10ec6104a49862a2ed4019831d0342058c52482ae965b2cb479c8d12965b33ac6764a49862a0c8c1208fe319b22b5c50fc3290a8a0c9c5244a0d891e12641bd8bc68bf71ab42fd46e38d5a1a9c8178a588bf7049c5468aaa843b05ec093403398c600cc19383150bf6153c2ab81ab141a153c2ab8555165a1a9c2a586a90cb60a9c4708cb31946076c10e8207046a18845648a1e843b155466c85571fc627cc65185f50d4e18f4355869d0a8214cc31389d3085a11841758069043a1b8c37987450d06141c1a04b2d8d4e152c354865b054e23846598ca30cb2123c25d8f33194d283619383150bf6155c2a781ab0aaa1a9c2a586a90066196c32c86ab0a8a1504299831d0556130425f83c9141a40b4540ca1b08c2189a506cbd117862f1c1cf8b2c8bf700cc2fd8a81141a2ed2582ca8b0bf22c3257dc6ad0d562cd42fc8a96941b15642a08533160a117c353854b0d52154c32c848f0d5633646688afb1e9604bc09589f313a617f45064f4b8ab22e7c118812d1e2233ac79ccd03086e304a788c9f31376161c60f4ceb886610ec60d4c1f8d5a307a57dc6a70a961aa432d8659054e2c14299853b098a1ab47a886a70a961aa432d82a704de2bea668cd551a163d7c69a4c1184620212582c6a70a961aa432d82a70ab2154c32c826f0a8a14cc25d83c915f72a9c563c3290a660c9c1918315007e04141188ac6954f05ec0ab4a818bf615642a986a70a961aa40198659091e196c2a28533063a0c5415584c1016a12fc1e48fc517b22f0c402cf5f179517ee353854b0d5200cc32c865b0652151429d8533064e0c544028a81035617ec57d82a7160a2a9c2624b058d4e152c354865b054e238432c84bb194e2c145dfc54b065214cc18a803f020a11545dcc40d166f0cc41a64b058d4e152c35486591603123c79f4afb864e0c540d58323063a090415580b5007e3f8c1a2834914662b5e49289d28bf71a9c2a586a90cb619642478a8115ae17ec15388e11976328c7998afb194d17ee193831503561ab42a2853306460c7412082ab09820f24816892515562a342fd8a371e9634a256bc323062a32cc6aa88e11f7a0a9c69a8241080610b421b8a3318412a06353854b0d521964247865b0aa22a0415388e11976328c56b8afb89763d7c6554ad78d4e152c354865b054e238432c853b0a661314556cfdd196d2a062a886a70a961aa432c865b0a8214cc191831d062a090415580b5097e33647f1845f13a60214492cc11181e2c1410a8c9e900b1a9c2a586a900661964247865b064e0c8c18a81a917722f644708fbd09820a9c5e58bc7202e402c1208bbf17a2084c2018183155a17dc7ae4033806620144924a1f8d5a33647f18b3713e6161c60f49b393e61ab4355895b0c82275c56b856f1561256e35686ab0d522bea492c6ad0d523d3c6684805900a00cc2a085331502256c49285590aae26cc118812d08ce2afc66c8ac119d62c044f9863f0d02287c81b4ced9a7a10d46124ceb8a6615042338d0b1aaa34d44f98433206e312631f8402983f282c7b28aec936724942ab85591502201401989b319b22e7c0958c1f157e28cc5608c4919d6123c580cced13e61a0450fcd3d184a10d468949f38d561a9c35789f3143e15b45804ced94221a042018d3c99d70ca429d831d06f600d47df4c498d56342c6aa8d3513a610cc5088a0d8bf228347b28aee983f0ca42a0853b0a660c7422f8467097a03cc7df4b9f864e0c8c563c14d026126ce49285570ab22a0440280330d4e15142a08533064e0c545ee8bd1035e2f641e88bc30d020dec25e8bcb08be10cc61c9015162124964ad8a81100a00cc35586a7064e0c540d589250aaa26cc5ee8bd117722f640c186810d5e157453b49b38aaa0ef4811837a924b0c9c18a880503562a044ad8033124a2ed47f189b3040e08d43108abf158e31cc59bc9bb15b7049c564cc0f086a32aa4ddc6ad0d5626ea563cff71e2232140c19015181e29f621a83409367152c35586a70a8214cc31389b308c212f4523d02706f1270e2b5856d14a526f635486a7138a270c31f89bc937f29d44df856f14a124961938315100a06ac5408033065215141918925048e291c524c0f300ae00da523c6a70a8a15042998bdd17a22ee45ec83d11786060c340837b097a2f2c22f843314d524961938315100a06ac54080330d5a1a9c2a08533148e24944d98467149229f461c8d13184a2afc69e843514d6299c2c28340957f152c25e841094fb40947fb9015030630b46074a498a66150423386a91a1632cc6aa8c21087608645558a9b0c7e2a5425e84031a6924962a285410a662f445dc8bd907a2060c61c892506f5291e2a0853317ba3ce46b28c3908ce26ce079903492b72a044028033065215141938323062a256c2ac8555035609044d98aa714870c54191824117a22ee45ec8bbf13bb1a047f549b38aaa15642a0853317ba3ce46b283bd18720dec81684bd08c5256e18e8315055a2a0440280330d4e0c8c4d985571582256c09782432072) (ReplayFast.packedGroup 6 0xc545798af9163613245978b2117ba32fc7f183bd06ee2cec7978c2904322cf619789d2965f2bcc29d853300661cc458d84c915f215542a58323062a2f641de837716760ca429983151e5e04147e24b21965e0c9c1918681028a2c8258dc551064e0c541518b1b16052cbe019873115e62be42aa85510a9614ec2998323062a2f4458d84c9077a0ddc5978b3b848e115459d4b2f8e62152c7978b2f068e2cee199840c96371554151900c95f315542a8853b0a660c9c18a84c70546058c80681b095e71cc42aa85510066152c191831516362bcc208834708aa091c0f88fe3167632fc6b28af918512cee398854b08220d1c22a8b2f0aaa0c8c18a8247069200cc59d8bd9184a2efc4e981591fc92cee34089f2965f1cc42aa8323062a091c2a88cb31aaa30847f18af98432274a579c0330e6215442aa8b1b0d561a9c579837b068a0ef45ee8bd117b22f2c5d68681093a1abc5a0856915f12bce1938323063a0c5464a80330e6215442aa8b1b15e6324a58dc327062a0a8c0b18b5903612bce5798b090d023f8c5704b0995fa3f846224afd893a12646204af38e622a862a88c8493a31ab43558aa1153e15ac4e84ae18d561a9c3578b410ad6285a542c6ad0d5617f42fc8b2f167628541a3856d15ed290e5218bdc93eb2a144fa8aa295830c541918241124a2aac299854108c61aac5608d651a8230a421b8afb153215ac7f189ce95832aac35686811a7a34a424c8af3153d2a8e3548aab150a19045514a8795561aac24c8aa10bee100a4adc6ad0d521abc59e8641159d232635686a90d5e18fc58d47318066152c35586a90d4e1cc432d826f054a0aa44708a83193d1cc6019873112b60a8c543820702c605ec67680330e622ed479c895b05462a1c3108bcd05462a1c3108cd91fc6058c2a786a90a8a14cc4f98f51136619042c28a47079200d446480be948f27fc2b68ae092b7256c6394a098a96291a4dec6ab1379256e5da80330e623ce4504854f12b62bf42168ac1161234b257ec53b0a662bf456084c892b71cc40198bb514123ce4194853b0a660c544ad84c91a8a188422b8405150e041478886ab0a961aa42f58d469e231ab435485790af60dc40ac803e9a8b1aac35383290a660c543138235020a23264648caf9eaa32ba464c6a70d56189c103821d02be23241b8803e9a070e5c01f4bcd976a00cc3988f390a9e152c80e8cd91fc61aac4eac9d513652b6e35589d5183d256e504854b081e256c199837892b7282479c8afd0c422a1c2168cd91fc6153c35686a915b605642bd8d45068227cc2c2895b18b92b6e2a28f390a9e14cc1e483150652282457e8457020a00fa504c6ab0a7614cc2638a091a2e340c61e849d1fc633645e64a098a6614ec2638f390d561a9c5048d4115b610b421a8627046a30a256dc54f16122b6c6964b099f9e0d02579c587024d282666c8fe30a9e15042998a09085a18842308af316120d044f98f11073e161468d8c41093a3172788cd351e4a100a584c3290a820c8c1bd803520652bce5658adb9ec20dea4dec9bd138626fa565c3290a8a14cc19383c91511282666c8fe30d561a9c3138207046a28240b18a4902f62b6a504c6a70d56189c11a82070a9e28245648fd1024e2b2c62e858713e52b2e4f9858712b718fc4ad4a098d4e1aac31382070a9e1ab43548acb14123fac7884a099a6a313424e8f6514112bae35686a720112b3635486a7161e2c4431f8b0895971aa43538af315d618fc5784a498d521a9c52489f5159a18fc5654fd19a6a10d46104f399e7206842ad4f399fa2058c1518f390ab52a0635686a71aaa34a469e839f09322a0279cc5330a76131c35686ab0d4e16bc7f18cd9072e3ce468b8d03187a12745e64f398a6614ec2638ff71fc63ce2812cc5d15ee15b450a502389320dba80fcb7519553fde6b28b751a813f462a58fd108223fdc2ad50198d02192a7fbc6ad0d4e14ec29981a10b5e058c1e082a309913f462ad8533085a1ab435586a70a76068481d8fe30b5e058c1cb83c1054613241a08d1719fe30f424f8bcc9e731aac4f98f390c7e27544ad4f398d562f3662e89d58aba15844ea4b31893e0dba55fc56f16312a067918a5a94931aa43538b311589286e7aa8bcc8e6300cc5da8a4914362a043988d03157e03cc79c4abf9a06345c67186ad0d5614ec299831d062a0abc2638c0b18791cc650d8a810d5a1aac35486a7157e03cc7e88627040e1cc47e180b7006e3fae0ac817b0af6049c6574fd181e610b47e18fbf80723d861cb83409e731cc405c848f1ec12afe50d854f0d561a9c29d8533098e2afc1038627085a248c79c8341072e0e7c1bd8d1b18d6310279ccc4d1a6a31ae24e840298bb1ab43558af5167615bc5094abf863a0c54157816302f614cc29d84c70d5a1aac55f8127193e32ac6188c0b893a0a0c5678c078aba2b4255fc31d062a0abc0b1817b19d92a0635586a70a8214cc5404a1b8d561a9c6038fe319b2286c313845713a62afc62e4b4782b22d1a4dfc6ad0d5626fa55fcc6b0422302a50dc54f0a8a14cc3108a1b157e03cc1e48fc4980f1aac353831d062a0abc0b1817b180e189c1038ced024e3ce2676c127197d301e18e8315055e188422b8ced180e32fc79ccc9f1f7e30c2603c315063a0abc79c8c6b0422301c7dfc2831ea31aac7f18cd913ae)))) (q (q (ReplayFast.packedGroup 6 0x153c0d88cd91fc61cfc0298fe319b200cc2a7873d0312321239fc6ab13691cf60108315064e06c4299854507a21ab43558cb314ba2bac4f981c10d3b161c55f41c18d5a1aac4fe40538ab61f3418a832304821504299845f006600842a586a90d4e0c9c02981a9201640140e0865b100a270c4de8687030230e44e4828119f11a1e5ac8cdc84131ab435590308383152c35486a7063a0c5415682ab09821962029c5830f9a0c5419182410a961aa4353869d100a26f402981630cb616944e18cd91fc627cc4e989b30bfa140c1758b531a2633e434382090e7a1cfc37389eb067228ec1398641061607044f84a3b8d563d2c4eb49eb93661aac3548a470c8227664ec856b1579270e68b8af31ac9014e40289bd0f9a014c1548fd4937b2eb465d4053900a014c03489eb0b061f3418a832304821ab4354869d063a0abc0508cd91fc627cc4e985fd0a060bac5a98d650d0e1d0c38c86d501da26f44dfc159176926f635589bf137a270c05a892a900b3364402405393d61f3418a832304821504299845f00660084194892502122cb40198021065215141938a3b12d61694545802500a61f6a4f5c03300421ab435385450a6605ec2d7815f13a32b5c1e549c18d5627aa402cfe30a8214cc22f8ada8f9b20142a789c11fc627443e64a5d99460e9c65949d198e600cc1d38c848f9b00cc5e68021062a0c9c0d885330a8a0f4450a405580420ca42a2832714b2255c01280550f9927060198021062a0c9c402854f036214cc2a283d10a762c840b182a3098e0dec44589c10c423f8c4e88a14938300cc402854f0a66151401083d10a762c8418a83270362058c15184c706f6222c2a586ab0d4e189c78a89c1046a297452d8b091ac1297652e8d0b0312328a52ecac903123f42445cb3b1116342a50ac6ad0d56297452f856b136d2746299853b098e151401083d10d5a1a9c4e88ca3196632ac65f83a715fa3c8a4e8c5330a8a00841e881891a163c9469089d10742047c4fc49c18a66151401083d10d561a9c313823513822cec37149c1865200847db8c4d1e4a308406e89a2900b201450a855b006632ec66e8181064e0c5401081a90d5640ec7f189b5937e270c4e08569136928564028d13006600842a2853b0a660c9c18a8b211aca28541e881b102c60a8c263837b150128564028b211aca32ec355903b1fc627545908d651a7a1aac29d85330546131c62a8f69093a27ae62e8a150ad227aa5dfc2a303e1294e35486a70a7614cc5888b0f159a190426382a3156d20162a0853308be00cc0108327062a20140d48a53179a2efc61c82070a661514019802107a21ab43538a5914ce29ac2c2812719652f365e68181031233525e6cff919352efe35686a9167a2ed62bd8d06975b328c2198caa96b3333c2198cc6967b0c9c18e817096770e941d38cfe9643152c35486a716370a9432d4aef84322dd460d4aed994608646094805864e00cc0108315100a06c4529c5410a66117c81d8aed15de294a50ec6411439294e1938323028a294a576c327064605145768aef98fa10cc6394aed8d5a1aac5768aef0ad627a2579c4331a812b2e68584331a69294e3558c1f1eca3ff2506c98f14a6008c3f44805900a057a445c3a11a412016299803300421ab435385450e630c9c18e855b0b5e28341e540338a961aa435387310aa615644458659091e00cc5e18bd1100a12ec7998bc6900b222c353854b0d5200cc398855717b215645e18659091e2012019c6a70a961aa444586590e6215642a9803303362bcc25d8aca95e71cc4353854b0d52222c32d80330cb214cc154853b098a066c0af8ad7864e0c74506cf5502f1222e445831d062a00cc3988bb50336058c157855706462834563ca1f048528363988bb50066066c5cf488b976a1cc42ac8553006615142998327063a066c0af816305462b1c1e48a0d06e2222a506c5450e62154c29985590066066c0b182a3158e0f2450487310066152c29d8533141a131c1518a8582c604bc0f84a0d8e62155c2ac85410a66117c2a986a70a8a2a145ee8bc317a20f445ec8bcb141a1a042198b32950b1cc4299803306520c540cd816305462e7c11881051f8600da398c0330a961aa435387310cb60a94541c2a911c2327c137854b0d561aa454147318e6215542a8854b0a7614cc191831515e609045218fe3150a2a8c206841106620d3456b83bd1466132256bc3150646090456b4aa38aaa0c541918241068e115456b4a859fc6155418a83230482154429d8533150a0ef41bd8377098e2a8c58d8d5519762c84597c9250bf52c860798fc49637155418a832304821ab45608681197e33ec10989d31eba0d1c2fb8f57152d2b062aa8315064609042a88cb319e2084c59e4a859fc6155418a83230482154429d853309862a1458d8d5519762b0451980f306923f1258dca85154614ec29984c30aaa0c5419182410aa22a1c65f8d5919f6084c56089d3068e28ca543c681150d2a8e2aa8315064609044f98aab068e28cc4924a87996633c469a8d2104262a1a542c53b0a66130c2aa86ab063a0c541578a851aca33e462a8b0912b60a0c568856b13bd2a1618e8315055e14ec29984c30aaa0c8c1208a85197e31646a08d2d19f6126c10989d0950b155418a832304822c245518a8515c12bce39885550066152c29d85330646) (ReplayFast.packedGroup 6 0x15bc2b58adc8f5f1ab43558b190ada2b7a343c9f30a8214cc191831508ce091c3d78ada80ab014c01980210d5a1aac353832900aa1a1c2a88555197635540c4873f068a28541d28d29025631447db87d1137d2016095888b14291a1e3e98053155a015434380330312014c7ee8d508d0f014c1fc854f2035015602a868712ba17d41918315048e014c22a815f0a9620145dc495d92ba30e2402c551006600842a2853315ae0f3a095c4bd06f501562fa8163006600841948323062a1a1c2a88a4f04822974659901500aa272409582a9068e3edc618899b01ba021460740558aa232cc1a2880500a929762fa8315064609042a880530066152c0c48aa319e21034109833113a5293e34385510bea00cc5908a4f196632fc4e48681068a27ca527c6870066062455049fd80a6152c35486a7137712ec32c493b89760aba343c68702bd1ebe2fe89d28e7b0cc420647319276008c3d746878066151401085330d5a1a9c2fa87308413050409240538412014c2ac8fe2841326ec39e803300a615642a88687179a008418a832703621554104873f142a0e9469489eb865e0dda104c9bb0e7a00cc02985590aa21a1c5e6820900420c5419381b10d561a9c4e289bf0d5a1aac2fb858514e9271635586a714c617dc52f49bf8d5e29dc2b589c4937700cc02985590aa21a1c5e68021062a0c9c0d883450e7d1a1e0298559064e0c8c0a280330042014c2ac8315064e15440d88163137e2a0c0298555062a156419189bf048226ec343803300420c9c2a881b1041210b41948541139230e465d81271e5a24924e4c6ab0d4e40540c48cbb197e1a043578b1f0ad628024dfc9bb0d0e00cc01080530ab20c5419385510362058c2aa853b0a662c8415184c706f626fc0c48a15074a34b4694868116122b824dfccbb1956329c65f84990d022b824ddc0530d0e00cc0108559062a0c9c2a881b102c608242168555064635546598d35086e30844dd824119e23f5410982a9155635640428ac1016a0ddc54349bb80a6154410485551aaa34d421b8c21006600842ac8315064e06c40b1842d0a961aac354832905463edc0428f131aa11a1e0298559064e0c8c1a28145006600840298559062a0c9c2a881b104121554343880503121cfa402c323062a32ec4f985fd0d02274c65f8f7504811a1e019802100a6156418a83270aa206c40b182090aaa1aac1918d551a6a27cc2fb85fd13a6090459082a3100a3564626849d204908260298559064e0c8c0a2803300a615642a88209179a008418a832703621a1c4aec3470e7d1a1e01980210ab20c541938551036226ea104c0530ab20c9c19181450d0e00cc01080530ab20c541938551036208241a3873d202a1cfa402c0530ab22c8457c473d9542014a104c687006600840298559062a0c9c2a881b10d5a1a9c104901514ce161453542098d0e00cc01080530ab20c541938551036215541918d55196626ec014873d048233c410982088e7b014c2a88d35006600842ac8315064e06c40b183290a7614cc59082a31ab2131c7db8c4d0d3b12744d1468780a615641938323028a00cc01080530ab20c5419385510362015452e8347154204ae57586ad0d5604ac4f94055868a0d2456d4053806600842a08533064e0c5402985530aae117c02a81af0d3a1a1c4da81870e7a0e9c6898c39025a1f4e66c873e8e7b00cc02985530aae1a744da80550d0e061c1938315004206bc299854507a215041b08a4e8d3b00cc02985530a6600842a0855708be0c9c18a8055035e1a740968b9e8d3b14cc2a280330042154c1e889fd0aae154c35686ab0d4e2c2c5888b0d0dc635542fc856b151604b44fb40558a8214cc029855708be00cc010854b0d5a1aa435383290a761cf432d8659055213147db8055137e014c2a985570a8214cc22f86a70a961aa439e865b055214ec32c84c5065200cc0108fb700aa26d43568c510d3a40543e887d3004a257234ec5330066008402985530d4e152c354873d0cb60aa429d8659098a155c2a0845f06523edc02a8b2d136a1a7409680848d3b14cc2a280330042154c1e886ad0d5640aa095c1c10d3a293a02ac5330a8a00cc010855307a20ddc02a812b13910156019802100aa3144402899700461fd239ec5330a8a00cc01080530aa60f442ab873d02c604ac53089c3136a33644d989f30b0a27aa530c0530e7a058c09585410a66155c22f8cd915b5297635686ab16162c342b589f6948f2c14588473d8a66014c2ab8545006600842a983d10d5a1aa439e8cd9136a26fc35686ab173e04b44f9873f202a161c5758abf038126d65658d548e7b150429980530aae117c2a280330042154c1e886ad0d521cf4097812b02b215ec4da89fd91160ddc4e4c32f15b526d635586a716222c3454585f91a951cf639e831d062a0abc2a0853300a6155c22f8545006600842a983d10f9a222c1bd8c51016a0154402c02700521e6a3e6c6a90d4e2c4458786e31a6a31246ac473d80a6152c5428b210a8214cc029855708be151401980210aa60f4435686a90a760a8c263837b11161f3439e81590af6341c5298d4e8e7b1504299845f0d521a9c39e8a6314c2296c31f89c28f9b14cc29d84c70a82117c35686ab0d4e05ec39e89c316122c545898b170bee161c6aa473d8dc6294c6ac405380a600cc0108315064e)) (q (ReplayFast.packedGroup 6 0x9047ea85fb0c5705ec0d88a330f3d17ee08e83a91faa0aa42a0853308be277454d8315064609042fd862b06f602d43e683a7148628cc59747cd823a27742a0853308be2a6c3158315064609043e68085165918ae08e8315064609042a0853308be00cc35685450c5628cc4928b2d0f3e2aac2c38a968bf704742a0853308be277454d8315064609042a283c912d633ec6b282130bf525ae29d85330986047454d8315064609045408a8718722aac80a873f0f992576019854d0b9e3232402c043005d0ea61d487d3806615342e48c8c875300cc35386ad1e360ea42d483970fa51fa665189bd06811cfe219902087530ea401986a70d5a1cfc2d5479f924a049a1d4c0330d4e1ab42d485ab03420ea415181610a8a14cc4e843a98752151435380330d5a16a429985ab03420f2c78d86ab0d521e7c5f887e9195620142e886230cb210b4497c48f080520160198bf1193e32ac61886ab0d5214ec299831d062a0abc65f84c7050612741bc895b15a215a45578cb7065a3ffa3fcc49d08011fa635380330d5a16a42d585450a6606841e583a91faa2b5c0b0479f8d4e00cc35685a9072e3c6c3cf87d3994632ec3e987d08fb7172c65b47d396ea32ac2e68cb68fa300cc2a6479f80661a9c35685ab07521cfe2a285a90a6606841e580330d4e1ab42d5817b1e36049c7aa8c34875300cc1d4869d8bb615321d4c0330d561a9c2a08533075217547908624875300cc78d86a70d5a16a41cb85ab065206847db85fd0e7e14cc29d84c7075234f46b28c55093a32ec2a28541064e0c8c0a5836116f205044e043a982f60ea42a0853308be021434e901f19451a76103821c87531504299845f0a76131c59683a91a7a35946128c5501ba1a7239fcbc317962dd45ec45fd8d521a9c2ec8b1a87532cb41918315048e150429984610bfa0ea480f45fd987a304c57680dd12d50ea65778126825f25ac01287da80673fcc0194055933a008c3fc40538d561a9c0298f351555014e2fb85fd151d00ce0198021064e0c5402a812f0aa606bc02983a90e7d014e09785590a66151401980210aa60f44029879f02560ea43e9479f863a0c543cf80550fa20ab409785590a66151401980210aa60f442ab86ab06523edc5958abb13ca35544f089d9005226142b5892e8f3f04bc2ac85330a8a00cc010855307a20ea43cf89fd0fa7222c0e0479f825e0ea41938055062a00cc0108553035e1cfc0978053075215642998545006600842a983d10aae0154194831d062a27cc0e0888b00521e7c80a812b202235547db82b114d2275c2b689768fa3014c2a586a90d4e0c7418a865b0cb212fc155479f998e0e9c66a470b840e09bc0f8412f864e0c5402a8033004206a4029854b025e15445e6879e825f014c193831500aa00cc01081a90a8a14cc097870b07a22f34402470b8e160c9c18a8055006600840d4854f19ba32ec0c087d2825f0c9c18a8055006600840d4812f179a1f4a097c0550066008480589fd025d1c2e2fa8327062a015401980210352014c2a5870b200a2f342ad879f8e7e0d1c39e470b864e0c5402a8033004206a480b870b0aa20d145e6873e8e1727f4385812e8e632e3405c470b80a610f625e8a08825f0c9c18a8055006600840d48329063a3edc1588cd90e7e10f4628812e887b337c0c08cbe825f1cfc35589b3025e15a42b68730825f26cc4f986ab0d521fa4506405580aa15642998545006600842a983d10aae0ea40978d131aaa0e9c0e0412f80aa014c1d485590a66151401980210aa60f442ab83290a820c8c4f981c1111604ac7db843d025e274c2fe8adb2066119a21ec3290066008402980550ab214cc2a2855307a20704445812b1f6e1ab439f8c51004e00a43cf87930ada1e221d4c55919b10156029803300420c9c18e831500aa06c42d285510752328c3858c9f087a07041d08ca713fa04ac65f82af186226cc14189d70ada28ea385c03300420c54193805503620ea42a88ca30b4a014c35586a906522c8481d8cbf13e607041d08ca702563edc3e889b318a21ebc2b685690e151ebe4d989f30d561aa43d747d18d5a1aa45a343a98066008418a832700aa06c42a783a90fa11ebe3d787e9947615ac32089f08fa3014c1fc901a875300cc0108315064e01540d8854f06460ea412080531f7a15442d286ab0d520ca418e843d13e607044e985f9042633ec67183a119ce04ac1578fb7136631443d7856d0e1728744f1443d8066008418a832700aa40ec0d843a980a600cc0108315064e01540d885510a9e16942a5853b06460c741d482a3025607c41238cd9038210f456d807b1fe910f64f980531f7a00cc35585f7087a275468b443d8d561aa41d083391a5a2acc3208afe8753152c1d481ef00a60c8c18e8fdd04090ea61d4803300420c54193805503621694029903b038215440bd86ad0d5205642bd843d06f6101479586ab0a961aa42f58323063a1a1e10281ec887b00cc2a586ab0d5210f40f285ed1a4a0e84687443d80a614ec7de8533099227cc01986ab13a617e468e83a11a2e30f424f9024875300cc0108315064e01540d885a500a63ef481d89f30382141c2a785510d0e01a41948fb70b060fe42a586ab0a7614cc56d84110bee13241b18c510f5e0ce41eb846f075210f437d87210e151ebe4c780250fd1070635681c10f5e) (q (ReplayFast.packedGroup 6 0x1b62384c7290e111c0639487008def1ccc37b452b8e3614aa389c7150a551c46389852a8e1f1c4429546ef8e1e14aa185c6ef06151bb6376830a81db043407640ef821a03ba025c113009503c608680f08fa71a9c79b47cd8d563e2a39fc6a917f90126089804880af046c02b40518236014206ac11701a9035e08b80d6821304540844105822a04122e2c6ad0b89170e35685c28b831ab42e045bf8d5a16fa04fc119013d026e08c809a8cfb1aa433e463b8d5618ea34dc6a70d3518e635586388c6f1aac31b46358d5618d2081c1150205041e08a81068d331a9c34c46978d4e1a5a34ac6a70d291a4e35386928cf71aa433d46798d5219e233bc6a90ced1bc616c8f988dcf0c2c2958f9d0de11b8e18582890dca1b9a2fdc6e706150f4e18586f30de10f360798038875315441e2835283670f4c29883cc835b06b418881b2865317342a6405380a631ca18ec19b007d03662e9854c80ab0dec05a803e80a71f4c35486a700a60ca402a85d71375015619480d900a601542fd83a90a8a14cc18e831512b632fa2fec3a716e90ca61d480530bfa0dec24787cd00aa1f6c3718cd100660ca41d38fab17a90ca61d480530bfa0ddc1bd87cd00aa1f6c37184c10a660c5419481070a82117c1a08b2d0fa2195c0b1808502521cfa371c6e31ab11f6e02a85fb0fb632fa3e6c5fd01b201542fd87df0f9a1f6e2fd80330fb615323efc7df197d17f606c85330a8a0ea41e883970bfa1f7c4c787d08fbf066c0b1831d062a266c15745fd8bf61fa206cc0330d3a17ec02a85fd197e0ea46ac80530a8a14cc06c83d10dc72f741d386e281b317f4019819b02c625ac2a6405380aa17ec1d480330a8a14cc1e488c911c2014c3e687df0f5e28a4696405391c217ec02a88c90a8a0ea429983c90d521a9c2a0845f01b21f7c37189b3055219740b1848f137a014c1b78d28937b15042a2812906c207024d9c0550a8a0ea429983c90bf6232447080d90fbe1b8c35386a90a76131432c898f8b963232371c5410a66117c35686ab1aca270c0298b0d0dc62c2c2b5812913ed03662a283a90a660f2419480d891c317ec02a88c9075200cc6ac87af075235542fe8acb11c22f44445834091c315141d485330792263c7928cd0919315141d48533079200cc2a08323062a32cc65d8ca7197e0e7c2fe824100a6117c3d7c5d70a99014e02986ab0d4e291a02ac3a90a8a14cc18e83150c7a01543d788c911c2256e4de82af02c605840cd83d106ee0e347a448c98bf632ba3d7c7af00aa17ec1d485450a660f2455687cd0fbe1aac354895b0d0234a41b788c90c7e157458e495b8d561a9c2a285410d5e2c7c2b4836115c51f7e445839f178d1ebe02a863d0bf60ea401985450a660c7418a8cb311c2256c4de82af02c6066c1e8837b0f5e101e203854c8f5f17ec1d48cb300aa23844ad863d063a0c544de82af02c6066c299854507a20ddc6288329020e2f446788c4d05061f7c59a808502520cbc4eb89b3038215b43d747df92fe2adc01287de937b0ea42a285330256266c1e8495b875233c431e86ab0a7614cc18e83151a4226f426482af189a404c1418c0712b526f61d48d210a8a14cc1e4898f17a2222c1b5837d1f75263e0198323062a25744ce824291c301542ed87d08f9b0ca42a280d9864e066c54440558f9a0ea42a28533131e23844de805502c6066c1e88377065e26fc340843313e62f2c09483a700a5015606c87cd11c226f4596898f0a8214cc22f863d0752151418e8315055e266c1e8837b06ee314419780b5010a01544dfcbd9074e3d6202ac6a70d0210cc4f98bcb02520e9c02a89c4937b03643e688e1131e1504299845f075215144df816303360f444de86a716220e9c50d49bf8a6618f41d48545063a0c5413782af13360f441bd848f0c9626f63408bd9136b0e9c1a0499b80660c8c18a819b158e25724c7c7cd01b21504299845f0c7a17ec1d486ab0d4e151429d832706460f24261898f133626d434084330d5e346c1cf8b1f0ad6053450049b59a520e7c7ac499d833640b24cdc545075214cc1e4863d063a0c545668a49111640541cf82af178e34a40cd8681182d263e29d85330c7a130c2a0845f137a329c1cf8acc8f9b03642a0853308be18f42fd83a9196634d44da87cd131e24bc524498f875215142998323063a0c54157898f0486100c247837b07a2066c50f498f875200cc2a2853312ba0f44497837a8f9b34d47f68d2081b300cc2a687cd11c203642a0853308be18f41d480330a8a173c4b5816303360f444c78b2d04623fcc09b498f8c7a2f541d38a5292d70ea401985450a7614cc15181e9098e0dec1e8895d833604e206cc5410a66117c31e83a900660ca42a2853b0792130c4ae8b2d046204e4042819b01b23eda4aec53b0a6618f426186a7159a29241cf82a31a522c243408b3291c31504299845f0bf60c9c1918cbb137a1a040a28a108f9b0ea4642479f833615340f481388bf71f4c2fd473f865e07022fdc5fb0c5700cc2a685cd19190366194853b063a0a8c06c80bc8bf71504299845f075204741938323062a17ec4ae82410e7e18ac0b1473f823a1504299845f075223844ee816302f6410c299853b11c2131c08e83150646090435686ab149227d439f8c551a7a302c67c45fb8a8214cc22f811d07520c9c191831512ba) (ReplayFast.packedGroup 6 0x11f4245808294e3123404e4a6f9f5619f2536c45d06a52976246863a94ab12ec1bc4a4d8ba23de2521c4e509d6103a019c03315751bce0198a5c8dd300cc52142a180660a821f5c03307d5152601986e8865700cc37942b580661522159c0330655080e159830d056908061018317040116fe2e285bf0396292e0b6815e947f00cc0af8135027205b412d832a947b123c1cb837a946b127432549898a7626ba4b7c0a511e925265258a4d0c7e29124a0c3bd06f5249628582f11f69248e17886849117142c17886e690231cf41a847d1914201ac40c46af912a01b440846ad920e264c0518ab48d5712fc05c46a9911e252405389408d4f1014262462b855205822ffc28502ad161610c81248abf24b44e7806d1075150622e82408a772b4c051891e8a6708c403e432781b605ec01f42e7897a0de20e0c63f131100ce0198c7e80a71a042ff40339eaa31dc0298033072e332a019c1c106aa00cc1a7405380a60b9a0e0cf5503821aac35486a70a7614cc19383f90a82157c64685cb1fe2196c32c85ed04de056426281f3054e0784661455f838205ec35686a9157115062a08922864f15041938a551a810c9e193855f1a721ab435486a70b9615e452486588ac7123c1b6455f80661eba193c5411eaa34b41938d248a8b176c0f84541924a18ac2a0863d1eaa14ec29984c30a8a126463e45458d5a1aac57b855d15e915067aa8c76864f00cc7d543238312048a18acfdf0e1d07060e087d085cf1aa43568b3d0af507060e08c8d0b9e157c69885c90b9a172c18a888b0d5a1aa42bc8b05071a0b9c29d853309861ab435485410b0e2bac1918aa9153e151431f84631aca30a421b86ae8647161c3568327064629b43408cbb1a52047c24c8145142515162c382ef0d5a1aa42a2853315522a3454f83cf09fa134c31f80210cca34b4397849b0da6316407780f312dd0c5601985630d561a9c81485850d5a0c8c2ec83150ba209042e586ab19ea357465b8213147e157451e46198552058a2c2c5850b9e358444585850baa173c3408d5c8b0b070401985851a6218641a889258d521ab419785788b0b222c0e086ad0d5624945378a350b0929be0e086a90d5a15e4019832f06a128d644586a90d5a15e40e0853b0a66117422a8aeb14da1a0451a838d1a52130c24c8a7094db32fc6b2821319f528d635486ad0af21aac29d85330c7e0e342618a6f0aba29b2492c88b03821aac35389250b92189c51a8cf51846084465b4a358d5a1aac2c2ca3f147a161451b83430ad228d2492c5410a6624943408c3908c629567ee8d60924b2494631486190c201b44b746198c32295422a85dc95d734f43408d4094eb0a8c0b14a558a8214cc19183150486176c231488b960a32122afc0330ac50706582855f0a8a14cc7aa83c90a820c9c1918a5517a2222c1b0814d038129562a28b050a663d541e48fc10075157e7aa8545160a14cc1e485410abe0d8452a45639fe604d22afc545160a14cc7aa83c90d5a1aac2af856314ea405458c4a558d5a1a9c575901514a2161452a4b0580661ab435385aa9603169c34d4aff84be18e257ec4e309912bee01a8af295f306b40d781c7026d2bce180810695df175c25f840e95db3d0c0f74ae3807e2b8601c8adf8392015a4dfc17b137d2b761cf836a95b710dc4ec4ad780fa2b36240809e959719a4564cfdf1f4d2b1e247840e958312fc50f4abf842a078a55ec105007d2aee16981c506552ade2a8834e95672e6c5cc832a955f172c2f4865e955b0fb42e34aab88be01fa53bc43b14ed2a8e03e848108bd2a8606d80789537075c1fa85c6951f10dc544c21900f12a1e219833e950b0f9c1a74a839f261a12540c43714ef08644ec4a6b88261002530c43714c129a610381e294cf109c2074a61842a276252fc39f185929762eb840f081a110c52143b387662842529c65f0cb60bfc3e942498cc21964168867c848b09241878244949f09fc5524a49891e3cea2b7c56f0c05270e0bd89c2894313fc2504a47891e10b450f4a43894a12c42a44a3b8cbe19f4186869a9453109c2064a1f8bae104250ec3550669286e33f8604942b08640934a1186ba0d3a506c3e9079128260c38152940310a41ca833493fb1b5418549f7891e2b624fac39713851c4e0c081268df70eac37d871293e709bc05b49e58c0615bc09249e38bb23dea4f0c18102a527761ac833e93b3022403b49d781e600da4eac25b0485274e2a98faa85430a54150832a93a313d416e8b8c9393154c7ad49c5886610dc70d49c187ce27024e1c67f0b6127060ea85c6937f081c09c49bd885a0e5c1a949bb834e04d200ec043003926ce2ec899b846207c24c7c2311fa525ae2a88faa8d770bb435d495b8e2e1d0a36dc6db0dd923862ec82a703dd232658085b09177126c20147e987420d023efc5b50e3e1c4a3edc605080619fc247866089430434250473387be4002394c10f11751c8626a8f9a8e37043c5ae47199f5a3ea238ac47520051abe57d86ae8e1b1a8438646f384c23e0a068c10f01a1033e08780ce81a7043c06946838d3e1a0a342c69f0d0918c635186308ccf1a84333404d8226013204bc111012d024e0888092812b044404a466b8d4219aa332c6a10cc919a635086688b6b1a942da46d18de61b4236ac7190da91bee39086fa8db71c8436d46d98e42))))) (q (q (q (ReplayFast.packedGroup 6 0x294413472d8e2e1cac31846bf8c7a14d4189821b0d2e17d429e831b0cf6046c08a810b0a8e0c9408c85c71e963d244c087e115a621ac5688acf0d420b2412b847903861cb435f86cb07a6038c06f8f518092030c0494f4982360454085827504fa252405189ad135e1e747a489aa9e97046c0858117023223bc48f891d0efe206c48d827504fa3d26350825708f2070c1e9872d8e5a18c2656c91d014626b24fec0a309c226ba4a4c115022e046441980a31035086e29e831b0c7a19ec08d8115022e151c19288ab1e8618fc3f0821b1292070c5624949822e23bc29e831b0c7a19ec56984e1059204544c0850b05e21a7c0858547064a25241e987451ee217d44fe8ac58b8e2b3a4fec10b023221ac08d87e10a860c841f086e708f218e45684949822a260428582f1023221ac08d87e10d3e150c190810b049a095c1288a7f15a229e43708acf07c218e478985f50c262b0c7b88ac508da256a370c547064a171a10dc53d063618f433d8115022e22ac7a1863f11de2b4c16489810a160bc408d87e10d3e151c19285830b862b3c2c381c307c2252410d811910d6046c3f081151302042c1928313035606bc01089fd14fe04a44ef800104aa012e02586b30dd9086e29e831b0c7a19ec7a1863f0a8e0c942c185c3159e046c3f081c30b0e1a0408a8981022e23bc56984e10592142c178811910d61a7c0858313195a06c408e8f4913be04a453f806b049a17ec370821a9e93070c12a83d30e7619aa656c58302361f842a383250b862b3c0e1811711de0b2408c886b022a26040858021033627f40938cac93fb01ac12689fd01e13d0e08a81170c8a19044c4463f822a045c31f896f92de261a79dc31b064a05e279cc2331e6f17540f84f3584b2091a797ccab05693cb618185a30362155c34d4f25838a05e2791c487013d3c860cd81349e37061c2c84f1580f614640824f1384ca179c31d4f11839e015a6b2c42908560ad26b0c38d06f135760d081629ab33f2c1f58ab69aab08f46114d5186a20f941a94d4f85a607f26a5c2db038a05c26a3c37907c60dea6a2c5cb0cda197a6a0c5971a7b0f9c2e24d398546058269ac51f0d2d34c60cf8191056534b60f7825903e12c761f185d71486175c50f8b1d081d08be14d822f03e134a655d850f06f134960f4854c8a830c8408a8313023201f42a0807e9a431a247e34a978aa606742d649a5822a046454b89a500d621fa4d4c11502322a744d4806b1109347621b84029a3710b403f4d17822a0464416806f132d344e08a8119047a01f267dccfb1a01343e08d81150071342e08d81151a0f0ef401c4cff979212f45d54cfb897a30ea67cc37100712d1608a8119168933d61088ca099e3046c08a803699db1b143754ce78a160bc40774ce3826e150c29a85570ab2119a66fc5cf03d9272e1cb80388fab046c08c89cb10b200043ea4cdd86260c94190831b170d33660f281fc99ab097409b4cd184c2096409b4ccf85a60b5c2bf46a789c614343534ccb81e62b64663c0b7198713a45c646b9994a086460a417783da0b2c0f8417382e60c640bb446984ae11e404a86b900951196234852f08c932fe01182ed01e132ee1ee84d70e2132de12d8fb09967095c3184bd18bb62f440f88caf9efa0bdc0838451195d2f462ed82fd17a2041c657c513082132ae241847b06a1329e2968539079d328e1de8376950b309454285c4993f072c5968c25165526ee2a989ba9937155c7c34c9387820dda646c47f0c69321611b813898ff10d41ff4c7d88fa118a63bc3050a3e041a639c4e70cf5318e1f480569383154c4e04c5d8cf617c2626c4f11899316628886550d2d315618182f902c52eb617d8bac98a3197433085cb0cf9313655c867b05a20582624c51b188b0bfc34b4c418b5216c40e585c6987b0ddc1bd834f06a60fae28683ea987314645794c35862a19a2618c16102be0bd40e382b2985313bc5c64c2587e21712611c553034e04e2610c45d0105307e1c681789603146c5804c1b84ce01f260bc5590271304e044800e97b3066c2a98bd91441303e25d8a1e9817058c166815e980f063c0ea813497fb154c2d843eb88fa0faa149c16f052605825f8c38b06be0ad25eec55902c62f6609a815f05e6096c5e14bd582c62f0c0af4bd185fa01ec28c8108979b0bf428e81b3079e04242ac83e500f60d425e5c3a506dd2f1e020803a9787073416682b29773127c3254bb582622eb61798162973f30bc0618bea973702245bf4533822a04642994b79822a045c15180b696bb046c08a8b5296b30a942634b53833600da536c55514d92d1e15680b6967b046c08a811910e61d7401288309677176c2064b358af615f416b8b2f89e219e2596c3e70b3e072c2e24b2b8ab20d3a590c57f0af60fb42e24b1f8a32040a58ec47b1637145415a4b198caa07c24e0c5ab0b62270409a4b17867e003c092842d010e081c0414b158bb207ba589c2f70a2602d40824b118bb207b2587c21102492c3602b81c902bd2c2e23f8638959711ec20284628a53149429385290c820b945654b0988ae174c2064b0584d218ea57bc05908e2024a57ac51705fe187c34b4aeb82c6057c16681cf02f12aee1c6837695730b6c2bb867a917f1234135809e8f6f22fc00980170f6d22fe45f80150ee92aa60eb8056953f12342408626951b) (ReplayFast.packedGroup 6 0x16c20e40c7863614f406380e118a219ea070c0c704361afa065c31b0a7a3142063c117009602942a38325018e171c47840c7818e045c02580a5104e086c2a18321022a046406580e301c223cc30681bf11b602040358c270d1218e2070c5830236045c0528773119a008c1f081c30d4a13fc413810b08f2038438b86ef0dba1b4c0c68cbf0ad601ac09240e1822e046c08a831b0a7a134c267849311ea23ac33e80e10b4200f42138bc881c7012c05281170196233408d877309fe209c29a83130d36038c2fa88f308f203940708cb30c36187439188ed11b61b4c0388cbe8197031c02584ff014a209c29a8117064a0c4c065869b0bea038c479847901ca0384659861b1e5a187439188ed0042236c369807101e10396025882708f2095c08d8117014a1dcc1f086a509fe1cb2071c117014a209c08a81190c1a06fc46d80811309032e08d8117014a1dcc1f086a509fe209c08585830b46169c474802501c2032c479860d037e236c476806b08e20b0a065c4790195038608b831b0a7a134c26788f511d6037e7c4867c8197046c08b877307c21a942a1810b0a8e1bbc37c83ab0ad20cdc1b088e4818f046c08b804b014a1dcc413821b022a0c2417880e301be0bb417488ab119a236c2ce860d11e223cc1f08469000222b446f812902421bac65e86891701012e0258547064a031c56240c98a16248a063c119009621ac1838ad108f2095c20c811711de046c3f0811513020c84085832503860f840638049018a03243818001029a277a063c11910d6046c3f081151302038c06f82ed05d211a45228a7f000232dc4ef404981c20f840e186e70616031c06586bd0d92012406e809281c3070c07380e501c20c2c35e86c91ea10c1e20c804b023221ac08b811b0fc204544c0821b0a86148c1838255049a09444ef8a7f14f21b843068acf11560f842858b05023221ac08b88ef022a260408585e70bca2b0c29d84db08ea30d220cc04b022a260410d81170636151c29e83250d4a1a7c3508b55159e22ac29d85c30b2a29ba183c04b0a4a148c183811910d6045c477811b0fc204544c0821b0a860c84085830b1f4e1b247ef852113be000438a8ac3083218ea290c04b0a4a148c183811b0fc2086c370852107c22b3a292c1151302045c17882e91156183453f4523822e012c477811513020c6c29e82c1059229e47a4853a8a430464435811711de04544c0854302160c2c7d386c91fbe2c1420c8ac309b611d402d86e701c2024a20cc5e30a761384334430782361f840e186e1159d012e10d811b022a042c08b89490c0e028c15d879d00961484293852508ea11c423c89a1134626b406981bf11560c1c291841907a5148e2a1811504aa094449b89610bce2c12183c543064204543a2873b0d0617d431b85e3131906fe2a183210c1618e2069c115022e0b7c172896d0c1a22aa025c1150c0e028c08d879d0576252410d810b022e034c49b8001037e095418388ab009626ac35283e10a460b7c4b6860d0ad626b2291c255037e0004185891d0d7a1c22025c11b022a1e740858547064a170c2cd859d133200f44ac83d9201e0b845a6804a860f252412a811b022a028c3ce81bf00020aec0858547064a1a7c172891d07a60c2c06187450d7a013429183e10d0a26ac2c185c281a7045430380a302361e744a4821b0216045c18d853d0d5a034c183824d04ae09444b689ad12c21b844d583e10c1a22ac67685f50c26268c28186830e861c5c4fe8f498bca19f2676c543064218e2306c5430642183431c40d38c0e028c08a821b022e034c17082df05ca25644b688ab0252237c37589af170314d419083130d2e09045a7c5d90cbd26be3448d4c8dd714d418986ea91bf14d418d853d062619ec33e88df0d3618747d546eb8d361a642e8865e8b3b151c192859d0b85034e30380a3023604543ce80d30833070c20c40d38c0e028c35681150576086c2a1810b07a61cec06989610dd626b458285e513fa263633489ae8dd7181c05181150dc215744d540d38216181c05186ad05761bac362894900b2034c04b4287829e0a1a384c0c300991ab608a86a508331b844d540d3822a181c0518547064a034c35285c71355034e30381150146252408d879d0006263402c82bb0216045c1e986eb06161c1436286cf01262e0435680d3065a2682069cb81023604542a3853d09b62d24069801d072a2e9c68384191ece2fd2303c9490642046c08a810b022e0c6c29e832511461dfc1718607123e19f438485e50bc6236448882b704a2017423a8b4f123a053445b491d800206fc67680968e13045c38448df8b463eaa303c1170c0e1c2648e8117064a151c2e3855d1235181e331821b0c0e1afe32e8d4c8c0f198c2a1853506420c4c30386970c6e172c32f46078cc6045408b88a31292086c08c86070c1a182c46f808100d6197c613421b8a6a0c4c31e821b0d2e1a642a786bf0c0e153221fc7110e1210fa4c2c06b18391afe10d853d063618f433d8115022e1afc4c280a9014e190c45449858c7a14d418986970bea1a6408d811711e626147a480a50ee60f841ec88f10b3623a24c2c82708f2095c29e831b0c7a19ec4b786a1092e1254396c10b0e5923ce08a8117130a0294479496f822a045c4b74f49823604543c883e107b2260c2cd897a904f045408b81191026)) (q (ReplayFast.packedGroup 6 0x142c47782e300be148408c881b04ae11e408d877f0d46042c06981bd03860394462853b0a4e15d433389071fbe0f7426e870e81a71a8c0858547064a17ec7c886850aba160c13a405d822a045c065804b1912351405380c7115623bc02f85210a8e0c941418f4300ba034c2ae82758b8a14ea072c11702361dfc47780cb009606f40e188c50ae614ea02ec119022e206c2e785df0bc2244446c805d17e5034e053811700be148419083250a9a154c2b2814b116d031e29a8313018d029e0258c891a8a032c29a8115022e0c4c05380d30c8a22ac063c69903821a5a053c04b191235140638115022e029c44b84ff02361dcc065882700be23cc23c86a30216127c24a80e511ce0f7438786f7070503960658495022a045c053889709fe046c3b9882700be23cc23c86a30096042c07287250e563f7c38b83e111e215c42ba896f117a19aa072c0a70196209c02f88f304ae11e40258c891a8a14d408a8117062618c42fa855d0d2e23c445585710c7d029e065882700be23cc23c86a30096046c08a810b014a13543c880a712de034c24f849703ee25e42b880e483ef0f74009870f0dee0e12069c04b19123514063c32106360c941898c94814f045408d80cb014a1e4426a882700be23cc12b84790d46012c6448d450a6a042c08b8547064a0c4c164866b0e5e1cd439c855d1f221c9c4c186310b8a17d42c186971156031c27e86850e2e0bbc1ec894f165a25ea02fc04b191235140658115022e017c053882701a6029427d88ab03ee18fc13a856912f909d608a85e712be016460141f7822a045c065804b1a8a029c06980a509f622ac27e869f02361e4426a88270216178c2f2897d12be11d402d825103ed034e06580a7104e012c6a2811b022a042c08b8773112e13ec27f88ab0d3e034c2f185e511d6235c267847504a201740fbcc03093a106c38286ff16fe1b2c3878047012d034e08a8117112e0bc427f8543064225bc31f84d303ee1992053c04b1a8a032c2a18321022a045c05380a909f622ac32284fd05ca034c45482bd0cce07de3978f910d0617d431c40d3822a046408b88090bc6179444f889300ba300a02fc543064218e4065805f0a4a14ec3528949009632246a2811b022a042c08b827501460aec3ce80d3038613ec455859d1e860a0c2f185e51342258402d825103ed167608a81170196012c6a280a309f622ac06982bb0bea2524085859d0a4e27f4335872f0e763e441e98683049a140c4b686131345167608a85e3134215a602d8c0284eb3224065805f0a4a14ec352804b1a8a0c8408d811706360c94189877f0386325408a81170196012c6a284fb1156228c1718949021609d47a182830bc6179448888d904a201740fbcfa70dbe07da292c525191114ee08a81171236028c4d545258a4a33b2294cb7b16ee1a045b845258a8e0c940a2c5c91ef2171202fc115022e032c0258c891a8a13ec455805f028913ee29a83130d2e182447b405f822e23bc190831b064a0c4c2f185e5158629e402f8be8828b0c842a185270c72045c47784e1059219ac3978f910e7604544c0850b16a2032c292811b0fc2046443583210216151c19285f51ee2160c2e28acf038615842c383d313be29141268145025213ea290c0cb0a422b42293c0cb022a045c4c44523886622ea290c115022e32b227dc0cb022a045c53f8963014a236a249c115023201fa234c5570a99106632f865d0ba22c021d5c17b00790c261bd8c3e860f173453342e982f6058a10dc11b022a26643fb802314b507062a788f6837f174c2298410831b0f041bd41218baa3de2073c325062606a42a981ae81c7070c2da40e183860f843ef40df8d021812065c115022e02ec61540c7818e190c32089b0818f07044c0404b8096045408b80bb188d012e08a8117063614f410d804b018e02a405380df01c2160c07188ab01960b9433d868511521d0426982bd01cd038e02580c70152029c0708117022a1b84452821b135e045c08a8543064218e42ae88a681c3045408b804b018e02a40538119101214d418980e101c61a6c30d861d0102228444a806f1839038e10d831b0a7a31446a640e184360c6c29e80e10cfa1afc08b804b018e02a408a80a70a7a0c6c33e88a9057a134c06f811b0ece1b8445283e10d4a086c08580e31869039e7ef866881c7045c08a8119101211c423c88a1037e229a070c0df022e012c06380a90236045405387670dc222941f081c30d4a0464404821b0216038445484d3057a19a439c871708ea11c423c889f1142229c2f381bf112622ac128852881c314f418d8fab0cf5037e02580c70152045c08a80a70a6a0c4c27c84fd114222ac07180c7009602a40538115022e13f445584fb113a168427c88a1037e229c37088a5043615a444c834301be0cec68a40c78a8e0c942e38115018e012c07088f301cb15744c140df8d12150c29a831b0a7a117c2eb865f01be103a071c69b0c3618542a640e181c60454063804b022e039407380e109f213f44bf81bf1155038e08a80c70a8e0c9435280e281cf0454063804b104e11d423b897d066225da072c11502361e442a3832507c2038a070c04b022a045c063889709aa042c38b870f0e721bfc07040e38b8e260a070c04b022a045c063889709aa209c10d8115022e225c18d853d0e1a261c33e85e312fa) (q (ReplayFast.packedGroup 6 0x258c5694dc9872e0dca65dc211086a100c65d8ad29b8f3c840cd81a317a935661de83529a9b19b42bf4d3584261c4a694c4d3007533b6336857a80c7018c06d8cd9810e0202586c5cb161932fe10c8712997702a403c4cb78be207cc0ef42398306164a0d1c239034604e2659c39f14f928a60f08a290c9132b62e4846898b3085421b8ac298a3127478448e78aa6239a623c4e7098d30d633685788c8f1a043234c1d886e30720b7c16f05220582613c5170d25307610c80de97fb10b42014bf18a9619b46a2865b16420c443e94bdd82ca05525ecc48f1ec52ed6182869a970309fc5694b55886e0854201807901522afa5a8c1870bfd2c762d9859096370df40b2857c94e319b45388d44961b19b42f84b0b81ba06244a64b0184263d3257bc4c500912b4e10881e28e0f084478b44418e0e1102568c281172118de189853d06360abc31b4acf871e12ac1bc4acb89322f2a562c44b06992b0e06e80789573037405849ab891e26aa55ac19d0b392aa67b880f10d6e1d1230acd0b077a18546514a7f89560dd253cccd1006529c632c8a6f85f21a6a533c19b0b3929762f885eb148b09945854a298cc628a251ec27f05063a52514c1f30be1289e108812693fb15547c349af88ba0ea24d5c37d06f126861cb8f6a933306240184993840e305a4c6c3c3076a0ad24c4c45907860d4a4c3c49b117610b479f8352930b0f5437d498389820de20fbc4df03ed26061e281a7137625fe456803a92fb08740af497b84fe3c624a4cd0b129125e61de8d0b187925de1088f4c92df0dec1f5837691af235c093496385d2049a4b0cb13007d0fae1b88b2b07d613ea4afc21501bd256622483509293328c1de8b2b0c2a13ea49bc359011224960a0800e92470504091491f84be18ea48ec2f70209246e1d0836e922310d445d49078502055a47ac51d020923ce1cb8b4291e31a2433048ab915618b2476c0d5059e23ae16c816091d307442e348e7840e1f7a472c43b042a01e246fc3a70312401a46dc18702ad2366260837a91af0ba40f148cd88660ffa462c20700f122f609c825b026922b60e988a4915719fc2c94227844e04e204bc07500f2093404b48a783360392452c1350272096c0a648a3828239ca44fc23d026d2266240809a912f0a940b0489589361002449c52d0a720f22445c1c9056521ae119895c904f171c2d647f7860204121fec49b07f91f8621a833e8fbf067409c47738a1e2bf23a1c42d09f51d061bd83770a1a1394263473f8a720f42306c10d0c191cce1008205054a09642a2472d846a3f4a391c2fb006502ce05987228e530bcc159472585e61c92393c30d06320c5c1218fe68e4b0bd460b4723859e035a168c65105a219e238dc37b1a8e2c6a386c225183604da384c6890cb11c0e6e48dcb073e371a37fc39f16611be618081088def0c0c34c46ed833a302a375c3cb0a1e14540a446e787760dec6ac83768dc308c40f646df846607b236ec2851e311b6613784948d9707140d844eb89c613ac1bc46bf810e003a35ec341147a100a358c2a509291ab625d8a55163a0dea354c48f02911a1624d836c8cd70a8c0f7466988ba0d42333c42d0ab90ba613782e88c8705ec2d8463f886a31aa31bc4c7009118561f5837a83ef044c0fb460d8d3e222a070c11301c1182e08689248c0f0d745f845e788ee1cca2f2c2c90e51178e2e68a2880bb160c02e45e1871a34a2128c25115ed177e0cc8bb48b4f3c44586459d97ba305a2b8c6a10e35032e2f280ca81c70f8407141498bb610420a3c149063e051a117c5d3045d15a65ec8c228acb1434565455d8ba23dda29dc19d17f9149e270870c814f0be4053452585fa3c52290c2d909e513fe2428f1289f715641a944f1860a34d226ec55906a113561358a5c89a70fd455444cd84d629c2265c2f918b1125e2788ab8892b176c0f743dd89de3d121c2c4f50e7d0e0e247842d08210af61458d3084eb133429684ca83730b34188829702e105ae2a98195027105a621d833e81cb155c11e813881a7175411a81ec819b173c2f740cb85ae099433c85370c75031e2738678818b0c7c18c8cd8814f1954288869880bf15541a9405d823a045408b8325062600840c481b11121012e270866a8093032c025811b022a042c08b81191912351402f80a70a421a8c02e80d3130221ac3f080c708f222ac2858049058a0b0406680c50592289c53c8ad30bd215dc5618ab50d6232ea024c0a7022a034c4c081170196012c6448d45018e22ac178805f0a420464435825702361f8402e86a30216012451381bd00221bb436c816a8093029c069810b019604544c0811b0fc2017408c886b00be14843518257022e012c6448d45018e22ac178847900922b3c28585730aea149c55a84e10cd60f7418a40d380ba017c05385210d46012c6448d450196046c08a810b022e151c192894901460aec12b879d018e22ac172855d0a76034c2938f4313fa1c34397873b0b8a3e441e9858303721a144ac8507165a2662069c0cb014e042c025805f0a42017415d894904ae046c08a80a30f3a045c6448d45018e22ac172855d0a761a8c2b8857313261aa400981bd174a1bb414286d902d1017602f80a70a42012c065811711de017415c82bd118a247c2b9855d0a75017602e8115022e029c45180cb009632246a280c71156) (ReplayFast.packedGroup 6 0xd640a088af107a27bc23c82570c621cac3648ffb03fe271a555c541066e417c555506182f2057a82fc5c9022a046403e807f0c421532823d04716b5415e1ac8b5aa08f0e9c5b84c898a820cdc555405d9942342429a811b022e151c192831317820f440d8818900ba1db401288d08a83045408c807d0a82322482381db022a0464555807f085a188482b4aab8a8614d408a811915551506644904703b6045408c854100fe10b42ac81db20af045408b9057125e02e282ec48f0171411e08a81191a02411c82dc20700f9416608d81170086030c3b750579f5618da823d04703b6045408b8d371e2e18dc05b905584de078a5a3c637022a045c18d8313168d18de29a8636a08f076c2a0501f8a6a045408b853d203e0122818c1150232411a3d9c11b022a40c482a9057002e1e2c01487b2a0af046c08a81170eda00a43b35055822a045c00a80250026223a818c7bb002640c23ddc11b022e1eec00b8778a05f1754817479396da1e4c67e502f8ba617448175053874a061c81e5051886a10ec69d4a8b96da02245fb47f58a6a151c1e5811b022a0c9418981af1a3e1fd252ccb5b1fc62e9a4cbc5350a8e0f2c08a8d1f167a2a2c03589968feb265c3fa802314b1413e2a9854ca09b2ea45ad89d9174d412e5e08bcb1a111e4e2a185350a8e0cdc1ac83cb06c21e4a67bc211043233da824c321064a052a823c23500f941162a183210236045c2a383250232052c1b08b6b0eea205400088aea0870a9c25f8048a02b06046694d1f9a3e33f480a8d089a3f0e841d38d1ea07f01b41a0503b923640e61b79015179d2bb65e78bbb15da2eda81bc69d205140d60378071104940ce08a8117016d40c608a811711a2008c44e50218a6a0c6c29e8313204128de51b87c3004a2532817c535063614f418982ad09860122815c11b022a0f1401c4af78a6a0c6c29e831315ed40a608a811706360c4c3558b46a04b2eec5db8bbd12f62eaa810c2b10992012280fc0b7098940761898535022a045c18d853d0986012405c82b0a03714d429e84c5054e130a428c32106360c941898850a02f0c6c1928170936f150c2a3836090a3061c0c48f7e8f93046c08c88510f9200044db4d1781ba1f3e08a8d1712cd086e08d81150f9e086a80ac39f074a2f0262cc535022a045c29e80b9016e0aa42614bff974e2f2c5ff4af785562bda60fc23d08bd2f9618d8325183d2e1e190831b064a0c4c5d88c2b18122f945c380dd19d530365db8c0d185e32746548c5919711c262e8870896f70a945bd50138282316a5c1cb8f17262e0c5c2827f157140460aa8bba8f27046c08a879297c33cd45efc5551edd254605b84c6929f17342a185350bd6103430784668fcb0f040d547c58642045418d832506262e9c5f68c0317be2f840c0828501ba253a3c9c9510fca1f1401487928fcb046c08a87e4a01f14d408d81150a8e00dc01c81a707914036247826f0091402e29c8360825b152c09681ec9f3b176c17b8f9ca0133ffc04e50058a22052233ec1491f8a11ec28a84668cef19dc33e84a509da3f12801c137038e04e2800c67718e6109433d47d38d361f4c28b81489fff1204243840c8dbf175436f4f6d83a6015a785c285050238fa783c2fb05ea0c3c186820503fa173c0f842fd85fa020c0814e6581060412730c6991eda1a5a72fc64f0d2d2c561478b1498a3398472f8c511e0d39867328f0b093e3982732c49b093239927fec1c90b5d222e17d888a9ff3073c0b84ff785e6091a7fac23f0486155c09a4fa19f4228846e382a304853e8611f8247054629d47d0803302c13e0e16a8b8c98530b546144425884a3e0a7f9c2ed01dd3fc60a085848e53096439448978306048a391c259112e1c8c7ba4feb8cda351432d851109c613127f3c4330426279454346d5834a3212076c50906161b540764fe58b9e07ba7f1c5db13b2081c0f681f300c93f862a98c070b553f767c68e4f1c8a12647214f8d9f1a127c24e8eb4979b06cc5e6851d15e6305a7eaced71c92127c75c4fd1938a10d4758479f8f3e2882797cf2f07a13f3e14b819902c53f1e11581309f8b176c207471b89d61c6a7dbc4e509913ec67d882749f27087c3868fb71f253f0e7118ed508763ab27e0c5d50466155c3164f358a8a3cd424a48eb91d602da7dece4d0d0239227ddcabb1cf53ede110826300f93ed6232846308fa0d3a7d8c4c71f5b13941bb4fa9892a2c5413a4fa7816e3e7617e81f091eb00dc47a803a849f0adc1274f9b8bb607b27ccc3f50b893e4e2a581ec849f093c2fd4f8b846204c27c4c297054a1a5a7c1c5cd081d3df624486349eef172c2f885eb0912099431c4065811201927b8c44b013e01f27b4c57d0af20b6c7b2c4ed0cf11c6e23d871a9ebb0d6419e4f5989c611ec28682b484d7123413586389deb06040c38ef49eaf127455c4f51838a3d427aac55511ed1aee28486ba930315444c040e18d4a0382305c69f0c15179635085e48347155c0d1486b8aae21aa113c557044d1f7e2a987de96bb174c36f46698aaa19a22b4cb5d0ad13d4605f830103613d2e018848f1e9309bc7a2c0db017d3d0e24780be9e5b06742a9813493ab25747908a211b8e0bcc4ea4f178b963e12533cb5d14cd0b3616682aa9e2b19b432c4f1382822c3a6e3c55703362d741138dc69e130eec7e549638422)))) (q (q (ReplayFast.packedGroup 6 0x1e8e29a853d13d613123c7c5550a860c8431c854b0dae0c6c79e83250626156404885510362058c30c808f06421b5c11f861b068e0d142aa865106f6287c606875304361dfc6028c4b12ee30da3bfc08f0efe306424d8c148eff046c08a8cf71a2e03743f680270f1d1d4e0478ba9177a2eac5eb8b5517911b5e048832506263dd436b8f5a8e570eec0d8461b8c3613742ac8603811e150c29a8f870c05186e5b1808f0e561d4c30d8c088e57024419283131eea278c0d8461ba092404c0478321062608fc3958c67011e0c84189823f2026186c10a89fd19711cae08d81190e55186e08d81150422186c49687a3004a27323a9c09117611cae3ea87a3000620ea375c321063608140f68cf28c071ebc2314091823604545a98c5b023604545a980910c0600da30dc08f0642046c08a83130232076c108823f107624b43d1806d0006273c1a187d48c07404c0bd81228a67174404785430a6a14f423084050c361caa249c215197108762ec82a503e103c61528544814b023c602843b18a5028e0bd89228123046c08a8b5316ca028c15280910dd5028e0478b5f023604545a98b6516d2084410e4091811e2d7c103821904222ddc79b8b68811f23e48188493085a02445bb8115023201f410380a313ca023a051c8f90a662d94048c08f11f214cc0788b790236045c08c80910146001400380a50e8d028e047832511f214cc1908143014603c45bc8091014b2e7c5c5409181e223e45bc80911855028e08d811702321da4001880a812302445a280a3022a046403e82070249028e04780f111f22de429a811b022a045c29e8119000a001c3a38749014a028c3af8b590ea50246047835918dd023e47c80f116f2045408c87e3168a01fc216808f01222f245d5840318d6123c5ed82a50091024646787e2811f045408c88f90fc601f4103807f085a40c45a280f116f2023c6218c530806123c1ff86030092104c31781e903ca17bc627408f81e223e408c81150fc601fc2168b45011e2fe4201848f093a01241528c02811f03c447c811502321f8c03e820700fe10b45a2853306420c6c1928313011e2acc5c58403024e12740bd8f751749023e4988115023223e403e807f20622d140788b790a6a046c08b853d0086030c3b387470eea023c04883430ef2003400c801b07aa06ec1be8377098a01243bf8f8903ca13443c39059057e18323f1c7e311f203c45bc8b9518762fd406188f90a661f8c82249318fc62dac08a8119168a01fc21688f901e22de45b08b6f0806123c24e8b7b0091233e08a811911f201f403f8b451a1e0d246858d25203d1f8e3f1833e83ff14d408d81150a8e343c01b81a1079103c60ff88cf172604540788533119e0124137811900fa081c5c58b8f17221bac5be48cf81e2012418d83130c620aac2998c5b022a04645158bb118be0c9419088cf02860c4c0d4811b18b62d8c0c0804302821e82467c1ff0a66319a02ec05d10a330ec5fa80c317291f96650835916c91e4608d811502821e443e487a1004a24aa3e4c85120291e4608d81150f921ea4011893081e3046c08a8325062623e429980f10f2200dc3f280388f2303c446783f90976123c3c88cff17762f6c1428ba71ec62df23c8c8cf11f21e443f1853301e20fe45a284bb138e176c25e8313063612ec15881f1040e046c08a8119067e0d0409381250e2600a40138b67000e1d223c8c7e311f2233c29980f107f22d1425d84bd06260c6c15889c7176e32646178cbd050a17fc08d811514461e4401483409447009c1a049c7998a33ec5e08d15050a271a467c1150232346c47c8533119e288c24784031999288e08a811900fa081c49787131791233e247840319511fb608d8115146d1ef63be87bd002e1fb23e3c11b022a045c3d987c71556288c00888ce9557008c013899081e323e429a8115022e14f407884c51f9a130a3c9c48f06da0dbc1cb87b281e323e42998115023203c46528a2b11f214cc5a280f1064a0c4c0d48793178903c65a28115023203c46628aab1776346c3f44aab86260c8418d88f90a660c947bf8115023228ae03e82070dd7046c08a821d843a00da078c8f90a6603c42ed8325062633c40d58d0f0b4a1532078cb4511f2405c2998547064a0c4c37581a901e22d14247827b06da1ecc5ca49ef840e09bc2a2427b891e246a078c9ef11f22d145e08bab169a01a40858ba716fa123c061836d06de3d8c056838106fe0e74137827b01e23ea436981f30dde3d1c23a806093df23e45d881150a66123c08b80b704de2d1448d89c79722328247cc1ff18cd20f625e84c1168d1f8e21684928a830c6c18984bb009240a415541ff8a8207fc5a28c6e8f6f2f046508535023604542a38325062634240d883d1031228da364ccdd0236045c3db88f90fc600445154631822a045c05c45418a8218c4364472b884e0922364c1ff03b60c8408a83130232124c03e8457048118c60ff8b45022a046403e807f040e10b431881e304de012425d832106360c941898c95050630aa318d00f17621fa463a454183b607fc8148115022e02e425e86ab168a14d4190811b0a8e0c4c08c849300fa10b422b8af504822d4c1e5853b1762347c1a042579f0e18da0ffc541066e150c2a383610a822aac6448d130bea076c65a80690a860c8408b831b064a046431d8b730296) (ReplayFast.packedGroup 6 0x31ca184c5db00ba023c19083130611017e2ed805d011e0c8418d831300be3f14213820506133e6c7c2824680bf176c02e854d0a860c842ed8639011e0c6c189855917c2091c3288f9b1e52081202ec54306420c6c02f85d506120174234855508a605242f18205092a195454c446980be0174190831b08d23f140a48427085a08142e3446980ba017c18484690dd61e542ea85430642178c31d8b5f040e123c2998a4d06361f1439986b08f8b046c08a8325062606ac01e8791024e1f2481c8bc48f23046c08a8325062606ac01e8953176d1bae02f830900ba0c8418d842d0b8e0814202808f1f56253c31086510a89171e02f83090baa01742998a4d08d21e3c08d8115064a0c4c7cd8b5d0d62081c0d5803d15da2b0c49889528a6711a429a8547149a0f22234c4bb181e3f142298379071a14cc7ad405d8612017c02e8c43149a171c2348c3a8b8f1e3c21a834118960e5c1d38d0f17550176184805f00ba11a62aa8f5a80bb017402f8309149a34cc3c783250626340464d8469195206ac46f8cf1179101761848a4d00be0c241928313193611a40d58cf100be0c2464d8325062611a40d5878f0a6a0c842a38f5b0aaa0f440a5805d086a1f841a087e520ae1e448234469864a0c4c04882a516050c2602f8f6f00be11a409085350a7a131c3c785550b8e310c6258c3b086a0d041cb839f0611171e29a853d098e171a364c32106360c941898ab28b8f31bc2e38d331a7e1bfc68c837b072e3d745b745c78f1e29f421a839718d60dec6ab8f1d1a5511a602f85d506420c6c2348fc50292109c2e386210d0d171e7b7805e88d3017c2ea846900be14d429e84c90242046c2ea8115064a0c4c2e387c5036233e429a853d0992171c02f85d50a9a15544db81210f8a05ec2a383250b8a076c18d8335084e19e43758f4f040e3cec36481270fc91f162a685550a6a151c0af8cf107a22f941bb45c78626017c090831b064a0ac40d58545040e1edc67885c68f6f0c4c18d82b10f1e0c8408b832502322e2c5f68b65173e273404488128b8f049c4a8871303062f3a12bc49906d9017e12b85d31ef2017a2a0cabb0b8d017e12b805f06262dcc19286370a821edc00f81ab19e1007e3c7831b06260244157804902c2058c247816502f61f1400f8c2f144e30da3e2c78f1726289c5c5401f811e0c84189823f0f1e007c0618b9f144e2fca00fc78f022a045c08c80ad003e0df41bb8397068201c435747b78f1e33846848ca1187625ec4b18cc48a8315043db46378ba628da2a0c325062606c429a831b0a8e0cdc1e8854102c624ec1bd45418a8e14d419b83d1064a0c4c0d8808f06360aac2a086a70fc61fb444d80c30f8a2fba12bc08f06420c4c5b9823f0f1e150c29a8547064a18dc5558a4d0356095c19b846119e21a9c1e887ed1a2e0e9c6998cb1197633ba12bcaab00be2dcc12b8d0b19c233146848ca112f630ea12bcb7304ae1ede0478321062608fc3c78ce119ea1eda3c6c325062606ac3c7811b022a045c06e87c90f1a2244008893e8fdb0c9418981ab011e0c8411f878f175630bc61b89c704221fb212bc55504ad2aae02f86370ba20c4c5b985350636151c192854d1ef202442aa83d103622aec830405f811e0c841898b73047e1e3c2a1853500be18dc57b80911f0e17447bc855508c21f3c5db8bab17822f2465d8bbc8d4f40945e7405f86360c4c5bd82ab009240845b985350a8e14f41928a4d035633c41e78aab1f46017c3534aab86360c4c1558049091e114c3f18b83155630fa5c1d03b20952dee2e98b730a6a0c8418d853d064a0c4c7bc8b7b091e132404887af03621554353816303fa26dc32883350be20df45e98c751a3e0da2353c08f06420c4c11f84270d4e1f3c5e94b7b86260c6c02482af012209bc0478b8696e7155c06c825696d7114c27d47cf9a3e14d42a383cf0f1e04643e7899700e201b442d49538f1e0c8408a831b064a0c4c6528c2f1efe32c41d280dd030e254a5b0c21917ad2d7e29a831303e2189c32a8e6096b31e3c5aac4351ec1255e4ab806b10a52d3640b880d00262d1e00b874c901b046c08b8119102e203400a8746968b045408b8fcc9137226c3c74b19802e02ba422cf19030609bc79581f08f2b17447e0823316311e2e3ca878a902f045c08c88170236046442280110ead2aae3c78bf7178a030c44dc0dd015640344f247958236045408b8aab113600443ca4aab8236045408b8017002a1d9a54cc63b0c4528de2aa854c945b2f1424f8bda94571e3c5168d19145634fa516c78f15723d5c24d8d2a9457127c55c4943823604540ab817b06de0e5c01e488f893234723c5c11b022a045c4a1888f00261e2a482c02902ad1fae08d81170fd628b400889049447045c08c880d002621124f5cd010e7a30ea395c3250626342c39549e581ba02b24e6cc99185e0a1465e49c79866060c625495197763d34669493198661c4c5d548f9809214d408a81170a7a2542467c8f71a6d218e08a811720b920f60478b8316f9202e82883408fc72e4c5c28b8f17422df43eac27f11b51e8e200833d082628723c7c08f18111dfe08a8117107a02e239ec4bd0c610d16431806d1531086e30d854b068e1cf43c78325062615640488551036218642aa808f06421b5c11f861b068e0d143d1837b181a1d4c10d877f189d)) (q (ReplayFast.packedGroup 6 0x100c5e440038f1e023c2a18535063614f4189805d00be119c001801f099201241578149012234446288d1d1a0102463c785350a7a000c00f84c900ba150c047805f08ce0c4c18d8049055e0524828809118ae30fc7f68c42812314d429e8003003e132402e8543011e017c23383130636012415781490f1e41441378a2b012e0242052c7d111b9025e00f805f0a6a14f400184c900ba150c047846706260c6c02482af029209bc5158a2d03fe4082048c3130636000c29a853d003e132402482af204201742a1808f00be119c3c783210236045408b811910fa268c489806b152a091c0f28b5314f601645d3401f8006017418d83130122358c6298ba31802007c1588cdb00920a145ec401f80ba046c0488ba318a6025c60080c300be34441fe8543011e14d42338321022a0c4c5a98247003e05242a2848f04de02ba04bc05d0122017c68880030a6a14f42638d3b16b20dea048c05f0122025c682800300ba150c047853500be119c29e8d610bc6131a04bc05f1a1a02463c7809108760d041cb800300ba150c047853500be119c1bd8abb091e3ec42f18b9d0006357c001853d063619ec5fd85350626017400186970a86023c02f8467022e030c7b189190c82245a048c05d00be30ec052809700ba017c2a1808f0a6a119c2f18c4e8007000c02e805f187602940488543011e14d42338c0f012f1af46214003812201742a1808f0a6a017c233878f181e000c69d8d11086a3d8455d8d48800701742a1808f0a6a017c23380910006303c3c7811b022a025c8288fbe812f01742a1808f0a6a017c2338091181e1e3c68084371a02100c2478d611a09000e02e8543011e14d402f8467012205a423183450f1e037431e8115023210ec44d8341067e2b0c4188397041a085c10a8c0f06f62aec2478ab90006030c02d83ff0d91000e15d811502361e6c08c8831000611dc3c7831b064a179c04b89470d8205d4372828688c701741fe41698f1e024402e8543011e14d402f846717822f5c21d8c0f0d7a2f22097c3a106d5024602f805d0f1e046c08a809118a630ec61f843b06820e5c1d0839f1756312c0b481a70079024602e8469012204bc1fecba317ae3004061889a825f118c3c7843b08d202441fe812f084e1502234c05f07fa118c02e812f084e11a46ad900f0f1e10ec2a0cd230fd22f4a234c05f07fa1e3c231812f084e01746ad8cd7196a05a465f8bd282d31e3c08d811502d230b41cb803d02f628543f24463825e0ff4213805f1a190ff6097841300be01743c784631a22340461d8cfd086e0ff2231c05d0f1e414429a853d098a0124137846307fe046c08a8341072e1fa45e48091007a2a9c666446387fe3462097c05f00ba150c047853508ce1e3c190831b0a8e0c4c231804908d204bc2a585d90ca6090c155809107960d1482886a7132e16c40ce817b181a33dc093412f80ba150c047853500be119c2318469009209bc3c7831b06261504155812f1a22340461d8cfd0acb10dc45d412f80ba04bc2b28c531a76336c693849b128515963c7811b022a272c616412f80ba1e3c828812f17562f244888bc4825f017c02e8543011e14d423383210236045418987f51eb6154c1a087e9048e04bc35c8d268a831e3c02e8543011e14d402f846708c611a402483210236045418982a501221534121834520a20d04353812f0f9e1fa467b8553194911a62eb840888c7017c02e8543011e14d4233853d1f450d1602f8c3b10a2226c5e0405f88d20c6c02f83130c060aac024832502e20c840fe808f00ba090c3c785430a6a046c08a86390a82152c2ac8551068a06ac2318565069200dc25d85ef0fda1e445e9878d19ee2c2a2a0c321064a053418d805f0626180c1558049011e017412185430a6a04dc2e3855f080e118a234c31b00be0c4c30182ab0092123c02e85350a8e0c9434b902108d215441dd85410b51180e189808f00ba0c8402f82430a6a0c6c29e83250c060abc02484c902c605847928abb1fd21caa301c321064a086c0a686028d4f01743a94603826e171c301855e89271e3c67b84928abf1b5c2af4345864a017419085590296086c1a2446980be14d4189805d0d2e342c08d808f0642090c3c78325035e305c35387b70f9233dc3e18a41107a010c294405f80ba023c2a1853506420c9402f846308d2050c39985c70daf1bac3c7446988d2017c19083250ab2053409b86d71a4a23e2399c535011e150c2318321064a0c4c12381430abe171e8098b6288d314d4047854300ba017c2318321064a11a42e3814313c60d122afc78f022a04642af46eb8dd601c40378f808dd71e3c08a8119107e01ac49a434586420c4c04782470a6a0c9434d81ab0fc61ccc1a287c50f2a161c37543458a860c8431c8fd90a860c8431c83130a6a1a6c08a8345129a25d44b885870bee354a1a2c543064218e43c7811900da0d142b5883a8e671e3c08a81190e6621844d247e38a8e0c942e246eb8f1e045408c86eb12ad1e563c7879519611f163c78115023226a4038806f10711e365d08c4b19621e345e747958432354a399c78f022a04644d2807100de20d2375c78f022a046481a45c780be11a4299c5d91f0911a618d8313056223e2184c1af1149017e02f85db00ba150c29a8321063614f431c8309040a178c213854d081e17ac1a484c91576) (q (ReplayFast.packedGroup 6 0x169481b8535008e151c247801f066e046c08a803907920e5c129900f0f1e023c2a183210626407480d8461047e157440540478006045408b80b70006260c02e848f19260c4c29a869906360ab43c7801f0006343c1cb808f0a6a1cf42a1811b022a341c2308325062600dc0d58fc11015007e00f8c6f085a1e3c023806d0122070c0a580af064a0c4c0d58174829702442a8814a838710b47848d0b0f1e01b419283130362086c0bac11b00060c8408a81170636151c19280b9016e05342e381710b8a029c3c4892b127a223449c8469125102be001808f06420c941898b79015d0246001878f022a045c192855909ba02447848175065e02dc45281590f162e6c5ab41759a16156419283130611024627d83970f1e0dbc5454047885a000c04785350642045408b8547064a0c4c0488287008e05d41e78551029602dc0a6854d026e40bc0f4824282970c84192814b0006023c08a811706260d4405c80b70b8e0cc42af823f1676406a0bac42d000605d48148b37167505d608a8117000610b405b80b9064a0c4c27d81a9202e14d429e84c30ca2195421683251f96070c5908462808f0a1c048842d0006045408b8175008e02da0e1c42d0f1e045408c83530e3215545e4843717ad05d62a38325062615441dd8abb09f606a4413404784de000c39e811702360a1c048811901421e3c08a810b064a0c4c0d781c30982029c0ba881f10121d1c407869f0a06008c5ad8bc917b63fcc5be8047085e1924369840109b21bba0bac0030efe029c3c7808f0642046c189811902ea0e340fb8071068a1d440f48f850a9a1554123434584de0c6c1928345002205c451141f780061cf408d83630f1e0c8408a831b064a0c4c08c8749107220ac34f8503002607dc2178ab282eb029c1928313035e09bc08a831b0a8e04640ba85c308c60ff441a8823104a20e4234c0110b0e2e82231c547064a170c08d81190ec21d943a785871a850ff618d832502ea0c4c0d78119068a0044421802320210d165be8b8f0046055a0e1c1170236045418d8325023235843af8833103621540ba802303862122143c21b04a609bc2ac832500062de4190814d026e081c0f18c6684a740cc001421b80062de4216808f06420c9418980af847e086a048c11b085a0c8408a8325015e2d4c048821b8296171c2af40af8236045401c8397085a151c192902b0b8a00dc6858119022e0c4c80b81ab09ba0d54057881d0ec2212c0088096815f0dbc5b68561001d025e1b78b968123000c0478321023604541898b7916a608fa00fc0030142024400f840313d5007e04b800301221cf43c7821b015e094c00f421b80061cf4190831b064a0c4c2018ab2803f000c39e8d0b003e010c08d811900061d7c260840300061cf447c826f022e046408d8747199a2f743a680171a5e0e343ab40978006024439e878f16f202bc10680970436094e0448252843701dc3c7420d880633a204bc2070006024439e80971a16007c057878f080608541088b991a7632a40218555026e04ec10680890011083604880030e7a094a04bc09100061cf410640918006025c08a8091022e1aac129878f041a086c30d80af06aa27646098207027604dc80940978122000c08d8115022e025c3558039072e100c1b78d18841b100c68040978122025c106825388062fe2106c0030f1e2b0425f904317ea114c0248bf31802039e1378abe812f02440018115022e025c07384030d563402073c0030f1e023c073904d177a100c10a8bc917ae05a62298ac081cf1e3c0738cc916ce33044ec8bcb042a334c5268cda81cf405c0b4826f01cd05a6001811b022a094c25f8169041a0dbc0ab80270f3905a63c78a8b02d1094e3c780af011201d410684031a310836482836e81cf000c02484bf203d02be2018b6e812f02445a28002812314d42a3805f0122025c67e8d1507962f041b7836d1a3e02bc80b8cc5172a1ecc0bd80e7120e15342ed8ce0815f3454001878f16f240cc670826f0c962b4c33f853b1941025e3c7805f012e000c106903304de2de40578ce5157e349c691821788a6178a057c00316f21e3c1b78397015e2da455f8ad316ee2dac5b240af8f1e02244ec8207015e085c5de8c9d167a114c67b42178f1e08442498bb708a62cf2106c003206609bc5bc878f17ee2fcc5ff8ad317d6239c0f1409786420c6c192831317d2025c63a41698236045c08c881b0ebe21240088b96812f1e3c80b811b00be14d408b831b0626025c02482ad02923f142ed845308261a5c7f18a5916ce2d5c5bb836d0f8232fc294904f16c9025e3c7901700be025c04489d9040e017c80b878f064a0c4c1b78397015e06a4106845302d21e545e58b61176d083608d8117023220643ae8847167a070e0088b7c82d3154429a831308a61a5c2d840af811e0c8419284fb029a338a04bc32506262d6c1b78397074a2dc45ab85510f2606a420384fa81231e3c08d811501222a2c79f80388123000c819826f0f1e024467e900f1942250c03b8211198a2de467040918006017c8198631004202842a18321023604540858117063614f408c902b007200dc05380910bc62064418875d110a19e431d8b2d0d3e0bc46738883110221fc36982c9040a070c42b82530bf50246001811b022a00e43188349080d017e29a853d098601763188002803f) (ReplayFast.packedGroup 6 0x7b23bbc3b506ba0d323b9c38701d1029e2a286290c4e153c05347718a1e144c01f46758cea333c2f9476f8b963c523b5c7610a8902be1d680ae8ecb17840fb83b115751d86801813919a211e23afc45500262cea3abc411081e1d4e226842301d11d361c58387077205d42aa895901d1031606280ce8e8b152c2f7473d87ca0fcc01c47338ba215342aa83608e570ec41bb46f98a3a00d437c4729884e17348138334859f3f2456c82cf17191c8e2ab81a320060342390c50d09911c6e1f7857c8de740b44798a328d9b144c36684c704ea00d47d646cd8a262bca182c04300590b062ec86d6856710341a98d510a1e138c65580e881270934037809284a30c1463b40cf85960aca02cc0590582094436680ce8dd7143c1f180e88dd30df434246e788b60ee41a645c38a9e170a36bc2a50d5707bc35581f08d9f174c207840d0946111407446c9897a0e1c1c5841f01d21ab435cc51d02551ab605f80b9059e13ca355c25902c605845d6803283cf07940f38a528c3f187c09146a78ab204da351c213041119fe3448d21188216ec5564645871a324a320caf30109118e01b8463007d042605c8109017918ee57784bf0c560aa41ee80bc8c630aa46ae461f804e003215fc149057e3f1230dc1eb01d60582303c231182d180e0f78d2d006517ee2ec8fd3057a19aa2f3c1d504b603422e3c1d5028a2c122e1c6890b550ade34f82b70c8a2a0a285c50b0052162c55441af861a0c640d745a9855e080c17a815e8b4b108c19a840b0a7214dc1a185868b3b15e46a5857c8b0f0d8419a455f88fa03a22a4c5110985151e792861902e5012e164804a8a0f141c1eb87168a87043c27083150a4d15060ea8c248a7b075c7fe453b85c603ba29ac513020d14a60f782408a331424161410985ee0422281c3ef1e2113d627a8503107e01c441d450380d601b44e744f5926a2084037892c89db0be472f44df85d61a0a249c3e31315121e6f18ef51dbd11e616582f501a111de0ce81630aa61f7c179811a88d3107c074441991b2186426082a90831118e1f48f6c88c303f4079803502c6302c157442f8c96270c0ab43fd828237c21f5c4991ecd0bf617e810687b707342bd404d800a01321e7c1d102e10f2e2ac84fb1aa2143c07443bb8a9610321a2c0c313c9004e03f8085090e004a19dc0f300fd0cae289851902910c1628f83051b8e15a434d42dd852223aa06bc4f505ba035a193c5d111e10c961038f9e864310343b98410863711ec22f43138742408a001c0031f410c2e0018a788613000c44542bf80061c6a15ec0030e450ad60018f588567000c39442ad80063cba150c00315690a1e00183ea84a7000c4b7421b80062632106c0030d5907fe00186e683ef000c6b241e980060af20e1c0031a6106f60018bd48377000c61841a980062f0a0bac0030c0d052e0018c3c8253000c2ce411b800628fa019c0030065046600186f2822f000c374411580060a82085c0030a9103ae001832a81d3000c15a40d180060aca057c38706ed025e001834d1eb20dea047c00307720eec15a84ed011d0246001838d066a0d7c1ae85e10dce358415a84e7011f15e42bf81d1184902361de8aba81172a3c1938a1480bf3f4c2ec82a7040e286c330405d846a3cda024c0fb15c5011e0798a33003f01fc009c25d013d000e009800306fa0174247836d18e9000e009838d00061cf43c780af022a045c05c848f1ece34ba00ac5571edd004e0018013002a218c00f4015823604540238b5300062de400a878f00ba123c045804912c632a2024cf670f1d011e00a8047000600541b18c58808f000c3c780470552260c0248d19091e3d9c00f40478006045408b804720ba007a023c3370a6a151c02f8377072e011c1e8408b8f1e33a421a820c808f0d043c79051086a153c467401580061cf400a8bb118ea000c318848f1236007a00bc5d31ef100560018631091e007c39e833703fd004e023801316fa02445ad40138296011c009808b002a2e545c78b4b00061e3c29a811b022a045c2a381190e7a0f2c5cb8b7f0742025c24780bb06d609bc0ab815500461d643bc8017011a0b141ed87208117052c0098b95171e2d2c023800301421e3c29a811b022a042c08b85470232023c39e901707962e5c5bf83a11322251404b8797113a06f416284d101a200c441686cf030a022c185408f802600565cc814b172a1e3c21a892f00b9004e0a580470006023c2a1853506360c94009873d00ba118424781710029005e3c7806d0675005600f878f0f16070c012903f0029004e3c7808f0a8614d408d810b022e151c1928313202e0f2c3c580130f8e03ac0748d1f004a06a42c1817500d6070c23385f5002e1ee43b587b507aa137c309861f0f7e1f04351847912b63dca00bc5f503861e2c3c7817500d6046c0858117002e1ddc3eb82c50252184c30f87a70fde1fc412a81bb0d463eba00bc5f50642046c08581170636005c3b881290c26187c11987690f061f040fe825503761a8c7b9876f0e8a0afc1e941c38f1e1e2c0ba806d0236045c3de41758236046440b8b471019052e19b80af803e123c02e40918f1e046c08c9017174e02245a640478006045408b80470171005640b80151445004e08b87eb0f76005400988c0808f000c023848f003e0cdc29a811b022a151c01c80370792)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a2c3b74023802207142e181cf039a05b418885cb0cda17ac3198cad0bea15e45868393072203a4345865b0ede123c25c86eb008a144c37882cd03ca3dbc04283d30aaa00f4165802500460294037802710e63e944164027890e016c5834023836e01ac02d889d0ef2008c4684025807a009c17680a5036e01ac02d8891004a1db2176c03d00de0bb40db805b00d50bb638180c31b31009e01e8027014a0bb427a4027836e01ac014802700b61d9a176c06f007a0bbc17882ed00b606dc6b442f19ad636341d38d8a85df00f40448141036e3732165c2cb09ea0bae1fe8d6e858b11b4064c6a109b203220a2c65f0cb6144426285370a72139431c85790d12033e0e885c481931c3c7ef86648167044c237878a812711b40494071860600ca026c6a109b2199428083d706290116272850d01d100466a680c90ede13942478b0d0cda172c32d804d0af60fb42f582650c7a3eac06786390dd603a42fa8a4d028a171c2aa86110c1e13dc25c8513096a06d40e581d7007a02cc1e98085002201c405281b700d6044420a841700b60b1435086650e5e1cd439c8f910d8a1c5c022876705e21e1a022c04507b2025412a88b080d701ac17589950046295a175c025004e2552035c7f300d61f2a0dbc7190eb21d24014874e814b36fc6e18f331b7901c61758415082e01bc02d8071110a220c439875d0d3e0292038c78d0d3e06dc038860b0ea20f6442d41b78e9220dc41680a587b2150a037c0a50d5e01c40378808802300f431e82cb05d6004405284351bde27946dc401184ca18e42fa83ed0c7a06dc236847308ea1ccc423875d002217920dbc0e909ee06da175c75b0f1220bc038885c859737b46f38f331bd10b1e26c841d1fb61992162c90d124e22a446a88e305d6142a0dbc1b70ed6136c26c88a900e2238a0dbc41d0dfa1c1435a8f910da21ce433281b7058a0b1c5a4892709be238a163c80709be1f72162ca2500e2252a0dbca3110062d2448b40cf8b9619b42978d4d01921dbc272865b009a0fe406782a7071a1312067c5cb0cda17ac0648b0d058a196a064cd4d0cda15ec1f685cb0bd62c3406484e50a2203a431984cb0a9903266a6866d0af60fb413285cb1a8a0b2c17c80d10b7203243588a70809b172c026854c819314bc341404d8cda172c2f5804d0cbe196c30484ca809b2c3416585cb0cda17ac2bd804d085a35341f682650c7a1ee4272865501660b1c59d81e5054e0a9414d80d10b7207540e581d707a61e9c040841b007a032470f842d09ea06dc038806f0c72209465680ce819310b43d38b3b091e172c33685eb161a099431e82ef0d5e06dc074863909ee12d42aa80c9090e1e3442e875110b6219434f83d908da150a243c05b0f1106de2358489036d106e272850f1f1d0f4e24684cd010a144c07442ef96761e9c01e80811b8237ac71b8e31030e213451c805b11950b1e58685cb0cda17ac162c2cb055709940fe41b7836e01c4037882d105220240878836836f1abc0db850500da1e3442c885b10ca1a7c126c3d70a8506de4b3896512e6043e28083d70d42150a026cd4d0cda15ec1f685cb0bd62c3413287b9091e139402686eb022e03a425c85110a26143425a865b059602cc7d586390bea32b452681450b8e155430881b50396075c155803d0c7a0a94042809d0eb60324087805b1232234c48488dd11420bbc3e8850a821f214c42f883f019f047c24340c99c1e382c7998e0c809b3534336857b07da172c586804d06320b2c2e2865b0b2a1532026cb0d0b9619b42f5857b0f7215342e5866d0bd618cc23f8489091a11ac6a684e50af60fb458682650c7a132c32d80b3009a03446a080cf08f2171417b858301922c945938a2f14ca2b9443c890f160e2a444cf82c9036e138412640c98ed603240878917123223fc40c88c311a6242446e88a1058e06dc126c3d7049a1832087c10f00b621b4442888310e61a7c33285070e7101360da81d50396075c3ad876b009a2bc45188883141e200c48b8255000e0044162805b1fdd013635086650e6a1cdc39d87010d66106c0268819118622d44698111058e09541e982ef1231013602d886d108e1d7441f801107be01323adcb250eb62c9c5178a0314ca21e448786a1058e09541778ac90a4d1ee613285cb0ede351417c82cb01a216e42a686090c7214bc538473384ca2bc439987cc8ed7136c26c89168193106c37e86b51f221ce433289a701922ce2155c5c5062216fc15544cb8cda15ec265859517e11ac6304854c8953143c25483ad01d112ce3ab84b301d1029e11a8457014d13fe5ae82330aae1daa053cf9b0bb6052459d84ff014d0af628684670a6e1322078c0f1057a1ac2301c2a314ea180c0b047b789362f2a3dac1f903f603423d9c4bf15de23841538aae8f4f144c732479d8ba610423cdc979015e35842f08abb012207fc27182ac8f33123c5e545038342057c281803a8f2f022403047958ab204d23c9c21302491e4610c8f4c8f1f00e43fb803a8f1b219c03888388f170f7c387478980da01bc4b4475b8226043c3bd46838d161a3c31c831f0b89162e2ca869a85db1a0c03580270b160bb46b6814112651a0e503811f15250bb6176858b0a1635b40a084f480d720043cc875b0fb20bbc035850a8127016c04942f185e21a0a3c1c2d509e51dfe2ed82310ed6) (ReplayFast.packedGroup 6 0x6ee2ed86ab04b60a2c14b81a903750d762e68a5d09ce0c1a124c35d066a0f8c508404d8492013451d4459815e25041de8ca30c2a143426085e50cc9038622c80e08cff060c50a417382e619de79281628ccb1e3c02b8adf06222af232fc38b0ee512a61bb84a906f10f762478dc8821f0f7408742b5812202bc15a8d608c5315e42cb854c8c2f1694074460d866a0f941bb460b95c240b2304cca309ca25022f2c3bd0dce0e1c1a6844b01d1171e21380008b8b175c21184a5081d16d62eb80e9022e114420845a19e3e11542a583528b2b03cc56c80b703d60b5466145778ab210341768410837f155c0df845305da10322b8c61718890e3e7b18d9886b712bc1ad4389871e0e2407444f18a9e13c22b6c18112451526649818d07821394816803f01fe131a2a1c21311ad11e60c8819f006611e40b0452786562472290c51b0d2d147e0c7828b01a1145e22d850f06a5142e0f781f11e6a0964186820488d312bc2518469167514261458a4b01a1141e1cb817b205914163da847689ef19dc16b8b1489c30a9c470898309821e0c05e44df97221c2c38944db95ea31241a944d99f8a125461480bc899b0e845ba44cb88661af213dc27b060d124e0b6815c891b09bc35542f985f207b2243c26108f103be28480ee890b0b6c2bb8f2484b7096c1308f9a88370c4420d42c58302048a03cc2c503d900a603c83410052049a23bcb15162211ce10f80d088df13c405b80bf09d21522235c3bf01d110862108445081111261e5839718590d461af844306a111060a08896883b084410a8e808837074c47a43fd86be2562081cb1f020614741a943f584ce33521f0c139117a2294188824287bf0c3c0a643d993263e7a1ebc20711550f4e62a869887970dec18e8b1314410ece0a0832287270c7c18b81790b5205821adc4a301d10d2e2f685f1090a2bfa18ac44906950bfe36f823305f31d840f842f79ee20212178c23d01090bbe07483910b6e15e2176c4e319560f2a170cfeb00010b462ac8986859b153c33f4097877a025a024c53100910b2e0348fd085931bb423b42c785323e9a162c261118d0aee2728492855715441d94289831e3f82136c3c5156d09ae27286ea84ab139c168424f8aa61b52126c51f176908062aa898883fb18a428b862483cf327c3ca4007800e0cfa0f2c55712b9075e23f80e8800f01dc0038124836f05340a3825b182d06d61f783948193080406441459d963adc1cf8eaa822709fc0ab411187ce16c2087c9d10afd041e1fa871a81d711f41f980e881c7060c6e6402580720f1c01240e1889203a2064c14704d902ce338865a814b075c7cc409587822362038c6d3049d01be2478f3280db045c50f406b88821bba012c3b701d1004618182f50cb500060088b0d05a6172c33685eb04ca00040e880d100d61a44012406b8022000458682d30b9619b42f5826503a203442e2853f00d618e202dc0850a260bdc05a8106809b145c537404b8cbe144432d402783ce294c1798240800319b4586801105a6172c2f58265000207f2011c1110a0201b41614001814a2c342e5866d0bd60994008802700e2008c31c846b0a5e3ddc522826b0af20b4c31e8b3b0a9a148402582f903ca0a9c15280eb0d3639947fc85830aa6154404a82eb009a000440a8775120223ec47f890311fa04441f0850105890136040804d000e016c0378d7080b7001c02d856d1646361c4e28d7e809b00f415581b7000a35a2025c66d0af2004458685cb0a9a17ac0118a45014a0994013863908d614bc29b8f7704d6197c7a7804c800302cc350804b000209343aa40b390e2016c57440018e6a1cdc362871f01c621bc57380010e29025604a80b30f4a27c44f489ed13ce138407040b3816605141ef86a10096150c39b871f01c6282c28089fa81671eb43d4810f0f61025645888af0ed222cc45a88b90a020f5c08980c8809b148459d81db00e20b4c31e84c501423f4c30c82ff03ce03ac06885830aa63fe40da824700d20254059811304aa22c445788b3116a013445c4255828a15c4164804b0e5e1cdc372871f04aa038c02d884084ab276c4dc82e1051105165028a0f13fe286426d80e081671da43a587ab0f62016c163409585d602cc0888095028a1a9412687790eea1e143bd877d0a020b2a126c05b0ff61fcc3ff87e70a0209320a2c78100b61ff204ac2550002025436086c30d8e1b947ef86f50e3e038c0a283df06b60aec485833912290aee293805b165105165588a51028a2402059c0b30555038628080e085571d743a387590eaa043c3b140b3855621fc444881d10f621d443786a109b2149c2808fdf01650aae1f085b50e3a1b942b68869109e20540a2c2e105760a22052c0270cda008c58685cb0bd6291413285790022029432f837105562cec2a681450b42294c7e942ab961a004416985cb0cda0aac2f540a5804e172c33685eb161a099401186390a5e0be434d85a10a99009e2e58b0d0cda17ac13280110046291431c85370a5e196c3b780a5004e0c440b682cd16763d3c26242cb87ae0b1214fc215196d029633685cb0cb62c3400882d30bd6099415381fc80d71a34012c65b053607f2011cb0d0b9619b42f5801105a609942bc8633004a008c068868d004f004458682d30b9619b42f5826501a2196c14f8170804b0e241c780e9096a)) (q (ReplayFast.packedGroup 6 0x3a3a385c70b0eb21cec6bc811d11460d643b3cf5d124600341cb817b178d1c2e385873b05823a2c2ec88451d861d8e649875d871a3b02385c75d0e761d6426585d9108a1d84649838d0e163b3a3b0cd8302820d644ee8209001e1f842168207010e020c711475d8eb20b046bb814106b208244ee800f0fc2081c21680870106385a3acc73b0eb2116474b47598e7611643ac8ead0eb7324c1c68eaa8eb30b043aacd7b08823a1a39dc73b1d36375c1608e8b0ea306043a5c9231afd1cee3a58dd10e76132c751874f149a3a7a3a7c3b31af11d2e39d874b0582373c2ec84cb1bbe29344228dda8e971cec30482c10e8a3a3c2658a4d1d251d1e0a08d7e8e77047439d82c11ba23a5c0ff8e9f0e960c8a39dc73b023a1d1c7428dd1058a1d2e4518d788e8f1d1c6e781ff1bb6225c3a4c1411ad11d1e30481ff1d1e1d161d98d768e771cec74b47438cbe12a239dcdd30c123a1a39cc39716e90b3616683768e6f0e346b08abb091e0e5c3d1472f81b60202385cc9307820b32304c5d909bd11664a084b50c120ef4651845902ea0d32382c20704111bb63b280008daf0ee425a837a897712ec15f456b846e113c36380cb0e4239147ee8f5f0e65124e0d0815e8197032c3828e42819708dc06581cb8dae3902065c735089e1b1c13a82370a963f74720872f0aaa072c71e870b1c9e392c60e8e111c8e393c34080cb04de192a065c0cb03e207bc0bd822d09261ed20e5ce4f03061bb40ab826f1c96032e7278e470d02160c0f881ef040e09640fd80df086e3844116869501a229cc0e281c7039615ec50b8b3f019615ac5a04735889e391237ec6fd1cda154c72d47339c92153c726472f9c82155472647219c92154472047039ca6154c73346c78e0608dc22786c71c8a38fc724854f0aa615447268e3b1fce3902381ce430e063904382c39f0e0916462b085908e0b3d746b94703846e15642aa86c71c7638fc3828e4c8dfb155c2a78e568d8f392c11b86c71c76155c7268e470dfa390422786df1c891bf636382370daf156471d46c78d8e390422782370dae39242a78e451c8e392c72686df88661ac635880008daf08dc2a586d71c7a11046b946c7846e1544724844f0a96391c72582e104de0a9478c8e3c889f1b1c29482370aaa113a363c5290df90b6e1098307084e171c4be8cb705b619440b945299c8e171c7254263885a098c5d6822103d214a40b0803302c5098e0f8808303da098c0f44509831240f215ec1e90a121252037c06f060d09a60378fc483fb07f4134814c846f08dc47b8e4a846f1b7c15e87031c8608dc38182bd0de21b7c3618e430d8e056c11bc2371c9904ce0a681328dbf1bc437e4521833a093c4528c070512148454b46c79c863f747248bcb1b8908de7208e45046e1c042b48e488d871b7c3ef46a587ea05320adcf210336229418883190836073430382af02b508de7268e411b8a133472241bd9e4227544ae819b044a08dc0de4409891e102215ec6a5057a1c0c7218e110de2393c3618e451fba0fac3688e408d871c0c0df844f889e392a352c2bd0e06390c3638f870d4a393c7228e4120460e7c36146a581ca08f453686a50a3a2bea15ec6f1057a1c0c71e8e3f1c9e3c2c39042bd8de21cbc15e86ef1cde0fe47208fdd1ebd0af6725872f0de21c0c722842705791cbe72587030b9e3e12159c5d705651b461b786d108051ca614087219f3e26fc0ab471f8682291c1b742bd8efe0af238ecb53033622b4790471b83363214605811a8e07392c47b87028e3307dc2f544218ba614dc29784c90841113e18385e30e1e113c22283610a72132238bc183120d1c565358a288e0738ec3818e4c8e1f109c39485e3066a14347db47038e061c2e71f87058d4635ca381c6ef1c951c061cf8b748dfb392c37ac4270bc60c1c1ae8720849309242f146f19f56392a377c5cf0a991bb671f82131e16078a15ecfc5057a2cea375c48f0dc91b660f986d88dcf104c2478fc48dcb10b40a446df833a154c26d8795051206da36ac41300011afe03e8c3901051896041813b0d7d07f62ab862503fa1bdc09c4505992e141217fc5d505fd1b4e0bd8b1c8da30e5c3a1460182761e54353817b040e1802367c43513b9142623c816283d307a414b85088d8f155c06c424988a61134221842706ba092407442b388aa0acc78f41bf8ba606fa361c3a11c9235546e246c1894a109235ac42d0bc51ace1b789bd08051ac620983fe83af14340eb455f8a1a157a316c4430435146e28d869285fb0bf403f45718a3615c2194c5530651026e7ff809a8c47188c48f862c8d5f115400f46a588ba0212350c31903611a7e2e986cf095e103a34cc3e715751a4621385e302160cd2346cf4f1ac21a342be446b876211aa346c2db018d0dce34683728b8334f455d85c081ff114407f801287770eec09a45778bb615da241c48308fa2cea2d2c4a30b4a0dd21adc37706f20ebc1ad45a18026147428985a08d1b107c30bc35f06690dce057837306b60ee430b401f803e0212132c54b05ae18e418b826518b90b5e2a5874505ae17aa345c1d307de015a341cf9d020919ee2ed86aa8c2b107c1ad42d785ae19ea204c4270b9a10222f2c1bd02be302c0bcc31102f10eb62f2844d0886197c1d683430ea60cd22f2c44d0886197c1b9c0af06b60dca1f1c5d5177d) (q (ReplayFast.packedGroup 6 0x180e1418abe8bf72efc30182fb14e90aae15584b28adf127c5e5450381be27bc46d44ef8aee110c2ac85db142212ce25984a70ead109625384251f890f660bd83d8884b13bc084421d894e1092014c029043a140c3df8e9e88bb1174334833b0916011a281c96b1d4108763d38005043a1b1c7e9820713c60b361048d82843b1e3410e88951d96104c0008ed2843b15444c340298f1a0014166856f00523a5c7428dd107421f22014c78d0f7600140148503043a1b1a281c5fb0e5a373c2668e92843b126c7af85031b9e08746ef40298f1a1eec00280290c861b1a014cfd30bf6081c70b80291b9d190e3c68503122236ea2b7c56f0f4e190a2b7c56f0c8737440c087c68adf00142ec856f0c861b1c7e982a7040e1c4c6ed87791b761cb46ef84331bb21ac46ee4779886a049c3ed817b0ef2377a321c49b0a063d7c7b58ddb1bbe0e5c321456f8bb2137c6e942cd8f1a00142b782cd0f7a1f041cf87811d0a0e7c00287c99ed61b1c30c817b0f8f248c6bc47819ed61e023e0c0050f823a7c7428d5d03420aa4363849b1ebe3a8c2a78689134216c23e0c2c10db63a3c1608a4d1ebe3a4a166c2cd0f4e1efe2208d788f4f176442242cd8ade0b3474b87a31af10b363df82cc8c87153c34486430f4d1efe002878d0db60b543638f5f0d0a1e8c6c38a4d00ba36bc13787b996320552166c0050f1a0b543638eab059a3aba2b7c78d0ade1f043de839f14fa1efa3d5cda50582368a2b7c7ab0ade1ee23e2c9dd1af11e9e0ab812704de081c5c4456f8f4e15ba3e0c7c10f8711046b847c18306055c1378127040e2e246598e968f7f38641608e168f7b3a5c3ddc2c11d0d1ee674b87e106b235e23d5ce1b1c4635c41ac8a4d150e389a2b7c2cb0f5635ec6c387e10b0a08642b747ab828227742c28eb08f4f17647bc87618ec23ab23c6c7a71d361eac4fe878c8f4f1ee43d343f18aa20f1413681a10b5a00ec0af83f11e211ee63c6896b1d891e36754878d1d861ece6bf87b1873e3d723d6c183073e164444b47ab9d8e1ea610982091afd1e9e76187a70f4b11046bf478d9d522934763878d0f4a387a3d3c2c11d151e966bf87a382820d6458b478d9fe235fa3c5c3b514211e2606d80728f0f12fc3be8aee8e871d0c20647858e7a182a3a1c5d71e3e129422a87770e851e0e3058fb48f030b5436346db891e126c36382a715b1062e36d818a8eeb05941378774849b093432d477d9f9213bc167460b81e6182a16ac2a711c203cc66582d51f991dee21a87e88cc3036c7a145a38b4619823bcc54f0d12232419347759a8a29246a6475d8cda19c41024759855218647a8862a8d3719b42e582a90c32012c32d869b0b9619b400844f7897e1ecc4708fd3054e2d3c12c82050ce213da014c43500511d461cf8f6a8e970e941b54743883e16d2385c39f0e3d0bf62eb8f1f08aa12c420682fd00263c8c18785348dd3004c20642e98aa21eba088c6890a9e04442e140a983020ba40ab80a906dd197606e88e4843b08d410e45038936246a166c0a10dd20b321e7c26f05c3172c17042cd8bb20b843368d4d054a0a3c1e78578812b14541a483d0800b083428180050cba35fc1668e45012a110476142cd800a35fc32e870b0a061d0c5278ea91d8e3d7422083971d862aec16647438952293c763465d8a0600143a88dd68a07001474580050a061164754865d0daf0ddc1cb86679eba35fa32ec0050eb9140e0028dab1bae140c7548d7f0c3f010c1ac8141001918266eb81890e95140e002870b13fa12162a18ec6800b1214281800511b2260c260838d07160b3c1cb8341086a3882281c00513060e346ec800511b20e5c2608503090a001420c88d9072e3d746bb455d886a1af2002c005090a1cdc7234485800a12142ae84591c82260c04a84c109c20e2c7568e97059e060c5138e1a8abb18244c1838d1bb212142ae8609890a00146e28e410c1238fc0ff8e491e9a084c4fe8e4c8abb23641cb84c10a0706040ab8f4905d1121624280050a06390471e8e3f0dae0d7c2a189631c9a19a470845038582138471e448593060e3474684198982260c15486190c56121420c83030cb90ba60c0803080c70f042818c92800b187c1fc870b000a09fc527897b03c6081c2ae400587f21c2c30f8cbb000a1cdc710400587f2001433380631ace36b41c68d6119261cac2df89231e9e05ec328816280c70fe430f870b0e6e235c10386bd1bfa360403182e91245199e30f87371d19187e1fc870b0c3e293c4bd87588c3f001438584591d0e35ec3bc89230b0605ec755816314960e3455d8d610ca234f42bc44a98aaa25e2002c70b09520014527897b0c3e377c5268dda8c3f1c2c13f8b908abb1cdc35e8ecf0cce3b2a002c0050e6e3762002c7430e6e1af421680050eea235c103855d0c3e360a3baca4d1d1d00161d3832303120cf401780051b011d0e26583fb8c3e361a031c0c3085a3d8c05583fb00c5187e0a08f5d06b2187a254c4a90e151b5e36b8742895312a43ba873b0ef3150c3ac44a9895208445c089631e9a373a254c97b0ef21dec2a186d70efa36ec6ef866906be05d4254477d8a860c8c4fe81411b0d1dee6e78b0113fa3a4a3bccdd3076635ea3baca4f0eb31d640ff877393fa3b523b5cdd303fe376a3b4cda703fe36ba3acceb1149a3ab239dce8703fe) (ReplayFast.packedGroup 6 0x11412483ad0aa20d1c159852705360a3c16d831f02e206ac02684b1094a0fdc074841f02310fde05483b5007d011606480a90bb615642bb83510f1611340224343819202a42ed8343049215441fb862d09ee0994159828d05320b6c18f817103561c9c2168443069212cc01f803b01b6041c5448e208e4f176c0548b3b0eee107c259462d87ee0d0c1248551019211a42ed844f075a0d1c159826f0a4e0a6c14782db063e05c40d5804d091e18b46f28f631b3918b62c282eb1ec61a82026c5510bb602a47e281490846190c22683490c5a0132350c1411acd0fde1a180c90d4213dc1fb46a18686092435083ad819209941d646a1868e39fa316c10700790d1e05484270d82178c08c862d089a0d1c3c782cd87de0cd2124c0c90bb602a41a882490f160acc2598757022e0b321a1c0c90152176c2ac857706a21e2c22684b3008b1d5c3218045066a0d0c3324687840e0be2301cd95108a365a28dc17b1a050eb62ed82cd056503261d68ea3075a032470c8219041235e2064c3ad015203245338e72875b146c1d682651c49146e28d89630191146e1d680c90152299c1fb43ad81920eb44b18e210b8e38921d6c0c90152299c3964243984e146c1a940c981920eb475040c9875a389412180a901920ea421683c509b70844513817b154200fa121c3ad048639fa1d6c7d90193090c1d684db0192099475044db89b6090c1d6860304ca3bbc7828ea30cfe384c36e8e348c070eb474f8243075a136c75085c71dda060c70c8a151d45136e74283ad84860eb426d80c904ca180c76986358e0e3892301c24309b603241328e9089b70eb426d8e8f0c06099431a4603875a136c74786030c6b38e45c08e6a8c07171c71186871da9136e1d6860309b625ec22746038c6a09947198f011cba180c7814635875a18d47198f131b2518d62e38e8c875b090c1d680c907ef099473f40c9815209142eb8ac1097e2bbc221844d1132190c813830708460cc431a821b0192013408780bd022a16f402783f6875b090c1d68e2d04ca171c71543ad84861a843938efb0e4e0eb472c47278e4e171c13247279df20eb472a46a19dc63b947288abf05063b842e38ee68d271a045dc44db81520ef44a08377095e1e3c1f786648487090c2ac80a9078a308c3d781a709b616c2121c5590492090c78285590492090c71c82430d2615641248f0d0ab2092410a87791f3e3c3a349c55904923bfa343c3ad1cd1090e12185590f01090e2ac82491c4a1de42ac82490152160c1f087270326327c0b882431d1a3b6410a8f9f1db5090e2ce8b2f0af503e612180f9017d16a61428529893e3d8a285c17b14d2305a1d6c27f157d0dce0af816105ea1a842d4409b8bb6026a054c0a9075a0dcc1c685e31d9902a6054850b015214a475d85f504c914a60548ebb0b8e3ada132c249084e178c1ae8443089a0d1c07487bb04c911a605783ad08d20522285c6371d79114e26e84fb077205d21efcc27200a1a4a1ebc4bd057d0c5e1428ebe85fb3a2475e8281157d0bce14088da85d3400c35383df15f10b6e1238686859b085c1798247062e0ac2159c5db0a15085e0f68177040a0c3c15841bf8506078a0b4c027069502a60df8217015205a46e882e91bb6175c42280f11b9d05a610b80a902d20bf46dd4169837e02a43a48b0e81530ba410b82b301520bf471140a9856605a410b84f717a206fc29483a5015203c470b8f41040e3d32159c1bf042e05a427b852901ba1e4417485d709be03c47474169837e0ba410b85d705b6155422982b302d2388c1d2818907ae3d320b4c1690a5203743c88e9f04220b323c8c3a513310b6e17481bf042e0b6c3e782fd1c310b6e2c982db0f223a7a16dc2190bae1efc7a682db1da51efe5138f4d0f91164e75189771da90ba617482178c6e085c1b185930f7e37722c9c21706c6164c3dfc5db0dea109c12485e3043a1efa2c9ced9042e06fc3e387c10b251f1e2ed83630f9a16847bd8e2504321f1a3e6c5db0bf5164e7698edb0a063a4210bc7cd042e1f5c6e887d7037e1f6c7518ea51d3e1a041d281890b251f6e3e687d98b9a3dea3ebc1bf0f9e377c3e8c6a31ad11f3e3e681bf049215443e887cf1c4e2c0471147d184222c3c7a681411b051f3e22a85e28f9b3a843e681bf1bba15542a88ed316023b623e6c0d91d4206fc76c87cb8d4636123e4c1811d1d1f1e7a682cc8d63302c83041bf8d6216940df47c18bb63dea3dfc443068e099425987bb87220cd22d0c4551676176c78f85a115f906fe35881bf0ef315643d741bf8d6206fc35887790f751ef61cb842e8f7715641248ddc8ef31ac42ac87790f03092475047798d62156412485590ef23b6c3948e908ef33b6c1508ed3074a3b643a9d03d02f604a217ec45515820bf2396ce7f0b8e39ea389c5e31cfd1ac673f85cd1ef6373473e8bcb0d53123c18345038a0610b43548bca8d3b104c2168fe285cb0e5c59842b785ca0ada212c52d08491a361c68f688b4311542d0435d884e0d7220dc38d0d19071e0e3841a8c1b0e1c306451f8332147a334c3f30b4d190e20f87528b4b156434e4519897a1ab223bcc9708ed13f61c6857e890f0e2c2d242ed8ab20bb21fec55507f911c60e3848687cb155c44f408f87ca023a013c259004d008e2388022856f13f415b410d821a1462161c10d0585)))) (q (q (ReplayFast.packedGroup 6 0xa2e1458e791cfe39ec3898121071a0d743488aba85170a2c36183b5000a11a47648e45050a2e441b08dd688d30e3c234818d19260f0425783870cbe185459d84470cc90e3e2ed84de85170ed4031828b1bae0afc247867b04de37141c78db685170a2c6bf861f1b550a2e15f84a30cf60a2c2ed8005024218a421385e314ba18342af8c73071a0cd2314c2551d9a0e343148aba8d873a2c301cd771d22178c1f3c42d13b90ed61eb8d7f07ae0ed47458005124605ec0c08dd70a92387c7f881211d8d0ed61eb860280b70ed4111805b1d4e35f41ac81410fc22c5c70e43ab8b9e3aea02dc3e7076a0014111805b1d2e3a7c71f8ea507561b7474243ab9af20d643f08e191af200140a083b31ba2248c1d5817b07621abe23085a7006d016e1da822300b61d82321c7a31b05139e30f8dae80b70f9c1da80050446016c7208eb309ce1b7474344e79af60fe40a08eab000a190c1c685e11ac21cac26385bf09cd190e1918dd280b70f9c1da822300b6060c00286431246362234fc39715763b42321c1830cc22aec1cb89230c8635ca330c4411b0111366c083b31bb1016e1da83e700b6088a0dcc15f02c62bac0dc88f480b700141fc805b089a19840a083ab077e0ec434f85bf1da23d3c6238d60875700141fc837b06ee3ec41c385130b4e0eac091469f800a0fe4491817b02c609bc34f85e11ac2292c26385c109cf139c7a7469f9c8e12746fe8f631b5919866b98d890c860e5c55d8d808c87127453e8b751ae2361c02e8d6704de3d8c6b7444d9aee190c746405b80b60ecc3218dd880b735a41d38b7514fa0d046c08d87089a10b46b0805d046a016a1f3c3b504460f9c74b8d7906b23a7455d839706790f9e1f38ead0ca7360c765864395760e5c7ae43e787ce00143218e871a7229d42fd81c50b9e170420d8eaa8c8711046bd43e7800a0f9c32986431a7229d42fd81c50b9e170420d8ecc8ca7110442285cf1b09190e6bb8e8d15760e5c3678b750682385c749842d046a28ca1f3c00507ce108c69c8a750bf607142e781b10b820c3420d8f2487cf060c00289231b022aec2f083d107ce106c316c5cf1089108e3a28dce84470ed4111862d08463a6475c85db0c6e17ec7444637888235f2211c223076a18b425e83d71ac23a721ecc4bd1f8a052423d84230d920f62316ce9b1d8635fc2208e8b0c0717ec2e78ec48447088c75a8ea70b4b3aec2f1842d0b4327746be422384463aa475584ef1d5d15de213860d0d3d088e1da82231d86182400283619d823b141c685e11ac21d9439584c7066a14dc1b04223876a088c252cea109de3a72111c223094a3b4c76584271576178430683d0894b088c25285619b8a06244918d72894b088c25288df08d311a46b442238446360c293c35902821d9a111c0050a2e088c6c4846986b211a228bce471c9613be55d838d084e178c7d983348967156c2a644a58bb611a41ac854d1ae2029c2ad42238bb61b742a6855b08d20d646c08d851aee088c15e4469867e0cf421683970bc62aec76644639bc211561d98d88889b36ec1d98d70888737843408dde8447088c0fc8f9a876b0ed473b43f78bf6173c73f43d988d60dd21dace75075b35d47ae83971f750d4624c86b28693086c06f434784de40621a1c54b14510a2610a843701bd05760ce8f2d114a0734144865302b90cc656c80f30a2e0992196c42d008d03e656c80f885b7126480c42ab808a0b6c763855505550b6e0228d7f0d460b6a148c2910e610b6e0228e790ab20b6c155c04505550b6e022855900ae3b1c5338dd71d8a3eac76486c31d860e943a942ab91ee3b12132c4c309d202da02bc0451afe3a2c02b8045028215b43518441161e375c7638ec3135e387a02bc0451cf21564745872900ae3b2212ec4630f2909365e583a5030e3d2c46d4249860a19841b7424181e6118a10dc42d043106fe15486190c561a6c79282dd0cde09320acc3d9120d03ee24c86d0819301141e68353007203ec7da40a98ac2163a02bcf171d89011602284550152015c1de8d5919460d342a5832d0819015e02284550bc63aec064804506c6015c2d0804500ae05640544057808a115402b85e31d41041e1378f6280af041c08e805706c60324022863708aa178c76c844f042606fc76d40578152011431b845501e60cec519825d04820c4417d803f006e0ed402b415981e61d7a083c3630192011422a81070e4e1682083c04508aa0564083871284330cec519825d175a09020acc04508aa178c73f80a9008a032422a85e306c6156427d8351008e1abc2278035182e081c7508119947a078a083ca6701510326054804508aa175c3a1404d9d7a3a643518d7c808b18dc0648469008a0b0413285a5009a3b647128e7f043208246be404d8192011416082651db2032402282c104ca389406480a9008a16943e682c104ca0acc293804d0232108c20f833104360d3401f80390c8605ec0ac8107142a3bda08cc0c908d2011405487cd05822cec7e2844d0692132429c8664809b032405480450b4a1f342ed82c104ca0acc145829705b60c7c1a8878b10221d5c02b844d091e3cfc3c740458686032405485db008a13dc3938265085a110c25982ab076a13bc159828d05320b6c18f81ab007e2c4c7e284131c4e176c02686031fc6380a026ce071fc6363a022c0c90bb6) (ReplayFast.packedGroup 6 0x1d0a3a4cf6b01951d0e1cf870114fa005471344eb818e051431a839f09d61d2400a87430eaf1fa42198ed88e9308c42e781f104de1d161cf88db0e873d746b444eb846200541cf84eb16ea3b62399c23101e628cc7c98ad689d70e7c2e784eb03e2032c137849b16ea074231ac24d09b332cc70c424d873e0cdc7b580cb0e6609346e8433b818e3ad40638d7d028a0cea18bc183108a055c2ec831686773a6419b805b002a18a475e41458676031c0a284119d2201bc744433b89b20cec0a2841100de18d473f4411873e0dbc1a0870b091e10b43ce84110a961ca4354ce29185a3b7226cc33b028a031c35480c7028a0cec3a184d9073e0dbc1a0870b091e10b43ce824d088608e46e647438e861aa41cf836f06821c2c247842d0822152c394824d1bc11d0e26c86a9889e0e7c1b7833d0e16127c1aa870f1db513661cf836b06de0cf41be848f06aa136219dc0c706760512226cad11d7d0cee19d844d0c6f3d746be444d874e37546be844d1c390c961928138889b36a46fc844d1c8609fc25fcf630d523aea226cdf9011201040bd81571d6e09bc1408ebf0bae12fc57780bd204e043a020c397007e00ec06d804100ea0ce4005433b9afa3d7419b8397074e37546d48df9067605ec0898157089e0a0439884bf1d7d0cee816803f1c86036c13f8cea828b0cec74581450f4a39e219dc145018e0cec7448e711966385c211c423018e3a241cf83370e663a2219dc1450c6e32cc19d87c31c290cee0a28637018e113439587ad073e373419d90230b663a0c504816519da39fa226c72b089a39ea31bc0c71cee031c31b4145828a3a2c3a18e9519363a4c06387011d111d0e0638e891966385c24c872b0e732f2c6e7472b873e0cdc3994145818e051436bcd7f0f623ad20fec48f0e6105160a281fd0e56326c36b87011db11cce1b78f6b091e032c398c2cf0a72224c30546d799360e7c00086d70e5b3d746c3472b83fa1ec41cf90231b1107f60638ebb028a031c0fe8c9b00023af436bc413119907f60638ebf1afa18a475e81fd05e637520fec1fd1af918a621989dc83fb07f43678e1c83fb1724072823d07ca064c0fe46159d6e3dac46d8dad0d8e09bc12444d98efa0cd219dc39f1e3505160638337028a3d746c040c7818e3b2c19d84ef1da50cee063833b1d963b0c2af8ed5091732b476940c7818e122c26c8abb072e3d746bc44d989160cec26c83bb0a830e3452a43bb89de0e3455d8d6108361a6430a83351f66150459683ba89b31364245833b1d16157c7498cad1d21136619d84d90c52326c395462989b2122c19b86d689b3122c1c684d9186a353434c80ce89b3122c19d8cad0c523b2426c8ec68d931a04247864a8c531cdc24544d985021b2480c448b867618a47468ecd09b2122c7238dfd1b5a09fc6c0840993ba3d8c216840889b33b0465684d91d9d1cae76284cb1db11c9e14184a28e270e9c53e465381e6027c00f8653077e117a329c0f3008e012460f807c8c53031c74e433b8ca60cec314871309de1cdc73c47139cf60cee19d81830e262aec09183970ace0cf2389c0051da20cdc1b1805b0e2e0cea314c33b1da618a47668e7f066e001436bc3610cf3358420d84ab0d32170406783190cf213f2314c33706c6016c7668e7f071a0b9c0c181131c950cee0638e851ce20cec747448b897a0c1a19dc0051d2a37cc3148e8b1d1a368c748833b1c7a28f4251433b871a2aec6b085e108460e5c1d884ab03ee29f41a080e9066a385c216848b06751b262478d608c533a342778e908c070d8c2c6c33700b5145e2ff8e448a13004c19a44eb81e6173c0f68a3300fa07e456643d7874e1422063c33703b60d8c063805a851b076c1b1828d00b50e2633d82bf041a0f5c137848f002a07441c484bb9bfe39247b18dae871340647028e4f1ec636d20e8ce031c9a3d8c6d940c7818e0e24275855f071a1b5a063c0c7002a3b74767838d1db2353428281d11869031e0638389002a18f41b08ece818f0e2427080150976031c764855f1da1031e2708389018e173c2758d611576123c1cb8f5d0a2d161e340858d0c8e16cc3318f4e8a2f360c6bf868114fa192c6b8826f133513ae1c48ec109b310cc38940c79d9a358420d85c103a20c6406384fc89773b1c39b8ece87130a341c484bb1db60f762f183e71b110e261c4838d0a2e13bc1ee44258876037a1eec603050a361470083d91b61085e2ed821687b33d741ee8f6287133b342f183e71b01085e10b8544851b10f425e83d90efe3f140a484d9084a1b241468b8d06ea1454084406d883e01b21adc38906b511a61c683770b2e106a1b0c38d1ac2178426385370a7213ac2c3428b88361a642df405b80b60a2c7538e751d2e3aac757838d0b9e37dc6d38c931ba6160c26f873b0bf61aac1bc83611c810a2e02d828b0b4a3a640908ebd08d20d646be4469950e3ad2145c28b08d23a840e084cb1d4511a614584691cf604842af8e8088d30a2c23481210c5210cc3328c93071a1c4e4ee8d808ccb157c6ec46299bbe1296649838d1d9d11a60908469099612922afc7391575129609085831db2380c76785cf0dde35842fd86ab0e660d846d943b59c063b747268db3076a128e24e8f6288d311a42658ed90b9e137a234cda30c3e35da1dacedd050a3932145c28b094a3a6a1b0c26f17b1)) (q (ReplayFast.packedGroup 6 0x147474145ed9bba39fc6d88d850a3b06244024095866e19741b98361072602541a0842d0a3a143c39f84c68a3b17242a6836107260ddc7d88c4d0a5e144c2f640958b9215341bc837b1a8e313404a83d10a5e14742f6cd4f013e17b430880808cbb0cdc32e84b7068210b405a86cb15761c62365c3d10a7e007a05ac0f5016a058c36581608e330ddc3bc8387189a17ca32ec37906f6351c3c083d08c670e5c1d38abb1bb1118620e8d7108c23d722f9c5c90c661c62230c3971576388220ec0c703b610742378397076211841df85a7006e0d042168013010a007c03f82290a6e22fc23c84c71ac20de462685f31d9911be1bd87411f6214bc289801e883b03cc16e83d3072e0ec42d38037038608a45a18a3287a70ddc1e683870b4d07f60638cad03fa3894122cdc70aae08f407286bf07ea027c29783d3153d07f60fe8cad1c4a0856063823d136a10b4178808301ee22fc1e9862683fb031c6e38cad1bb9039e06381fd083a039c12286d7086a085453e839f0b4211bc6be80071ced16861cf83a71ba911be0cd86190b41039e07382459d8e297c75a40e7866e01a423281db086a1b5c10a80e7048a11bc7ee8275152911be03481db048a1b5c21a865d042a0cdc03484650d022afc54e826f08dd1b5e6598ebc81cf1b5c3d280e714411b5e1d38c2c8cbb32cc75f441d83fa031c20e8005083215740348ec71cf23914224865d1bad10760fe86d7083a157476484251d8d1b5e06380690aba3b1c6168449074e375a2c3c7131bbd07f606381fd0b0e1b5c3cc80cb0f763b1c2a18e788f771ee421988bb0a8639da3ccc0c70b0e0aa43cc8ec71c3e39e43c882131e9a375a3ccc0c705521eec7138ebd0f221d643cc8dde8f77031c30c817b05521eec3c885fc8f77410470a479181e62b6416e8cc68daf031c0fe85870dae161c3c885a18196168421987b98ea23af22d0c8bb0b411e462c382a90c3228840bd87911d6a35fc6eb839f0f6320146d547918d7a10cc75e8db31b0e377c1cf82488d7b26d41a0839f1ba9161e00285871d02132c73c45878b0e0f6635e8d7f1b5637ec06183d91bae0e9c021880500321bfe0bd816502bd0f660cd8a2102be09bc0b283d906fa3c9a2c3c4190f2239120fec1fd0b0e1ec437f45fd8bfa1e9237fcec90dfe3ad23d8cf8d01423d7c76e828303a1161e0fe85871d9236ac6fd82831ec6123c6b08ec08b0f132c76e8e030e4e36ca0fec58701961eb43d881fc8f5b1eb470f41fd818e076c0fe8ec71cf23ad4580839f1bae2d0c10c47b38a1a130c29b845e8f63031c19b87b11c3e35fc75a839f1b561dc46eb834106de0cf4182842d091e0d5406d86ad0a111ec60fe87ad9c4e1c0470e47a58e0237523b8c19b0e62267407980370ee228320fec1fd1dba3af43cec39f204507f619b84330e0217f420181fd1ba9161e35e8ec91d8e3b0455d8d61072e123c2c347919c9a157c72345158a2a01223c0c0f70d591de61bb837b096e197a35ec6bd0e6e1dde2198ece85eb326c73c42178bb61ccc11886e10a8a05dc10b81f905620c4417a814d1f8d1d9e0ed805a8a570e5c29547618efa103a3a2cf4500611cf625e80f30d5a0b9a38fc77f046210f45e8807d98223e4c03e8447013d038e17980e302ad1ade71d87d51b991a0e2ed88448c4b00142708e3a8b4b1ed466f4595930613043564423a0a63b1a17dce810c5a3b6214cc23d0c4a0f920e4ce150e2e38a20d5c0f3154628ca0a2c0f3007e0f340e481ab05320bec2ca40c7818e0514211452b8ee21a0c01f44238846360a267c71f16623b5a211c359067e10b42f18ed2882303a439e8335073b0fbc13583cc818f051476180ef028a3a3c0638eb9073a392420889111c4510462918ed500ba09bc6d7849b0f721a121cec1451b060e743678e22873b05140638eb9073a39f46c18e8f1b5e10446ed83a103022012208c145018e3ae416a8ed70932108c1b7439d8e6600546ed820f899a3b52077c1451d3e05147618e8f018e3ae40778e4904fe36bc24d8f631bfd03be0a28ec3018e3ae42088ec31c46360c53e84350142320464183a1073a0e646ff8c7f1ece02244ec8415099e01d4107852b0d6e03ba208c1451b063a3c0638337082239f421185a51bb606044028dae8b4b3ae40fe836e8847051474780c71d720e5c1d08ddb205a0f340bd81c902ae06ac137830d199510460d78ed50aae1ca47c38ed6835f3ae419b8433099a100c0fe8dda828b06bc0a28e8b018e10420a2c1af018e3a241cf8745035e031c74481451d0a16942118e708e8b29f470b45a5873e00545ba8e9289d73b646168e2488af115c3ce424d84f63a820d7c24d028a031c0d7844f09d61d142d2475f885a178c75d44eb9d320e7c1b7870b093e3a920d7c24d09d606bc3a2c39f06de123c0a4842d1e391d0e20f8731080a011a375cfe30dd60dba275c1af049a051427546358ba60dbc1c1834089d701bc75041af828a0cdc02d824d028a031c74c84ff018e09340a28e9909ee3afc2ed83371d7a0f7c34084eb1baa06cc1d3818711b60d04531826f085a06bc24a8d2d0bc60812275cd7d0e66387421d89dc8677036c2168c10849b0cec3d9833b028a031c275824d0c6a11046598e148c6b32cc6b8424d849a1c0431a805d04de1cac3a246359d0211046c344eb86760514063863509d6) (q (ReplayFast.packedGroup 6 0x121c30684af088e03a20b6c0c7000e05b475b41b9818e0cdc3b881af9c3a10ec4af416d9cf6039e510819b037a302c21e82af061e0c440a685de81470c7c11085a4812b076c2c640819f9e04b40cd83cb02be29d447a83b11e2100461038229047625f40b680d0800f0044761800701023ae404a8e23086a031c1608fed1dad025675c80950c8639f204ac0c7002a3b54266812d1bb502060088095018e001c160836303b60cdc04081b900b50206063800706c6076c19b812d00b5001e0088ec301023ae40518e23000e1dec6ed40079c4610d474f80c71b06039c73e8211000d039e6c18e231d3e37fc6e38a611da9028e00880811d86039c75c8ddb1b06028c0d784e71cf906be6ed83a116ea1c6476a40a39b063ae406381af1cfa083c0518618841f3ae41d090231dad06be245820e81cf00440408eb91d863a7c6d78dff01ce392424d87271ec63b2c76b83cf1da5039e0638eb9035e3b543c8826f05523b5c76984990b921c52040c011010202566ed80111b063b0c6d784cb1daa122c30f8e7c8103031c0088e9f1d86025471180e71cfa150c76a80050101039e71180c70892371c76a4095818e00447618e9f1bfe36bc04a8e490e4e3b5c0028e7d114e132c76a40958022031c20c80f307a60ec42d38b531cfa150c20e8ed480bb0e5c59982510639004600880c700ba02541608e9a812b004402e80c705820044063805d01ce374404a874f1ce508562478758812b025474c870119363a8a073c0c700ba025474c84d9018e017404a872b1d3102560028e731936106471f800507b239ca02ec0e71d36025402e8e1f1d6a0e7c111839f018e30b476380d38baa17ea02eceb5073e3b24063833705ea06cc6eb82151cf206241eb8ec70baa08d4069805d177e3f7413a8a5b08e21d1c4fc42159d6a0e7c6bf82151b550bd675a839f018e0d5c111ceb51fba0dba04ac0e71d360cdc1b1809505ea088c00a8dd7074e30b476342f5812a01a4063836301ce3a6c19b82230373066c53a836103710256063836301ce0cdc1118e1f1afe3a6c04a8dab025a375c10ac34106760c12096c12d05e9039e17f84351e3a163407382ff09aa031c10a886b060113566598e98842b0bfc07380c7042a13542fe86d689ab10d40cd8a7507250bfe07380c709aa13d42ea82ff1c3a0e7c2fd874885ff135407382ff09ea031c2ea8235177e032c19b875100b513d6752879d1d31135607387ad042a1354063835701963f747af87b887273f7420142ff81ce031c1c9855705fe3a9470c8e99114e126448d8dd087271eb410a8393025a13562d086bd08663af48118edc825b28840cd871b03d23e2c130812c87270bd43bb86bc85eb08c40cd895d1f1604b413085e4842b3a8c3808e9881cf0cdc1b180e7042a016c0638cad1b8e0bd210ac0e7048a0854301438786c6016a122cb551575085606380e7042a01a475181b90b0d085606380e700d23a740dc87130cc906e6510819b054606e2073c363066e016c0738215002a386210ac0c71b8e005412282151ba1039e1b1833701ce016a1abc2a30f21039e0638357066e039c050836081cf157c073435789963b3a04ac397074e02541e58dba8607173c76d40e79d46389c7268fcf046217ec53a8d391fae152c1854095872e0e9c230846f1ba203942e785fa80230254181801101ce375c1ab89771cf10d5e6568ec486070254008855d060310d435e42f594fa03961d38ddc812b004407380c7012a371c072823f9cf20646002878d1d6903966e3819101ca29f20c8c435000a050e4ee8d74812b031c04a8dc712c639e204ac0c7086a02040a18cb3012a35f20a1c5570e3a257406d88c481cb0e7c04ecd7d1b8e02567898e7681032d540638dc700d2076c1bb837b15760e1c62685a70fc202043a083931f6214bc289809d007a06440cf8143047e159c27a408186f60ddc1c38779096e17cc7664011812a039c072835700223ad43c682f4802316840088dbb193638540c485910645004664d85a1018e14743a485d10c5618640e281b106820c3418183010476004421685470c4e020433684d48a3b35f41788e7686af031c0728dc706ae13e675a878d1cf10d5e06383571c3a35c470a839f124605ec30c874886af03dc1cf8f6b01960aa43c840f79afa1e8c73b40e586ae16840728e1f1c52408c70e40e58b4203946eb86cb1afd03962d080e50e3203da21fc6a11b4103962d080e501ef03dc28e437f9b3236841d98d6681ef168407b837f204635f21bfc5a120460bc61d98dd481ef408c73b40e5847a039435e842d05e2020c07b88bf0dee189a1abc3571c3e38a43ce8e1c86af17d43198c7b18f23ad46bf8dab073e2b741b7833d068213441bf84f906ae10fa319c6330f02032c7b58ebf0f3336a43938df88f030cdc3988341085a011c39fc5370a5e130a319c397073e3afc6d48df90e4e032c29cd02d079a012456f8539075b130c167409581ce02540638005075a031c20c80050c66326c70a46338c661c647ae8d748e33155c11e80e507ca400c35286be875b371c1d646cb8d960ecc73c46cb81ca05ec3d8446187a611ba04ac09501cd07f63568378812b07f423080951b7638541d381891b7635c44028d9c812b031c0ed8633012a17b232ecabb0bc2106c34c83d08c230c3418c81b1181514766c48de11b6a) (ReplayFast.packedGroup 6 0x8d611a8d750e0e3e7c6b8821308ba361a11ac2ab093208d42aa87171be23a045308e1502eb0a040ba423586a20aaa0e4ce951d0611046c440f9821a02ac2ac80f903921564155823506a23a5211ac5590e52083e6f08d89074a061c4028db481f304342ac80ab01f2072674d83511d4903e608680ab055603e407d8e9481f302ac086855906c603e439481af855615647028d891c52298476e88f71db503e62ac878b01e6182c38683c305ee081c11e81e304de099407c410d8156018474b8eb31d0e04340308ea91d663ee475782810932104c1a1872882eb0dbc2838156815702ac0e4806102ea083c0d78e851af239cc6e888a3058906be0d78d771ce2373c6d18189100a3d3451383970426385c5368e92835f062c05781af0453178404881f70cf1083e74b8eb31d0e39d45688dd283933a2474c8dd505e63afa0bac06102ea071c0c58e9d035e3a320e3c2b51ac20bb404841af85e637620c5ce951bc236246da81870d3e20120bace971d663a1c07fc2f31ba502ae07f80ab1d123a6475f87171ced02ae03080ab021a0ef404680af0c163a7474681c90e0e39ea086ce971d0e1c5c73a40ff80c203fc7538e891d32056475f40ff80c203fc4a48eb312923a5c74382811d5237dc2a58d7b1d5e17247588a611c3603cc38686530a6e1b2416740ff80c2043407b84ab096e03fc757410d80c202ac07b848f095612dc07f8e971d0e3aac1408765145103fe1de80af0ab20d3c1af80e881ef358475583bd0ab20d3c024817506e902ae759807d811a3b42030c013018e0b04037800701ee062c0378d8300fa39f46ff8061126e388a030c06f018e001c009802101ee0d8c76b8c8300d202ac6d78e491faa3d8c061826f04fa0dbc24a839906da07cc03080ad0702019c23a810c81ef01bc00380130bb6031c75c82bf0cf617ec247826f097501f60378013000e031c00a8ed501ee3ae407f8ddb00fa0e846168e2281ff01bc0038013018e0cdc0968d83035e388c7e18dff040e276207bc00700260e2406340ab8bb60a8c33580f315b202dc2538f82812b3e2c7c9851e80df004c06382c100de025400380130bb608ea04ac01303b60cdc02d8013002a01bc04a80ab0b423af46168e1c8157001c19b80f70155025600380951bf203dc70040958026001c053806f018e01f404a8ebf1cee37541eb8ebc812b031c0038013066e19ec146823504de083a03ec5db046215145df8caf00f901be04a800700de38040e38013012a001c1348413073e03fc31a8e270dd6361a0e3c5f5000e031c00981c7012a01bc1cf8c2d01fe0acc71482a31662384207fc007018e004c04a8269073e0d8c1ab80ff15fa1b941a040958026071c04a420f9d6e36b47238bd9057d071e0638007002621ac040812d035e081c10f82bd038e38841cf8c2d1d9d071e75f8ebd084a38720d7c19b0bb62efc098825b038e0532009c013035e376c0638007008218ec724820f1d720e8426741af8026360c0d785271cf906be00980c71b06001c020863b1c9228846d7826f1bfe102476940f581e603d2020c013000e083c75c80410317376c13d8ed28083004c74f8ed7041e001c0208e491faa0a0c76984270b9a28a2020c013018e360c0108e9f1dae3204641814f008239f40d78e23144e2b4c587827304f204f409f818a835f083c00380c7066e06bc1f382188083004c0638d83041e0cdc0cd87711bfe388c04480411eb9083e003820d0026001c07b8ed283cb081c0f241b99c4e258c74040038336000c35841799816046e07e82ae81ef15dc08d40ab846a3b32009c00700261c2c0038013018e02ac1068e99037208346e38e7712c603dc70e40ab800e1c2c003820d1d3202ac3af86bc8157031c003820d1d7a083431d844f1b5237e406185431cee288407a826f01b602aa08dc4ef041e08a204ec73d035d004e04e8013000e0e7c31a40138026027207ac31d16a600c61f485a680270e7c1b18007018e05e4009844f0062246c11d849f0b9a3b6a018cb311bc1004e009839f00de17b2009c39f06c601bc11d86bd06de152c216848f15ba102c1be84eb0026036c07a803102de3da4369811a80633764018817b117a179409a425184a21fa211dc39f06c6094435e417986c6001c0bc823b089d09461c1836e84770e7c037836f093e3b6a0bcc39f06c6001c063829d047609441cf82f512c605e217ace2705cf150c70a423b866e08ea14ec0c706c60cdc3b8828b185a1cb2145cf5d1ae1000e510829d0336057c18f81cd000604c2128cea3185a38620bccc2d1d0103962238410813b001c0728179013a174c2a685570a39027600380c704a20a2c70e809d1d310a2e584845701fe2bf2128c007018e0cdc6be81af1c3a371c73b89371bf106be3a18b0882f30394063800702da15dc76640e581ca05e475f81af0373168431b41af9d7a3a640d78e99000e36a46fc81b9089e0a0c25f41b9800e3af474c80c7066e06e411dc7310432156c203423589de19720bcc0c7000e05b6277828a81cb05b475b800702f20394114c337045103960728ecf185a38820bcc337000e031c095820f01ca3b3c76d903d02f6058c0af8c0b02f20aba095c4bd02560b9c6a383d10d7214620b6c0c702da088c74e4229884e173418385e3090e1534257846708fe0b5a111c5431d9d083e21383070bc6))))) (q (q (q (ReplayFast.packedGroup 6 0x11410980df0d6a3aba04bc0451cea3acc74b87171d0d015e022812a803b000c02280611af6025c6e9801d1d663a5c02b8e4105063abc21385cd1452123c24f80551d4d015e001804500c235ec04b8dd3003a039c75380571795039e02284bd00a9025e00e80610006011474b809701ce369c0228eb31c823a9c24f82831ec637da04bc04500c23a5c07a8e1b144209bc55f81e303ca3ac200ec0610006011474b8eb31bee3a1c07f801d1c82025c7538da7093e0a047b1409780c20eec0228eaa80af123c02b401d808a3a1c74b8eb3003a3a9c04b848f01ee3ac42ab872881ef0a040ba8abf1c35025e0228057860e3aba00ec4bd01ed000e04b800300ae007474d8ea5039238fc74c87f90826024474e401d80ae025c001801d0196056c10c80cb051236dc3938d9885131edc3cc42199bc21edc75f401d80ae000c00e8dfb1d9235fc6eb8e45050636ac055c0c300863d8c4d5801a803b000c04b80570156086400e8289052236dc6f882eb06450a46144872706fd0a26094825302f60e5c81e82891ade36dc4028d9a85130a0c24e872703a232b46d8401d8006025c02b80ab1ae6371414683731c7605940c4801d05120dda00ec37d003a367a146c12904a605ec144c397100a367a10ccde11b120d8c08683b31d0502ae02b8003015608641448df30faa36da144c7271b462d446cc42199c7a371478588da8157393c6f087d51d29015e04b80030156015c74d80d51d3209d410c8e851c7e12746bc8df5016a051c4518da511da0a1e06188b6843338fc24e8f0b1e321b447394057812e000c06a805702b70aac75a4057812e02ac001805701aa3f740658275016a1e640ad8be717c622542018f6b0d0a11b426b839b07463e5a0adc147050623b40d7815b116e030c6d88f550a8607420d7cf631b41056e39386a081ab0ef46518741065e0d3202bc09700ae000c10180ab012e06bc13a8fdd01960a0c06a8df31bf23c641688df081ab032c141815b0432051c4ef843f018623bc06a80d706320b6459042699d123c6473b42198ab2261c7448da90186044c477817b01aa1e5418c81b682b73adc4d0815a835f0ef40468e471bfa056e141849d02b63d8c6d18f191b41056e27d842d18d502ae04b800301563a940d780b58ab2056a055cea51d92000c72780971d2a28f478c8e830ab20b444bc8ebe812f018474b8df7000639046d380611d661c9c7544003812e000c05580b51d4a072474d849914ce39cc35984030aaa10b47518219183a386210dcde5183a380a05ac003012e02ac15580b5035e126410d8269179635a2134cd751b0a3d544b18d871ae2084c1a4421b855602d40d784991796086c6e68ddd0d463d546ef421b855602d40d7849904d205bc13c8499050e258c2a184030436389a143ce81051238541a38cca84d30aac24c826904f315543594269844639ea0d7ce831b121a8c76e8f551db502d605a80fb055502d62ac8d891b6a02d46f083a5100a05ec7688a4b114902d607a81ae812f000c05580611bee3a5c75480611d66025c73a8da7093231c4636836f08060e6c1d1836d0a863ee44b18381082a01aa04bc4991796374c07a8e1b0512371c7584003800602ac04b80b51d3235e46e881fd1ce6228c19140b5812e000c05580b51d6a35fc1348e7904f209ce4b18e1e84d3071c76040b5812e000c0558269016a35f473b8dd5021336a40c48f4d144e20141098e1d072e29b475e40b5821235d42a189631b0e35c453680b50e9a0de2084c27304f2184405782870aaa1e6c1468397077204242558c7301d217cc2f6428d8aaa1de41af8314850f0a1c7408ddf0b26389a143c28905cd04261dc837909e6042213cc61104f20e5c05a83791ac21ab43a680db1bb20a1c1828db2816b09e41dc80af095602d41b880e906be112c284428786f21ab427980db017a0c141378aa51b4109e63bc835f158909ce6f084551d0509a608681fd1bf235f41348e1d011237546d4804300160d541328b2a84d337546d4804304ca29b475e8681046909961cb8ca7060a036c132850f0985099614880be846b2cac1aa8601001907f62ac80af0252052c1dc82350df207f4255828701d20ab430b42358ab2052c1dc80af03860de425580e906be112c26e41c388a6112c32f410d8ab2378475f8d890252052c6da80f982f60e5c4024097800602ac07c80971d3103e600180f91d6a023476040f981f2000c055810d012e35f404b8e77038611747898e1c8387025c73b8ebd04260a2470e80f30432070c22d848f098613a44f990188387415456c4097815e0ef4651808d12f212a43bc8c4d0a960d7c1a6809714ba3b32086cebf077a328c046897909521de41e98c4d1db6152c76e8429053e38a207cc00314ce02aa001c0611d4e02ac0308d7b1d52000c6e98055096e038e0308dd300aa123c20084130c1a0f4404ccabb1d5501561bc837b06fa0e5c6d3801d0dfe2012001c0611d2e000c73a80e30956015423080f3076211ac16e85a7006e05ec0e181270132416a071c37907160b3c02ac9631c35000e0cd8a2100aa0ec42d38b5301e62c4c6b08002815702ac08680f9046a038c0e4ce9b1d4a2b2c6e840e38556072424c87390502038a11ac0f9021a02ac11a825b9d0a35e473988a3112d08d60e482351aee39c415584990d66155411dc6a31d25) (ReplayFast.packedGroup 6 0x5402e848f096a14d47578da7068a386c4d98c110ca20c6c52e405d9ba6061c0ab8eab04de3514757405580c2008c0018ea9000a39d464b80151d6201ac2478d1d1d5e386c28280a3046226cc0c981310ca206a427e8eaa804701847548eb3003a39d402e849900ea390402a8021093237dc6388d7b06de100c342889507360df42098417066a0d546d380c31ec602b413e8023124901d624c806100aa000c0308e7500ea3a1c06980611cea3ac41ab8c1d1c3501d642285cf1d5d017600e8767000500d60e281b1175a3c1c7eb401d80c23aa47598003003a3a9c24c803500ab2f2c6e940359d523acc7538499006a3a1c4358eb10d02014c13a805500d20b2c232805d204501560968e1a80a7066c53a4035893237dc01a8e41050a039a01ac733002a014a00ec0610006007403080030102374c7548d7b00aa123c01a850d0a22144c6088fc100a7386c68e8eb0806b01846bd80030102038c754401d9d663a1c00e8dd3030e236c13780351e723ac201ad03d072e026200ece871d5237dc7598da7003a390414284a2803b00547588d7b1d661ccc70d89c5011234741ff8075091e104c02980db1ac23abc31780b90b9e0e142f5400380c2007400180451d56171c757401d806a049c6e88d791d36007400181bd035e3a643db83a51c7e18640bd81be835f37446bc8005035e39ca0decdd11af23a140c381bd074a06fe4028da4837b3a64002812b1ce5049e00e8109024e00d400181bd037e0aac1b187b71796085406541bf9b9a1f444fe8dde837b007408482ab0006049c01a85591f5637741d283630da21edc24780cb055218640bd87448213049c01a801d000603dc0de81bf1afa042473b41bf815e00142df8e7b071a30d473f41bd9baa00146e641af8ab204a43cd814b02f60e5c4028dac811f023c75d416d8ab237543cd8dd8824f049c01a801d000605b40d781b99aee373c1d98e70835f0aac0d58d751ad227f469a8d8683570d8c0d583a514121d2c78d816506fa16cc2be8614835711046e6416d803a000c0628003003a00d409380ff02ea0aac0b68f171bba0e941b58b1b141105d62ac81e703aa2a120b6c3631bb20e9430a4127806a007400180f702ea00140b6812682eb37546be8e770ada3a220b6c0050982358473d40f78ab203dc09fcfab011f156476682b5071a024427d84dd1956023a093c6b71ce1043e6ea8d7d1d1236a40c38804806b007401a810f1af2000c5338e73000a3a646fa8e9b029e1eac491817b02c61864137809d0195043e001801d006a043c1b18a6702da04fc065849b02ea049c4fe8a6702da150c44a86d51db1049e09383cf1cfd05d6533816d021e126c73d8a6702da150c35985551d9d04fe53382a9027e27f4149869b199606e42a18e7e827f299c73d813f0a96155430c817b0552289c3c881bf1c4904fe7d58ecc821f299c22c8e770a8627f475e4035821e096c0878035003a000c0b6813f1c7a39c40028e89112a104c74880011d1905b60ad80051cf104fe0878035003a000c22c80cb02b609fc134849b1e32049e0d78df0821f0074001812b003a000c2ac897902b600d437882d101ed00d6001863d014200d40878c6918ca35e47428e730306055c44b81271ea604f409f82df05721b8a087c035003a000c0b68d771aea1c1c6b88d8101e611746c3821303c636141378001016e0ccc087416d803a00d40b68e7102822c3c70b845d047505b600e800308b2056c0b68175088237c20bac9fd088239fc740800114c2104c2148e15065a0ffa0b6c4411cf500d601a801d000604ae78b8ea0806b007401a800301ff3c5c6c240c59e2e3a4201ac0c5000600742ac897902b603fc01a8dfc818b000c00e855912f2056c07f80c5006b27f42ac878b0da2123c09583e115be327c064859d006a1ab2095c55901e61c3456c825d03260452062c003003a15644bc815b01fe03145308c9b1d9d0316368848f0ab2388476680f30e1a3f2456c877d0b960bdc4e880c50be103fe2ac897901ef3c5c75d401d8006018474b8ea9003a01846bd8dd301ee39043db87d51d4e3a1c07f848f00a903fe20084131d5e000475540f781ee18640bd82a901fe3a9c1d28bcb091e1d1207fc4c100a903de743818701ee3a9c1d288051b4d03de260806b9ac23aaa00ec0611d2e3aa46fb8c7118da000c00e80971cea001475380f71c823dac45d889507360e8c4b18543082a105c03540f7855218640bd8a270f22386a04bc11d033606f430c81cb1d52025c7538eaf09363aac07ac6d50801025e75586ed1d5d00760308e971d523a1c00e8e750306044c3838e4102ae386c137812715b2081c2478bfd146500760308e97000600740308e411d2e3aa47438da704fe37dc04b8ea7013b126c7b140979b4e09fc6fb8eab17b2358200ec0611d5235ec6fb801d1c36298464d8eb0803b03cc00e8295012e0f9411e8c1b0e45025e03080f30b2a1cc425c86570ca206ac062834b1d5d00760798595016e02fc66589d109720b640308eab0af615fc26983ed07920f32001c061000601146bd801d1cea025c1d98dd2812f018400180451d2e37dc00e8e751d6602747208283012e3a9c24f80e79ec6369a04bc0610006007404b8061008a05b4755409d808a01846bd8061008a37dc0738eb1013a386c108807781123abc35a807681cf)) (q (ReplayFast.packedGroup 6 0x1fc054849d01a6094c2ac80b481a737346d08e15068a37c205ac3970f3604a40bd8e21200e05b203fc055006601ac011800308de0ee403f80a9016a152c2ac86ab1be2041c6d040b58f3639ec09482310d7e2bcc1fa82f6815338ec6e2828d1ae501fe247849d06f2070c71d4075821a3a0a019c07500d6000c011805501aa032c7ee827500fe02a401980b50aaa261a05ac21b06de100c1cb842d069a19a401d803902f6036c09180b5015900ce00180a9023a2f7c0a386b30a9623b4019826f052e1a540e88681142e0bac08e8147142e248405ac0c30d4100ce0b1816103e207bc0cf8221006502a60548e290aca2f7c76e40a9823a2f7c4c384030a96098c768407f81aa3f740658ebf00fe38740548bdf1d7902a621b8c6a80ff37e40658bdf1b523af406184030ff2191c21684131d76198c05685cf0bd6036c45f807e80eb01ac001802300aa03547ee80b51d0639fc2e78bdf01a609bc0b1816103de07c40cf8259006500d61518d39006a058a035c00300aa01ac01180a900ea0384231849906de0e943778ddc80eb008c03580550152000c0118055023a01d405cc2f11af902a600180e101720d4405440e18a9617ea054c00306ae028c6be8e1d183a02a475e40b986ae38146c48e2915023b74054c5d50e0a2efa051c2a30d56152c4bc409980fa15640948fcf1a72052c0c7830b0df23f5c16e847280d70154001806b07ed01d61518611028a19dc69c406b80aa000c151802300a601ac07d807480fb0a8c11886070d4e066430d407580aa000c01180150546014c03580751baa35f475e8da90d02010c132823480eb000c02981fd004501ae6f08d891b6a04341d2824880ab01547458ec900d601d46eb81870a2d01d602a806b1d163b24011800300ea39e40c1851680eb3b247458e45050a156400a82431d8e1a044a482751fba055c56a817b0e4a0ac418c88a480d701547458ec9000601ac6eb80751cf201f475a88450baa108a03ec05500460514760407580aa3a2c0358dd7030e000c7648023002a3b1c6d586811afe01d4402406b800601547458ec91bf6008c0358e79030621142a585d50f163b1c81e8a15072e182c70f406b9afe1564399801501461e2c70f8ec7072e022481e817b0f2a305c7b682070f1200da02ac02300d601f402a8e951b9e38f424e8bcb1d121fe420980911d19015605c805500d601f404c80e10306000c16285ff0152175426f40a99f7a02a2070c6dd1b8902e602a806b00fa378422a80999d0638ec5a88dcc80fb01ac02a807d0172000c011820f01321264070409989322f2c6e6407d80fa3a2401181451d1901f602a806b035a000c011807d0132060c0938dd517be3af43408f4d13c2236c42282071d6e059413785cf0b1e07ac2d98b34824f000c0118127028b02bc1144127908a038e2e78ecc8133000c0118e771b9a061c6e68d75015e2f7c74081471b420144340804301521e8203ec18b1d7d01ae02a8023000601ac03e836301963f7404c8e7101bf37cc6308d770d66100c3428f6b112a155426b839708da368c749808b12461aec06180ac81330d8c7ee80cb01322f7c14286dd01a7406474040999d0618b476d407d80d60154011807d1d120234746407d804601f406980230dba032c046866080fb01f475f406b8046015403580991d2a39c424c80df1c2e307413c8e9281bf037c74a409980d6008c02a80990006038c2aa85d506a2211474140e38006038c24c8127183a0bea093cd1d1d01038e741867f1db90266035805501321264011800301be3854070c8450a961aca06fc36301be011c2168fec81bf14dc29783ac813301ac011800300aa3a0c7148183108a055c2a5826f13ee1aca035c023000601540358e951ce23a241de80991c2e3074749855501c101ae011800300aa01ac06f85d501c6043e4228e7681c715541de80e19ab20d3c057832f14fe038206fc0d30cfe3af40468ece81a739dc0468e7a80d7008c0018bdf00aa008c001806b1d7a0264713406b804601ac70e808d1c4102661de814480d7008c02a806b0d02000c0a28397077a08e473b406b80063afc74183bd030605147148a151dba1754422405580460154035809901733a545658dce8133000c00a809901f63b7204cc00300ba156404c8437041e0b6c06f826f040e07ac60b8f0715f102666dd8acb1c5101ae02a806b00460d8c7ee86d080d7015400180230e6600542ac806b01460e5c04c83511db9026681180988147156427d80491f69026621b8e051b122764103830305f101ae2ac878b00061ccc00a8e291c4e0b6c0ba826f1c4238942e78fe505f234b40fd82070456034406f8193085a1e5427d84dd039a0f0c1af832f01d219cc2c0405580aa008c001801500d63afc75e86811baa3af46d4810f1afa01d61cb8043046901ae0018023002a15640e3805d0316388476784371d9a037c2e7868680bb156411882e90c0d0156011800300aa00544a48ebf1d123af40658fdd050a406202ac9491d7e156400a8ebd0e66387421b80df040e0eac17c40238006008c160806100aa39d400180230f4e3a1a02ac0550006008c0308df71d4e3aa46d38eab00ba390424d8eaf020e0b8202ec0151d62263c7e98e1b138a081c4ec8d7a80ab000c01182c100c2008c00185d9000a39d402a8dd31d0e13847208df7192e) (q (ReplayFast.packedGroup 6 0x16e40e686c70b5a33b41cb8f6b1d75026e7468007012600740d389c10d12308c103806b1e621b1a04ac4fd019e3d3a049c363006603bc75681091d2d023e0018ed681130b942174081819608dc2a98e4880f30b4475f407382b63a6a037c0071d51008e2878048803b008c533801c80a7066c029812d0f3e152c510815f18160a5c47a81cf01a2087c03c8130803b008c2b48007003900d60448072804700d4011898100cb000c7614035804626042ac80031dae25241a88eb88047008c74380231d6600742a98c23040e3e7c74b86ef1d5d008e0118e8b00de008e01a80650046155c11b8081000e3a546aa863f1c2d0206011803500ca00542ab8237000e3f746aa808100ee24443948e1881033afc4888e288047008c745802300dd01d60658703046d01be764800700de308a011c075006a38f474980231d2901d601a8065000e3f742a98c23040e01d4118807f9ece3d7c71340779ece387203ac2371e623d7c7514023886631aa00fc01f00460b3a01ac007184600d47648e8b00df37ec10380070aa635fc03782311c3e276400a843b1f2901be3948e9a806b001c01a8c230462154c0d389bb114a074c037803a806b001c0358d550aa6069c01a806f872e29f4145406b9376154c0d3824107c1007600e8eac80cb00cc02bc00300ab018475640338aa60f040d38033192501462148334806b068c113813912fe3fd2019c03b0d1604d2014c4c70a620efc57140238f66130c2978046803f14b429b845f003d000e2c18003004600a40788023008a160c03780330eaa39d2019c023008a160c0378029000613dc7208df71af600cc70d8035091e01da01aca1f0d3a3f12019c023008a160c03780290006325c27f87d309ee39046fb85db13661b8413780650bb601147e286590bd23aba014c58300de008c02280031d6600a46e98051006639042b780748067160c0148051006600d400140518066008c022858300de00a46e98eb3000601447208bd100aa15bc75340558bb6011435581bb057e09bc04a848f1572386a028c033004601142c1806f0052374c7598df70006176c02b82a301c22efc75381b31a5a1dfc1158233074a402470d86951d621a0443b80891af500ce01180450b0601bc0148e871d6637dc0018033008a160c0378dd31d0e061c02a8ea700a217fc7204055808a160c0378503002a3ac2028c0451af612f438f81491f8a1a7470d40298052008c022858300de3acc6fb80031af6014402a8e4100d63ac40538e1b00ea127c03bcda701863d8c36c879680eb01143b3406b808a160c037806b1d4e1a4c1378545092a3aac12c82bc80d7176c022858300de1aac15f826f00cb123c07340558046160c3e6800280a3160c0378023008a35ec0148eb31bee000c2ed812d010217ec435819b1c36026c753844f1d620f7c044849f0d020dbc2958886806700cc73a40298b0601bc01180451d0e000c2ed8029108a39d2019c58300461a0c00140298b0601bc01180451bee000c022858300de3acc27f8eb10bb635ec10b8e1b0052081c7cd81f103e609bc03286e7203100a60228076804700cc0288e79032200cc02a8eb500463f740148bcb1bad00a601980551d6a008c7ee827500a239e42c18d7f06de0e5c0a38141124605ec2c4803b014a284a011c03300aa3ad476480511cf200a42c180030046375c1d281891e9a081c81e806a8047160c001802901c20a8c011803300aa014473c83311c3e35fc0a082090b0a081c035c3e31d8d015601980511cf2160c01180290006015406a860880ab028c01a40518b06008c00185591eb600cc2c18003004600a476480511d6a299c6eb83a5002a1d4c76340518066160c001802300521564094814b002a05ec1cb903d1d8d00ce2c1800300520b0403a858300d601540658fdd00a200cc0118f6b112a100c342839707460e6c1d2846d085a135c5d98db7175e35a41a687110282082449183550d8a304c35d800f012602b203ac58300aa014401980b880ab160c001802317be014408e8583006601540018023005201d42a586ab04de01fc19182eb0d423d8c055849d1b1101fe6f08443146901d63cd80e30a9901560288583006601ac2b040518b0601d41b1806b00663f74011836301961b443db8dcc8053023c028858300aa13e4014808f0372160c04780030052014402a85d900fe21140d58d7480ff160c08780028053160c011802913fa0152014c08f00a2160c02a84f90152023c0148df31ce23a4c6bb8a811c2d00a603f85830006076c02a8051011e00a405480d301ae01440658583000602d402a40d79cee19fc70e40d38bb23f4c4708259004e091c4e882c680533a040148ebc80ff160c0018055011e01fa054c583011e014402a84f90b06008c028800300aa0b54065808f015239c474486db01bd02a62c1800300aa0144065807f015202d62ec8845112a1b5473f40a9862e39da03fce8d0bb2211473d40518b06000c011805508b201fc05784e1000a023c7388df1035a368406189fd1b4237340c38583000617646ba80510086236c3b6826f01ae294c0f8408f8b06000c011853300a901fe2ec8f850c4901d6019806b00aa008c001807500fe032c13a8fdd1baa39dc2ac80151d7a090c340808f1c3a040c06e89b0811f181c1188199031e1694047407f80460154019807500d6) (ReplayFast.packedGroup 6 0x1ae759888f1d4d01a600c801b00ba01a44e4855300d60204118816b026e04e40a682670d7d020670d84cd1c3901a604c805d00d21194165801b0aa6006405380811fba09d406e89a302020c3c188822b0129029e04c805d00d7006c00c807500d63b3204cc01b0aa63d6c00c405d8036154c00c805d00f31bbc762405d8032006c0ff85531392010407d86ef1db501063778eba8037006c0018dda8037015c02e801b0032026402080ab0189006e030801b0145017600c85590a66000c03c806480373e1400c85cf00c23abc02e80190bb2006c13a8fdd0102173c2a5824309f613745e68f7d1822389406e89b1135a3b642fb89a280bb00642e780611d5e00642e78c8d0bb2309c216801b04ea3f7404080a7182e031461c805d1db202b406e8e24815b26c44b685f91359029e2e7820704622b0c712401b8032173c0308eaf0a96029c00d80ab840e000c03280cf1b06388c56d8ed4814f03140018daf0166360a04fc53f0906280204ac1a502650226142808880fb067453a401b8036006203ac5cf209d01ae2a980190dde027a00ac015003101762ac80190c0e01f4118818f0d7e1a94353404180ba006200dc231003500b67a78699012900660168041003201ac0304041805a00646bc8e9b06b227743f08a87085a386414c8ea2805b00b40208de10032018406b8dcf0aa61ca2020c01900c200b44e98ddc805b02e405680a7003202ec03a80a100c2005c069832900d20fe419b80ab07420dbc09784d11d2201046da8d89008600b203ac0ad0172006403080bb014e005c069855300ea28f4534801a81a7154c29040bb817202b4053801900c2035c03080170176018400b83a101a60cdc02086a881a7385c6168e9281773afc17e8e1c8173029c05680b9003201841948ecc81730064030832901a502b605380b9003102ae05d8ebe814f029c05580ad1afe00641d08f5c815b00641d090231eba3622055c019014e0e843338019014e01844e984cd00c2293476c40a780320cdc05580a71d7e02b405dc0411d1102b600c80d700c1029e00c8061066e035c0538ec900823a2a053c01900c2035c05684cb0176036465680a70769036600c80d3866e027a05dc33700823b42056c019066e132c7498cad013e3a32055c01900c2274c75d801900c2274c762801900c2274c0308ecd149a157c76c40a78aa60e342f08d61157612ac1d781f701d2035c19a84890cea029c1f0859f0b39029e2a9824f151a089406881950b7202aa017c3a104a100b6017802d030a128204fc65d0aa62aec20d85b90b3e229203ac11d046e390c22780cb0aa61bf403a84cd1b95006e09c86bf07ea027c29784810c81006600c801b1d663a5c0538e871ba6010614082f302ae01040bd85530649029e00d80d70145006e00d8045014e3a6474d801901f63a92053c01b03fe029a03cc0d91d71006e2ac80d305560d4400c85590006034c15580d906c637846da8d8905423a5403c80df0d66020413780ad003605ec3ca8c17015616e40db401b891e010c402802b06ca036c00d80c1017503661a88ed681a7006406981ff1d7e0a840ac8e8881a7000c76b8eb91bb6360c6d780b31d1e034c7cf40d78aa6067479682c9117a1792059c5590165034e10380c4816704a407c814a803300640958e968033006406940598086003200cc0191e2e377200cc0450032035c03940198166035c06c80ff01ee1b4424780df04de0c9c2ac8fab0b06037c368849105a2321c6458db11db23804138827714c20064103820b182e05ec0714019808609c413b81df03ea038c0bd817d02a21e5415b80190276181402c800881c7010c40281530056059c07640df8a16055a06ccf1701fe3b4c0c38ebb074a20146d840d78ab204fa062c55905d2305a059c0b3018a3a1a059c0b301a7028c2a98fab1d5d033e0018dfe8167000c2ac8fab0a9a057476940ad9da21ca474640338026155c06c801c802700cc009801d0ad202ca009c0330ad2004a019c033003a02d4056801d0167011405140ad803a00cc05a80c680ef01145608aef0f0e11ec28a8466806700cc00e804500ee3a5a055c54d0b5615c42d6407780c200cc00e806b86523a82019c01d008a00cc2b48076806700cc1b1801d0156308c103806b0232113a044c49f011101060208eac806702b4019801d01660ca475d40b3803a02b40198045016500ce00e820d003a00cc1dd40b380263a9a056c0ad016600740228ea70173018405ac5530f5d02ce106801c815b02ac0198eb68157007402280778082028a00ec077003a3c5c4c08096814f000c74f40a580063ae204dc0031d95025e0018ed280ef01dc04d8077033600747ba8096813715a40304093891e017a03bc077003a026c75580a31376024c757409b80c2154c00e8f5b00ed024e282866d0b720f6a003c0071d0d01de049807701363b12049c06f00ef01dc0498ea10137154c7d5801c812701dc0038e9680ef0074049809b0d8e029405380771d5e02a624d80f4814b024c03b8ea68137007405380a500d6154c0d388bd1376308c2e881a30b861a2404d40a780ee3aaa052c0770147000c756409b8b72179c08a80b280ef024c04d8007003a308c4dd8553034e028c2e881a31aaa170c34485e70b6219c41cb87090cb6123c14a86c71ed601da051c553034e22f44dd814d00d6)))) (q (q (ReplayFast.packedGroup 6 0x3abc7008db106b2019a06fceb11c0624dc71340dd8bb602ec011c76101e6008c25386e9080a039205dc0bb1d5d03661b1811d00b50356526805681a7005c02b40c58f8a3a5a061c48f204d02ee7008e25126e3612027c1970b76013c0ec40b1893602c205cc29b045a2e22016c2cf0a6e011a014c02d031a324c2a484e50d9a00a201ec3b70079019e19f842d01862cec0a48413091e019c36c8f6281670e5c01ec1970a7a00f2043c087184100b61e08c93031a00b430540ad850212643de9022813301141e2826d075202640248c7c814f1a3c17740a382823d7428d8122813303cc13683c50f09020e10889d8806f182c1f783cc806300fc018803680fb170c08888e880eb08042aa83fd0f1603a2039c17b0de501760f68ff703dd01664fa864a8087011406a4033808a056a017c04500e500b629f839c803b011433e4019801639e2009c0330029003600980148017007400a4009801200346eb80190016171c6ec4019802a00240068dd7008a374c0308dcd001600b46e781c11bbe00642a1805a80330d8c004800b001a375c0228dd300c207046ef802d1b9e00546e68099003100b6004800b001a375c0228dd300c207046ef8de1002a37340168dd104263e7a016c009001a375c21380451ba62cec1f38d68805710cc7f640198a863742006c009001a374c0308019001607046ef86df1bb10066004800d1ba6018400580191baa07043328dde803300240058de1001a374c030849903823d7c6ef400d801a0024005800312d6376a006c0091bc20cdc0018ddb0ed615441a88dd480173774004c0190016002400680651d5207fc0178072801b0174005c009002a002c0068e75000639f42a88fab1cfd003600a800b001239d474180031cfa07fc0168e768017002400a800b001a010c02c8e87000a3a9c0158eaa80b300147538eab0302055c3ba89e08087028c759804300b21d9c03a40598146016403ace9700d307042a18eb080b3173c2fd8e410d0a1fe41be8413066a0d546d38d7b02820162021ceb31d0e060402189071d2d010e2e780a68057000420988950802390424782a91a890036015800d0006010c74782c11d3e360c0a087930ee5010e001856d1b050036015800b0012006400a800d0086000c74f85431eaa3b52021c5cf0086000c0478dff1d7217ec724849d0ed217ec724848d1ec5010e0018dff011e12641b1835101c21c8413a81471b0623b46d78141050d0036005802b0086000c047800d1d3d010e2e7800309be3a3a015c00b12d600ac0ff800b03823dec2e7804c8057002c017855103820d44015402f8b9e3dea015cedd1d4a1a8c6c4400b80123abc00580970056278c52680411d4100ae2a8802b13fa01f2015cf5b1d41002e76d800b093200ac5e58ed28057002c015802d8aa20d42015c0091d5d002e75d800b1d9a00460ff80910d1a170401683191ec9002e017800b00d100360018ad11d1d002e0058ebb001a02bc76685bf0835003600480a280173aec00481ff1d5d002600c80150016002473c81911cf20cdc006805b001a3a6c2e7836309be3a2c2fd8fdd123500367648ad11d1601840e0848480130054004800b001a01840e08010801b0054004800b001a3a0473b80150abe39ea004c009008600aa035c363091e126c36382a90b461862015c4cd07f5002600480150056002a021c0610382002a015c33700b60014006801b9fce3af2004c337002a016c00480750e6e3b445688e8c8013005419b805b0016003403585430aba389c6d9801b072e0dec24788d70012100a00dc5431b66157471388d7068200260048d86801b0704030400b8016006400a823f002a003473f4011899a3a02006c00b000a018452687571d75002e00a8e7f003600440344009885a081c02180090672002c0064011802a39fc00d805d015a018400c80111d99002e005811f010e1cbc0154009840e010c4028305023e036c66c80088023076c19b84690a9a2aec2f0841b048a17741b08397075e166c7128acf02de0d040748011085a2a7c04140ad80ba3aec1898eda80bb0064762401b803601840908ea08037005419b801900b63b642668ec480330054022801b00ba0064055c5c71d55006602280a30382011473a80ab003102562778094815701147598eb115a2150c7434019808a39d42e68e9700320264053c4df1d0d02662e685fb0de902062e980451ef2028a02ec01b008a3aba00dc015003601742a080051cf5017600d805d010202562e68427060e1534306848705ae075c2f140819d9a0176030801b071a0ddc2f0835b072e107c50e833c805f005402d401b802a018400b802f0036017473b806b8a863af202ec061002e00bc00a827b003639fc020c5431db100be00a805d04f600bc2ed8ea080370054020801b0ba63de4030401b803639ec7468d351d9d006e00d806b0b8e01f67488d351db101ae0358075889a3a22035c27b00d33a445688eda8083005400d805d008209ec748405d808a016a020c38f0499006e73b827b1cfd00660228386802b006400a801a8033011402b80190bb6413a00dc0410036006403a8ddc8083006c02080190aa601e2020c01b0082006403a8ed88083017400d801900d2029c4e4807d0aa601040408231049e05ac09b81390b4a05340bd826103d609bc0ab8e9080830b2c03587e90081) (q (ReplayFast.packedGroup 6 0x1c3c26484212015020604084271f8a013c0fd8cc30b9a0b1c59d80ab0a8a3cd403d80b68157109c59d85cd14ba198c7e2848f007209bc324404f884e2cec2e685ef1f3611fc12f86130c7100e60228039009b0ca402b403980723a0c01c80090b8e109c57785cd008a0c1c20686c10962013408580eb0f1e00ec584804f01a63bc2026c20d084e0cd436085c7036a0c1c15d804d0075013e00681930a0901361be85cd084e011402b81a7018a39da01cc5cd084e011408e80cd15de171c002800901aa015c0558147060e103436084b114ba19bc328817301a60cd40da837d072a0aec01c804f0f1e03f429285a5018a0132069c42d06aa0cfa055c045015503361ee80451d650316563836c8183014474240bf8b5e13c42d640bd84de02f405f80c101b61e5c0ee8034817713bc73f40b380c239d2054c5b5088e01b2051c0a3039e275a053c05f1eb5028e8168c6313ad02761cb8b430641024e227805f046d014e0f4816308f207ba00ac0151b8e014c006407d800639f2020c00500823a22036c5d700da1032035c00b1ce1015602a8e9300c2070474840559fce1b0a020c05500c20004020805f1f563a42020c055000201ac746400180c2010400b80010445010603080010082018400481a100fa124a000c06101260d8c004809d00021e3204ec06101260106020809b80be3eaa049c5c700c229340204055812600a6043805500ae3abc7d585c700510156001800907e20152043c09b0b06021a049ce870126000c747409392d63a4202ac05513fa150c76a408780123aac1f88eca80d7171c74840018342186424983f900be174434485c30b6215cc1cb83c70e120d04262842d0a6e138c0008622801f002413683f1078a0ea41aa8e95085a01446c48141024a1e4c26d800f040e3b740438e2880cf076c028405f8126017c03580671fce00a2035c06b0012153c2528ebc80d7024c2a780670052017c0358fe7191e027476e84990502078c48381e11f7219241258154813b019c049802900be3f9c2a78ecf1db20d8c05480a30ad501ae1b180930012019c02f80290aa2153c0358d5d04de3f9c05382a9013a0312053c3630ad6126c0e8409d8552007a035cfe71d25017e014809300ce15442a7855301b2016c03580251d26009402f802b1d29017e21980251d0a3d7c247849b00be15aa035c5530aa2016c2a5802900ce153c04e8ea300563a940358f5e813b024c0048d5d04de15442a580d9013a00a4033854f0bf60a942b58fdd1ec63d7c6d9409d813a00a4033854f0012380c0c68433125d027604985510a9e154c053809d015f00946f940a780ce00a405384330aa6153c049809d0a9600246fa8d5d0bf60a941c940a78a9e380a04ece0305d61e4a014c5511bee00a42a8809300ce35ec0a0854f1d622a0470d8ea70012152c6d38793024a3a5c10381f104de02740668e408053024c03385510a9e00140048eb11af600a45408e1a81470004215866d08520bbc05384b90edd024e2a885531cea019c2a785531d0210cc0a140678032019c3b1800880cf153c76387a90a963a6c00481911bf6019c74585fb1aba39147ee826f1ec636aa048c1a11aba02441e0818d0a922582048cc93078206340d084930caa16bc01d85751535004605780110bc207dc048408b83823b32028c025008a014474d800900063a7c0ff855107523a642168fed1d423eac7524051804a0144042c1ff0012000c0468eca80a300940288067012e173c0a7811d0006033c6d78eb90116155476a8ecb010a19b40b48b891fa609bc04e86c6810b000c75c8009011e126468e8e231b0605042018125085a081c042408b9d720d447d5808e80f3000c76a4067804a01442a886ef1d76278c2a883511db50146012804500ca00942a8804500f100960048067004a053c74d8e97018e0144002818d0052123c7b38e1880a30094033814f1d2e031c74d8051149a3a8c21987c480a33a6474b8ea507d638640288e3f01e6028c6bc408582ee07c40428a3301fa0ac200fc0f3003d019e033802501760364059811d01161d9c0498eb11bee35ec5408eab1c36000416a8413112a15aa049c11d0ece024c16a856b09363d7c0e8826f05c23b3a049c0d3086622ec20180930ad5034e06f8d868117000c010808b1d6237dc6388c6d1d4e3acc24c90230802100c12b8417082a10c44c2408b8116034c21983ff06820cfc2018413072e0d547ee83cd059a182a069c5271b0d022e0698433150e23341a0835508260e5c19a837d0116387412b8e2881a73af4062ce2707d63b72059c0c50ad602cc066c0f305aa007a05dc05700ce009405d8005031a0f042478abb1d8200a476c89c5080502ee0338025019a02ea062ceb50f1a0312066ceaf1d8a047406682d50b1a3b64291856a819b3b6421984031db6126475d40c59bf63ad46d585a91d9102ce7638dfb1d52387c53b8d7e813f070402b40678242015a028cdf51b4a3a642d48ea4804b019c01285e3085a0312012c06701a6036402b8051084e0c1c2f185cd0d8213dc2e38a5d0cde19343288545092a14940fc809f022e00941db84d3061216ba028c0570b9a03642f183070a1a123c213811d00b61bd452e802313a2119c163848308fe3cd434b8051019a2c4c1be87b501660da2033cea101b2019a039c20700e5019e06e844f1b0a) (ReplayFast.packedGroup 6 0x192008c009002e001c008801301763aec00080bb004a0b040308fdd1aba0684137800100be01641b7402585823b6a008c0170b9e0184000804e801707fc008400780023a2c0008025002e002c035800700c6017c0ed8f5b00b63a54090802b1d250096000833700d6000c39d8e8f1d12017c1a8800f0082026c0538ea08047000429c401d8002011c39f802c802f000400b800b1ce9005e00b8eb300ae026c75740178002005c743801d1d52014402b805f0159007675380090eb6015a00bc015002e3a5c02b80691d5d005e000801d029e0b04004802118da31c40418ea71d66015c0018df71aba126415180170d0a22542018f6b09ae0f5420a85010df500760008ea8802f024c0658e6280270a8c6ae8060801f003c76b400d8016000603c8037001a176c01f800d0002019c73f4001806e0004748400d8026005c006809c802f01141c680091926015a006c037001a000402280170a96174c01c805500ee015c05f8edb050200745528ebc803b00240448f9f120e01cc2b54017806e39fc01b8001008a015403b800900ae02fc00b80230ad6030c76c400d808a0fe401385c5041a1cd400e800d00ae028c059827f017e02a41c885b717ba15f200ec5d70a9a011400e854f00ad00762eb854d006e02e4025803d003a0c7c23b81db006e00040228e91004a39fa00ec5d70a9a00dc05c804b007a34b4137831f004e076c1fc820d0e6a1714000804503e600ec05a80c700da02a40b8857b04aa193c207801d082616bc0bd805d1d0e0094026405d80ba3d1c0ab8da280db0e440b8857c807f0114036403b808a015c0138037017217142db80a90076175c2a685970b3200fc004405d815e37c2025cb15051e19c40bb82d30096196c2bd861d0b1500f601b80b90bae1534022820501a212547cd805d0c4200f4036d04f00ad017601b8a1f00da09541c885bd0af100f601b82051f36125405c80d10b8a175c02e80a90a620e442de857904aa13b450f807b0bae1534022855b007a002205cc5d7061a0c3c64b80b9045e081402e40bf83b6004c05f40b5816a031e0228056818b00240c680c6817f027405f80371b0902fe01b80bf1cfe076c00080550042322c6438e01006b08440ef80c1006902fe01b8e248167014473940a380020114738806380aa3a1a01dc32b020900c624981a11aba028c0bc8030800300dc0598015001202740308d5d04de2b4c712803b002a0274059800100c200240d08c0b1aba018c05f83b70d5d02fe816811b007d02ce03180c4813b011404e4063808a015c0228063013b00dc75740638012176c01d83630bf60b0404e81a1007e34a405f403b807602cc004806300c1031601b8ea08177018c00840b3806e3aea01dc0451d4e0044031800880230054002803b0022015a01dc061010d005600a8e7f00763a0c01c80cd066e026c059403b819200e405d8e77019a0c4c6e6849906de1e7420083970826095c1be8335018a0684334803a80a7173c029830f063e07e42d2825f14d617ba066ce7500120fc403e40c98072006205dc015019202ec01b8ef68193032400a8ef30177032400c80150175032606483f9001503261fc8009012201f2059c00b016502be19b80ae818b002c73e4029800200a2061ca4f00a103065c08050813700dc04d402180420022055c1ff006501c6004826f0502357474540358422276401a8ad3161e10e429d82e3027a01c203cc0371d9901be03c806e813f00241f880a480ab015474240838012015c0488e8680f30244004404f80be1532026c019008a39d2024c045019201241a7835307e61e0a013c04f009a009c006807d013639fa027c04f004e000c04180791d3e02563518d8281070024013863101820134027809b1db2013404d87ca8103029404d8eba80ef0094742404f93fa0352026c0450012035403b400d99360032013c02709ee002a013c4f711c23f4c12c82a70bb21534053875d004e187432d40399cfe00de01b8095010201340558039013e3baa01cc04f06fa158c1834037809e0df404a85e3085a02042e684270156030c01b8ac706da39dc7178e090106364201bc04f012a178c01c863d0b9a11442238307148609ac26480370011030e01c8281009e173421380c3145102ae0268012809f178c183850d084e0cd423e8045009e119c04a80390c7a0d747d986f501d602aa05bcd7513ba39d204ac0390c7a025204fc0511df9020604f8081009e0134022800d0165027e02785cd084e01142f1809f060e143405b833508fa119c0118008816f178c02785cd084e2974183848f007218f404a808101ae39dc0268045092e124c0b08dcd04de09ec5148ee88103178c040804f0b9a109c52e80390c7a02dc24b8493001102de0278427013e0c1c286835d008a0cd4348847d0cd2119c055c3cd0011027e01c863d012a013c37a4081823a0334027c045013d0136022804d03b6011402d8081016e013c2138fc509de02ac10e8b3b0a1a033422280e907220cd41aa80c4819b173402284b2809f1734004804f084e3f140fd8cc309de02ac16387b5043a123c59d850d007218f42dc8121032e1a5c2d783970d220df41b340c5967610b419f40b7884e013c0fd8b3b007218f42e690010bd602dc52e408183b601141c38081015502de307854c8157109c7e28b3b0a1a00e431e80450dea))) (q (ReplayFast.packedGroup 5 0x27f400b4007800a004c0288001002e002c00480750aaa000c00680c1161e2b4c11b82eb0502003c52684ad017a360a000c0050002004c0288009066e001c0088019002a08447cf8d890d9e3b2200cc02311e6007200ac0130012149c6b8401180ae29340054007800a004c2b58057001a01440058147022629340028001000e004c028856b04fe019c7ee82750406004408f89de8027003473f800d00fa0704005c00d0006002c73e8ed51b06001435180508017000400580170012003402f81ff078a012411b80130032261c73b401380020014005801703fe017c00483c50026012404d8fdd075210b402884030155004e00080050016005c004801300ce000c766808d005e3b4c02f854d013217742b589870101004e0068e7e80170014000800b00ce0cdc00680191d0210cc05b400b8002001c030800b1afe361c2198d85013636247f684031afa123c062400b800a000400a8009066e00940058dfb1d8e29dc0618e1f0ad6064400f400b800a00040308013002a009400d802100120cdc3518e03191e324401a800b1c4e15ac00f809b1db1006e000801b1d69009600380010012018432280c5091e3b3c7af8ec0802b00347408d75000218a400c4013800a003405940119e620012005c00500a209fc06086851ed6225445d811307aa135c236850102fe0b0c0584007829e00160028007002a002c008802b002e009c00d8007002a00240158057002e009c008800b002600a424d802500fd00ae00380150006002400280110016004c04f83f10052023c06787271b5d00160008007002a002400980a1000a024402180568023002c0098011000e002405d80031d323a7c1f880170a46009c751400b8002004474d8001000e00ac005806e805700040098007002a00ac0148dfb00ca36ac76480710a5100ae0008eb48027004c0088007002a002400180bb004e005c1f8809f0aaa00bc74f802906a2003a013c001000e0054004801100c2293401281c1004e09cc74d40278056009c76d402b800e002405d8eba804f12647b38e24804b001c00880308027009c00b802500260044003800900063b5472680bb0c623af476e84991ece00c471340278026001c004800307e23b52012c0011d8e004e00980250002004474d40258002001c00a82130026002403290551ab9004e00980010022001c00480031c7e02ec74f8e9900be18c41f88d5d03423a9400b826f093201645ba4013800e00540018095002a00241f88fe7002d0046008800700260094004800b0582009c04f808f0932014c04b40278022001c19b8086804b001c01280108027001c0088013004b0fc400440138002) (q (ReplayFast.packedGroup 1 0xc02880090016000400b85550066001c006800f002226bc1a88e1c8023001400080170026000c006800f00a200cc005855506a20292006c00b0002) (ReplayFast.packedGroup 0 0x2c00480010006015c322808a80070214000c0050026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36730 : (runProg 6 (evenMask 217) (s36730,get4 s36730 0) p36730).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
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
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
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
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h52 h66 h98 h116 h117
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u98 (R u66 (R u65 Z65 65) 66) 98)
  have u70 := (R u98 (R u66 (R u65 Z68 65) 66) 98)
  have u74 := (R u98 (R u66 (R u65 Z70 65) 66) 98)
  have u82 := (R u98 (R u66 (R u65 Z71 65) 66) 98)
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
  have u54 := (R u52 (R u50 (R u49 Z2523 49) 50) 52)
  have u58 := (R u52 (R u50 (R u49 Z2524 49) 50) 52)
  have u18 := (R u52 (R u50 (R u49 Z2526 49) 50) 52)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u193 := (R u129 Z3317 129)
  have u194 := (R u193 Z3318 193)
  have u195 := (R u129 Z3319 129)
  have u196 := (R u195 Z3320 195)
  have u197 := (R u129 Z3321 129)
  have u198 := (R u197 Z3322 197)
  have u199 := (R u129 Z3323 129)
  have u200 := (R u199 Z3324 199)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u183 := (R Z3820 u196 196)
  have u187 := (R Z3852 u196 196)
  have u189 := (R Z3869 u198 198)
  have good : Claims4 f s36730 := ⟨⟨⟨⟨⟨⟨Z158,Z4888,Z158,Z158⟩,⟨(R (R Z1357 u74 74) u82 82),Z5396,(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z6226 u74 74),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R (R Z7212 u18 18) u58 58) u74 74) u82 82),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R Z561 u73 73),Z5044,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1484,Z5659,Z1484,Z1484⟩,⟨(R u112 Z2275 112),(R (R Z6385 u18 18) u82 82),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3222,(R (R Z7499 u18 18) u82 82),Z3222,Z3222⟩⟩,⟨⟨Z771,Z5153,Z771,Z771⟩,⟨(R u96 Z1606 96),Z5787,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2406 48),Z6574,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3710,(R Z7685 u58 58),Z3710,Z3710⟩⟩,⟨⟨Z1160,Z5263,Z1160,Z1160⟩,⟨Z1933,(R (R Z6036 u70 70) u74 74),Z1933,Z1933⟩,⟨(R Z2786 u114 114),(R (R (R (R Z6801 u18 18) u54 54) u68 68) u82 82),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z4764⟩⟩,⟨⟨⟨Z300,Z4921,Z300,Z300⟩,⟨Z1389,Z5417,Z1389,Z1389⟩,⟨Z2165,Z6280,Z2165,Z2165⟩,⟨Z3045,(R (R (R Z7315 u18 18) u54 54) u82 82),Z3045,Z3045⟩⟩,⟨⟨Z618,Z5067,Z618,Z618⟩,⟨Z1508,Z5699,Z1508,Z1508⟩,⟨Z2318,Z6414,Z2318,Z2318⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7519 u18 18) u58 58) u82 82),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R (R Z957 u3 3) u17 17) u147 147),Z5186,(R (R (R Z957 u3 3) u17 17) u147 147),(R (R (R Z957 u3 3) u17 17) u147 147)⟩,⟨(R u96 Z1653 96),Z5837,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2457 48),Z6616,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3830⟩,⟨⟨Z1190,Z5293,Z1190,Z1190⟩,⟨Z1990,(R Z6086 u70 70),Z1990,Z1990⟩,⟨Z2830,(R (R (R Z6946 u18 18) u70 70) u82 82),Z2830,Z2830⟩,Z4785⟩⟩,⟨⟨⟨Z353,Z4948,Z353,Z353⟩,⟨Z1408,Z5531,Z1408,Z1408⟩,⟨Z2214,Z6320,Z2214,Z2214⟩,⟨Z3109,(R (R Z7402 u18 18) u82 82),Z3109,Z3109⟩⟩,⟨⟨Z671,Z5094,Z671,Z671⟩,⟨(R u32 Z1531 32),Z5731,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2341,Z6450,Z2341,Z2341⟩,⟨Z3432,(R (R (R Z7547 u18 18) u54 54) u82 82),Z3432,Z3432⟩⟩,⟨⟨(R u52 Z999 52),Z5211,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z5867,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2482 112),Z6652,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3882⟩,⟨⟨(R u32 Z1219 32),Z5337,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2019,Z6134,Z2019,Z2019⟩,⟨(R Z2888 u116 116),Z7061,(R Z2888 u116 116),(R Z2888 u116 116)⟩,Z4812⟩⟩,⟨⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z4998,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1450 96),Z5564,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2237,(R (R Z6355 u18 18) u82 82),Z2237,Z2237⟩,⟨(R Z3157 u117 117),Z7454,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z737,Z5135,Z737,Z737⟩,⟨(R u32 Z1574 32),Z5766,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2364 48),Z6498,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3572,(R Z7573 u54 54),Z3572,Z3572⟩⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z5242,(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨(R (R Z1869 u68 68) u116 116),(R Z5970 u68 68),(R (R Z1869 u68 68) u116 116),(R (R Z1869 u68 68) u116 116)⟩,⟨(R u52 (R u50 Z2641 50) 52),(R Z6708 u58 58),(R u52 (R u50 Z2641 50) 52),(R u52 (R u50 Z2641 50) 52)⟩,Z4747⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5369,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2050 48),(R Z6174 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2979,(R (R Z7094 u18 18) u82 82),Z2979,Z2979⟩,Z4854⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z4904,(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨Z1362,Z5403,Z1362,Z1362⟩,⟨(R Z2130 u97 97),(R (R Z6238 u18 18) u82 82),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3030,(R Z7230 u74 74),Z3030,Z3030⟩⟩,⟨⟨Z567,Z5052,Z567,Z567⟩,⟨Z1489,Z5669,Z1489,Z1489⟩,⟨(R u112 Z2285 112),(R (R (R Z6390 u18 18) u58 58) u82 82),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3248,(R (R Z7504 u18 18) u82 82),Z3248,Z3248⟩⟩,⟨⟨Z775,Z5166,Z775,Z775⟩,⟨(R u32 Z1629 32),Z5823,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2410 48),Z6586,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3719,Z7775,Z3719,Z3719⟩⟩,⟨⟨Z1167,Z5267,Z1167,Z1167⟩,⟨Z1953,(R (R (R Z6048 u18 18) u70 70) u82 82),Z1953,Z1953⟩,⟨Z2797,(R (R (R Z6805 u18 18) u68 68) u82 82),Z2797,Z2797⟩,Z4768⟩⟩,⟨⟨⟨Z320,Z4927,Z320,Z320⟩,⟨Z1396,Z5462,Z1396,Z1396⟩,⟨(R u98 Z2176 98),Z6292,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3049,(R (R Z7319 u18 18) u82 82),Z3049,Z3049⟩⟩,⟨⟨Z634,Z5071,Z634,Z634⟩,⟨Z1512,Z5703,Z1512,Z1512⟩,⟨Z2329,Z6422,Z2329,Z2329⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7532 u18 18) u82 82),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z967,Z5193,Z967,Z967⟩,⟨(R u96 Z1657 96),Z5848,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2467 48),Z6624,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3861⟩,⟨⟨Z1195,Z5302,Z1195,Z1195⟩,⟨Z1998,Z6106,Z1998,Z1998⟩,⟨(R Z2834 u117 117),(R (R (R Z6951 u18 18) u70 70) u82 82),(R Z2834 u117 117),(R Z2834 u117 117)⟩,Z4791⟩⟩,⟨⟨⟨Z377,Z4961,Z377,Z377⟩,⟨Z1412,Z5539,Z1412,Z1412⟩,⟨Z2223,(R Z6332 u54 54),Z2223,Z2223⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R Z7407 u18 18) u82 82),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z679,Z5101,Z679,Z679⟩,⟨(R u32 Z1535 32),Z5740,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2345,Z6462,Z2345,Z2345⟩,⟨Z3437,(R (R Z7551 u18 18) u82 82),Z3437,Z3437⟩⟩,⟨⟨(R (R (R Z1039 u68 68) u82 82) u116 116),Z5217,(R (R (R Z1039 u68 68) u82 82) u116 116),(R (R (R Z1039 u68 68) u82 82) u116 116)⟩,⟨Z1808,Z5872,Z1808,Z1808⟩,⟨(R u112 Z2487 112),(R Z6682 u54 54),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z4734⟩,⟨⟨(R u96 Z1235 96),Z5352,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2024,Z6142,Z2024,Z2024⟩,⟨(R u113 Z2921 113),Z7074,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4818⟩⟩,⟨⟨⟨Z512,Z5002,Z512,Z512⟩,⟨(R u96 Z1457 96),Z5574,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2241,(R (R Z6359 u18 18) u82 82),Z2241,Z2241⟩,⟨(R Z3182 u54 54),(R Z7479 u54 54),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z741,Z5140,Z741,Z741⟩,⟨(R u32 Z1578 32),Z5772,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2378 112),Z6506,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3615,Z7579,Z3615,Z3615⟩⟩,⟨⟨(R Z1119 u54 54),Z5251,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R (R (R Z1893 u5 5) u33 33) u165 165),(R Z5986 u68 68),(R (R (R Z1893 u5 5) u33 33) u165 165),(R (R (R Z1893 u5 5) u33 33) u165 165)⟩,⟨(R u52 Z2645 52),(R (R (R Z6734 u18 18) u68 68) u82 82),(R u52 Z2645 52),(R u52 Z2645 52)⟩,Z4752⟩,⟨⟨Z1293,Z5376,Z1293,Z1293⟩,⟨(R u112 Z2065 112),(R (R (R Z6180 u18 18) u74 74) u82 82),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2991,(R Z7180 u74 74),Z2991,Z2991⟩,Z4865⟩⟩⟩,⟨⟨⟨⟨Z261,Z4909,Z261,Z261⟩,⟨Z1374,Z5407,Z1374,Z1374⟩,⟨(R (R Z2135 u73 73) u97 97),Z6252,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3034,(R (R Z7293 u18 18) u82 82),Z3034,Z3034⟩⟩,⟨⟨Z580,Z5059,Z580,Z580⟩,⟨Z1500,Z5687,Z1500,Z1500⟩,⟨Z2300,(R (R Z6395 u18 18) u82 82),Z2300,Z2300⟩,⟨Z3252,(R (R (R Z7509 u18 18) u58 58) u82 82),Z3252,Z3252⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5173,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1645 96),Z5827,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2430 112),Z6594,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3759⟩,⟨⟨Z1177,Z5277,Z1177,Z1177⟩,⟨(R u98 Z1962 98),(R Z6056 u70 70),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z6821 u68 68),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,Z4773⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z4931,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1400,Z5497,Z1400,Z1400⟩,⟨Z2201,Z6300,Z2201,Z2201⟩,⟨(R Z3075 u58 58),Z7336,(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5080,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨Z1516,Z5713,Z1516,Z1516⟩,⟨Z2333,Z6434,Z2333,Z2333⟩,⟨Z3333,(R (R Z7537 u18 18) u82 82),Z3333,Z3333⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5200,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u98 (R u66 Z1753 66) 98),Z5855,(R u98 (R u66 Z1753 66) 98),(R u98 (R u66 Z1753 66) 98)⟩,⟨(R u112 Z2474 112),(R Z6636 u54 54),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3874⟩,⟨⟨Z1199,Z5306,Z1199,Z1199⟩,⟨Z2007,(R (R Z6114 u18 18) u82 82),Z2007,Z2007⟩,⟨(R Z2839 u117 117),(R (R (R (R Z6956 u18 18) u58 58) u70 70) u82 82),(R Z2839 u117 117),(R Z2839 u117 117)⟩,Z4797⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u70 70),Z4971,(R (R Z401 u68 68) u70 70),(R (R Z401 u68 68) u70 70)⟩,⟨(R u32 Z1425 32),Z5547,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2228,(R Z6340 u58 58),Z2228,Z2228⟩,⟨Z3141,Z7411,Z3141,Z3141⟩⟩,⟨⟨Z695,Z5107,Z695,Z695⟩,⟨(R u96 Z1549 96),Z5744,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2350 48),(R Z6476 u54 54),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3458,(R (R (R Z7560 u18 18) u54 54) u82 82),Z3458,Z3458⟩⟩,⟨⟨Z1044,Z5225,Z1044,Z1044⟩,⟨(R (R Z1815 u67 67) u97 97),(R (R Z5899 u18 18) u82 82),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u113 Z2613 113),(R Z6692 u58 58),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4739⟩,⟨⟨(R u96 Z1242 96),Z5358,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2028,Z6156,Z2028,Z2028⟩,⟨(R u113 Z2930 113),(R (R Z7084 u18 18) u82 82),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4822⟩⟩,⟨⟨⟨Z531,Z5019,Z531,Z531⟩,⟨Z1471,Z5579,Z1471,Z1471⟩,⟨(R u48 Z2249 48),(R (R Z6367 u18 18) u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3193,(R (R Z7489 u18 18) u82 82),Z3193,Z3193⟩⟩,⟨⟨Z749,Z5144,Z749,Z749⟩,⟨(R u32 Z1582 32),Z5777,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2388 112),Z6520,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3619,(R Z7600 u54 54),Z3619,Z3619⟩⟩,⟨⟨(R (R Z1142 u70 70) u82 82),Z5255,(R (R Z1142 u70 70) u82 82),(R (R Z1142 u70 70) u82 82)⟩,⟨Z1899,(R Z6014 u68 68),Z1899,Z1899⟩,⟨Z2774,(R (R (R Z6765 u18 18) u68 68) u82 82),Z2774,Z2774⟩,Z4756⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z5380,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u112 Z2073 112),(R Z6188 u74 74),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2997 u114 114),(R (R (R Z7202 u18 18) u74 74) u82 82),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4875⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z4915,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨Z1380,Z5413,Z1380,Z1380⟩,⟨(R Z2158 u34 34),Z6266,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3041,(R (R Z7309 u18 18) u82 82),Z3041,Z3041⟩⟩,⟨⟨Z601,Z5063,Z601,Z601⟩,⟨Z1504,Z5695,Z1504,Z1504⟩,⟨Z2312,Z6402,Z2312,Z2312⟩,⟨Z3261,(R (R Z7514 u18 18) u82 82),Z3261,Z3261⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5182,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1649 96),Z5832,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2434 112),Z6602,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3763⟩,⟨⟨Z1185,Z5287,Z1185,Z1185⟩,⟨Z1978,(R Z6074 u70 70),Z1978,Z1978⟩,⟨Z2820,(R (R (R Z6887 u18 18) u70 70) u82 82),Z2820,Z2820⟩,Z4777⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4936,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1404,Z5525,Z1404,Z1404⟩,⟨Z2207,Z6308,Z2207,Z2207⟩,⟨(R Z3103 u116 116),(R Z7392 u58 58),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5086,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1521 32),Z5727,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2337,Z6442,Z2337,Z2337⟩,⟨Z3394,(R (R Z7542 u18 18) u82 82),Z3394,Z3394⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5204,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1770,Z5862,Z1770,Z1770⟩,⟨(R u112 Z2478 112),(R Z6644 u58 58),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3878⟩,⟨⟨(R u32 Z1209 32),Z5333,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2014,Z6120,Z2014,Z2014⟩,⟨Z2870,(R Z7044 u74 74),Z2870,Z2870⟩,Z4804⟩⟩,⟨⟨⟨Z471,Z4992,Z471,Z471⟩,⟨(R u96 Z1440 96),Z5560,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2232,Z6348,Z2232,Z2232⟩,⟨(R Z3152 u117 117),(R Z7420 u58 58),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z5122,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R u96 Z1559 96),Z5748,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2360 48),(R Z6484 u58 58),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3531,(R (R (R Z7564 u18 18) u58 58) u82 82),Z3531,Z3531⟩⟩,⟨⟨Z1070,Z5230,Z1070,Z1070⟩,⟨(R u52 Z1828 52),(R (R Z5956 u68 68) u70 70),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u113 Z2617 113),Z6700,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4743⟩,⟨⟨Z1250,Z5365,Z1250,Z1250⟩,⟨(R u48 Z2039 48),Z6164,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2937 113),(R (R (R Z7090 u18 18) u54 54) u82 82),(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z4842⟩⟩,⟨⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5036,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨Z1479,Z5603,Z1479,Z1479⟩,⟨(R u48 Z2261 48),(R (R Z6373 u18 18) u82 82),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3207,(R (R Z7494 u18 18) u82 82),Z3207,Z3207⟩⟩,⟨⟨Z764,Z5148,Z764,Z764⟩,⟨(R u96 Z1602 96),Z5782,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2402 48),Z6528,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3680,(R Z7625 u54 54),Z3680,Z3680⟩⟩,⟨⟨(R (R Z1147 u70 70) u82 82),Z5259,(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z6024 u68 68),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R (R Z6795 u18 18) u68 68) u82 82),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z4760⟩,⟨⟨Z1337,Z5392,Z1337,Z1337⟩,⟨Z2083,(R Z6206 u74 74),Z2083,Z2083⟩,⟨Z3006,(R (R (R Z7207 u18 18) u74 74) u82 82),Z3006,Z3006⟩,Z4882⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z4892,Z159,Z159⟩,⟨(R (R Z1358 u74 74) u82 82),Z5397,(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z6230 u74 74),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z7213 u18 18) u74 74) u82 82),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5045,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨Z1485,Z5660,Z1485,Z1485⟩,⟨(R u112 Z2279 112),(R (R Z6387 u18 18) u82 82),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3234,(R (R Z7500 u18 18) u82 82),Z3234,Z3234⟩⟩,⟨⟨Z772,Z5155,Z772,Z772⟩,⟨(R u96 Z1607 96),Z5813,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2407 48),Z6576,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3713,(R Z7686 u58 58),Z3713,Z3713⟩⟩,⟨⟨Z1161,Z5264,Z1161,Z1161⟩,⟨(R (R Z1945 u34 34) u54 54),(R Z6038 u70 70),(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨Z2787,(R (R (R Z6802 u18 18) u68 68) u82 82),Z2787,Z2787⟩,Z4765⟩⟩,⟨⟨⟨Z308,Z4922,Z308,Z308⟩,⟨Z1390,Z5422,Z1390,Z1390⟩,⟨(R u98 Z2167 98),(R Z6284 u58 58),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3046,(R (R Z7316 u18 18) u82 82),Z3046,Z3046⟩⟩,⟨⟨Z621,Z5068,Z621,Z621⟩,⟨Z1509,Z5700,Z1509,Z1509⟩,⟨Z2326,Z6416,Z2326,Z2326⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7520 u18 18) u82 82),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5189,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1654 96),Z5839,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2458 48),(R Z6618 u58 58),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3858⟩,⟨⟨Z1191,Z5298,Z1191,Z1191⟩,⟨Z1991,(R Z6094 u70 70),Z1991,Z1991⟩,⟨Z2831,(R (R (R Z6947 u18 18) u70 70) u82 82),Z2831,Z2831⟩,Z4787⟩⟩,⟨⟨⟨Z354,Z4952,Z354,Z354⟩,⟨Z1409,Z5536,Z1409,Z1409⟩,⟨Z2217,Z6322,Z2217,Z2217⟩,⟨Z3115,(R (R Z7403 u18 18) u82 82),Z3115,Z3115⟩⟩,⟨⟨Z676,Z5096,Z676,Z676⟩,⟨(R u32 Z1532 32),Z5733,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2342,Z6452,Z2342,Z2342⟩,⟨Z3433,(R (R Z7548 u18 18) u82 82),Z3433,Z3433⟩⟩,⟨⟨(R (R Z1036 u68 68) u82 82),Z5213,(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨Z1796,Z5869,Z1796,Z1796⟩,⟨(R u112 Z2483 112),(R Z6674 u54 54),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3885⟩,⟨⟨(R u32 Z1221 32),Z5338,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2021,Z6136,Z2021,Z2021⟩,⟨Z2890,Z7064,Z2890,Z2890⟩,Z4814⟩⟩,⟨⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z4999,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1451 96),Z5565,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2238,(R (R Z6356 u18 18) u82 82),Z2238,Z2238⟩,⟨Z3158,Z7457,Z3158,Z3158⟩⟩,⟨⟨Z738,Z5136,Z738,Z738⟩,⟨(R u32 Z1575 32),Z5767,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2375 112),Z6500,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3579,(R Z7575 u58 58),Z3579,Z3579⟩⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z5247,(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨Z1871,(R (R (R Z5974 u18 18) u68 68) u82 82),Z1871,Z1871⟩,⟨(R u52 (R u50 Z2642 50) 52),Z6710,(R u52 (R u50 Z2642 50) 52),(R u52 (R u50 Z2642 50) 52)⟩,Z4749⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5370,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u112 Z2058 112),(R (R (R Z6177 u18 18) u74 74) u82 82),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2984,Z7100,Z2984,Z2984⟩,Z4859⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z4905,(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨Z1364,Z5404,Z1364,Z1364⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R Z6240 u18 18) u82 82),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3031,(R Z7258 u74 74),Z3031,Z3031⟩⟩,⟨⟨Z568,Z5053,Z568,Z568⟩,⟨Z1497,Z5681,Z1497,Z1497⟩,⟨(R u112 Z2286 112),(R (R (R Z6391 u18 18) u58 58) u82 82),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3249,(R (R Z7505 u18 18) u82 82),Z3249,Z3249⟩⟩,⟨⟨Z777,Z5168,Z777,Z777⟩,⟨(R u32 Z1642 32),Z5824,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2411 48),Z6588,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3721,Z7781,Z3721,Z3721⟩⟩,⟨⟨Z1172,Z5269,Z1172,Z1172⟩,⟨(R u98 Z1955 98),(R Z6050 u70 70),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2807,(R Z6809 u68 68),Z2807,Z2807⟩,Z4769⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z4928,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨Z1397,Z5464,Z1397,Z1397⟩,⟨(R u98 Z2179 98),(R (R Z6294 u18 18) u82 82),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3050,(R Z7327 u54 54),Z3050,Z3050⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5072,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨Z1513,Z5704,Z1513,Z1513⟩,⟨Z2330,Z6424,Z2330,Z2330⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7534 u18 18) u54 54) u82 82),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z969,Z5194,Z969,Z969⟩,⟨(R u96 Z1658 96),Z5849,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2471 48),Z6626,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3863⟩,⟨⟨Z1196,Z5303,Z1196,Z1196⟩,⟨Z2002,Z6110,Z2002,Z2002⟩,⟨(R Z2835 u117 117),(R (R (R Z6952 u18 18) u70 70) u82 82),(R Z2835 u117 117),(R Z2835 u117 117)⟩,Z4792⟩⟩,⟨⟨⟨Z378,Z4962,Z378,Z378⟩,⟨(R u32 Z1414 32),Z5540,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2224,Z6334,Z2224,Z2224⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z7408 u18 18) u58 58) u82 82),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z680,Z5103,Z680,Z680⟩,⟨(R u96 Z1546 96),Z5741,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2346,Z6464,Z2346,Z2346⟩,⟨Z3439,(R (R (R Z7557 u18 18) u54 54) u82 82),Z3439,Z3439⟩⟩,⟨⟨(R (R Z1040 u68 68) u116 116),Z5220,(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨(R Z1812 u97 97),(R Z5879 u70 70),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2512 113),(R Z6684 u54 54),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z4735⟩,⟨⟨(R u96 Z1236 96),Z5353,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2025,Z6144,Z2025,Z2025⟩,⟨(R u113 Z2924 113),Z7078,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4819⟩⟩,⟨⟨⟨Z518,Z5007,Z518,Z518⟩,⟨(R u96 Z1458 96),Z5576,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2242,(R (R Z6360 u18 18) u82 82),Z2242,Z2242⟩,⟨(R (R Z3184 u54 54) u58 58),(R Z7483 u58 58),(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨Z742,Z5141,Z742,Z742⟩,⟨(R u32 Z1579 32),Z5774,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2385 112),Z6508,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3616,Z7580,Z3616,Z3616⟩⟩,⟨⟨(R (R Z1121 u18 18) u54 54),Z5252,(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R Z5994 u68 68),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u52 Z2646 52),(R Z6735 u68 68),(R u52 Z2646 52),(R u52 Z2646 52)⟩,Z4753⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z5377,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u112 Z2067 112),(R Z6182 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2993 u114 114),(R Z7181 u74 74),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4868⟩⟩⟩,⟨⟨⟨⟨Z262,Z4910,Z262,Z262⟩,⟨Z1375,Z5408,Z1375,Z1375⟩,⟨Z2136,Z6260,Z2136,Z2136⟩,⟨Z3035,Z7296,Z3035,Z3035⟩⟩,⟨⟨Z588,Z5060,Z588,Z588⟩,⟨Z1501,Z5692,Z1501,Z1501⟩,⟨Z2302,(R (R Z6396 u18 18) u82 82),Z2302,Z2302⟩,⟨Z3258,(R (R Z7510 u18 18) u82 82),Z3258,Z3258⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5178,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1646 96),Z5828,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2431 112),Z6596,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3760⟩,⟨⟨Z1180,Z5280,Z1180,Z1180⟩,⟨(R u98 Z1967 98),(R Z6058 u70 70),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R Z6826 u58 58) u68 68),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,Z4774⟩⟩,⟨⟨⟨Z335,Z4932,Z335,Z335⟩,⟨Z1401,Z5521,Z1401,Z1401⟩,⟨Z2203,Z6302,Z2203,Z2203⟩,⟨Z3081,(R Z7340 u58 58),Z3081,Z3081⟩⟩,⟨⟨Z654,Z5081,Z654,Z654⟩,⟨Z1517,Z5714,Z1517,Z1517⟩,⟨Z2334,Z6436,Z2334,Z2334⟩,⟨Z3335,(R (R Z7538 u18 18) u82 82),Z3335,Z3335⟩⟩,⟨⟨(R Z984 u81 81),Z5201,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u98 (R u66 Z1756 66) 98),Z5856,(R u98 (R u66 Z1756 66) 98),(R u98 (R u66 Z1756 66) 98)⟩,⟨(R u112 Z2475 112),Z6638,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3875⟩,⟨⟨Z1200,Z5329,Z1200,Z1200⟩,⟨Z2009,(R (R Z6115 u18 18) u82 82),Z2009,Z2009⟩,⟨Z2840,(R (R (R Z6957 u18 18) u70 70) u82 82),Z2840,Z2840⟩,Z4799⟩⟩,⟨⟨⟨(R Z403 u70 70),Z4973,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u32 Z1426 32),Z5548,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2229,Z6342,Z2229,Z2229⟩,⟨Z3144,Z7416,Z3144,Z3144⟩⟩,⟨⟨Z697,Z5109,Z697,Z697⟩,⟨(R u96 Z1556 96),Z5745,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2351 48),Z6478,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3460,(R (R (R Z7561 u18 18) u58 58) u82 82),Z3460,Z3460⟩⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z5227,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R Z1817 u67 67) u97 97),Z5946,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u113 Z2614 113),Z6694,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4740⟩,⟨⟨(R u96 Z1244 96),Z5359,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2029,(R Z6158 u58 58),Z2029,Z2029⟩,⟨(R u113 Z2933 113),(R (R Z7086 u18 18) u82 82),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4825⟩⟩,⟨⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5030,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨Z1473,Z5580,Z1473,Z1473⟩,⟨(R u48 Z2253 48),(R (R Z6368 u18 18) u82 82),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3201,(R (R Z7490 u18 18) u82 82),Z3201,Z3201⟩⟩,⟨⟨Z761,Z5145,Z761,Z761⟩,⟨(R u96 Z1599 96),Z5778,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2389 112),(R Z6522 u58 58),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3620,(R Z7613 u54 54),Z3620,Z3620⟩⟩,⟨⟨(R (R Z1144 u70 70) u82 82),Z5256,(R (R Z1144 u70 70) u82 82),(R (R Z1144 u70 70) u82 82)⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R Z6018 u58 58) u68 68),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2775,(R (R (R Z6779 u18 18) u68 68) u82 82),Z2775,Z2775⟩,Z4757⟩,⟨⟨Z1307,Z5381,Z1307,Z1307⟩,⟨(R u112 Z2074 112),(R Z6190 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2998 u114 114),(R (R (R Z7203 u18 18) u74 74) u82 82),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4876⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z4916,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨Z1385,Z5414,Z1385,Z1385⟩,⟨(R Z2159 u58 58),Z6268,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3042,(R (R Z7311 u18 18) u82 82),Z3042,Z3042⟩⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z5064,(R (R Z613 u68 68) u74 74),(R (R Z613 u68 68) u74 74)⟩,⟨Z1505,Z5696,Z1505,Z1505⟩,⟨Z2313,Z6404,Z2313,Z2313⟩,⟨Z3262,(R (R Z7515 u18 18) u82 82),Z3262,Z3262⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5183,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1650 96),Z5833,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2435 112),Z6604,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3764⟩,⟨⟨Z1186,Z5288,Z1186,Z1186⟩,⟨Z1980,(R Z6076 u70 70),Z1980,Z1980⟩,⟨Z2821,(R (R (R (R Z6903 u18 18) u70 70) u74 74) u82 82),Z2821,Z2821⟩,Z4778⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4940,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1405,Z5526,Z1405,Z1405⟩,⟨Z2209,Z6314,Z2209,Z2209⟩,⟨(R Z3104 u116 116),(R (R Z7398 u18 18) u82 82),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R Z668 u69 69),Z5087,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1522 32),Z5728,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2338,Z6444,Z2338,Z2338⟩,⟨Z3395,(R (R (R Z7543 u18 18) u58 58) u82 82),Z3395,Z3395⟩⟩,⟨⟨Z989,Z5205,Z989,Z989⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),Z5863,(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2479 112),Z6646,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3879⟩,⟨⟨(R u32 Z1212 32),Z5334,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2015,Z6122,Z2015,Z2015⟩,⟨Z2876,(R (R Z7054 u18 18) u82 82),Z2876,Z2876⟩,Z4805⟩⟩,⟨⟨⟨Z472,Z4994,Z472,Z472⟩,⟨(R u96 Z1444 96),Z5561,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2233,(R (R Z6350 u18 18) u82 82),Z2233,Z2233⟩,⟨(R Z3153 u117 117),Z7421,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z724,Z5127,Z724,Z724⟩,⟨(R u96 Z1560 96),Z5751,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2361 48),Z6486,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3540,(R (R (R Z7565 u18 18) u58 58) u82 82),Z3540,Z3540⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5231,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R Z1840 u34 34),(R Z5958 u68 68),(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R Z2626 u116 116),(R Z6702 u58 58),(R Z2626 u116 116),(R Z2626 u116 116)⟩,Z4744⟩,⟨⟨Z1254,Z5366,Z1254,Z1254⟩,⟨(R u48 Z2041 48),Z6166,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2939 113),(R (R Z7091 u18 18) u82 82),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4843⟩⟩,⟨⟨⟨Z557,Z5038,Z557,Z557⟩,⟨Z1480,Z5638,Z1480,Z1480⟩,⟨(R u112 Z2269 112),(R (R Z6375 u18 18) u82 82),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3208,(R (R (R Z7496 u18 18) u54 54) u82 82),Z3208,Z3208⟩⟩,⟨⟨Z765,Z5149,Z765,Z765⟩,⟨(R u96 Z1603 96),Z5784,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2403 48),Z6532,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3684,(R Z7630 u58 58),Z3684,Z3684⟩⟩,⟨⟨Z1148,Z5260,Z1148,Z1148⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R Z6026 u68 68),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R (R Z6797 u18 18) u68 68) u82 82),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z4761⟩,⟨⟨Z1340,Z5393,Z1340,Z1340⟩,⟨Z2084,(R (R Z6214 u54 54) u74 74),Z2084,Z2084⟩,⟨Z3009,(R (R (R Z7208 u18 18) u74 74) u82 82),Z3009,Z3009⟩,Z4883⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z4900,Z160,Z160⟩,⟨(R (R Z1359 u74 74) u82 82),Z5401,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2110,Z6234,Z2110,Z2110⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z7214 u18 18) u74 74) u82 82),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5046,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1486,Z5661,Z1486,Z1486⟩,⟨(R u112 Z2280 112),(R (R Z6388 u18 18) u82 82),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3235,(R (R Z7501 u18 18) u82 82),Z3235,Z3235⟩⟩,⟨⟨Z773,Z5157,Z773,Z773⟩,⟨(R u96 Z1608 96),Z5815,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2408 48),(R Z6582 u54 54),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3715,(R Z7727 u58 58),Z3715,Z3715⟩⟩,⟨⟨Z1162,Z5265,Z1162,Z1162⟩,⟨(R Z1948 u54 54),(R Z6042 u70 70),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2795,(R (R (R (R Z6803 u18 18) u58 58) u68 68) u82 82),Z2795,Z2795⟩,Z4766⟩⟩,⟨⟨⟨Z309,Z4923,Z309,Z309⟩,⟨Z1394,Z5452,Z1394,Z1394⟩,⟨Z2168,Z6288,Z2168,Z2168⟩,⟨Z3047,(R (R (R Z7317 u18 18) u58 58) u82 82),Z3047,Z3047⟩⟩,⟨⟨Z622,Z5069,Z622,Z622⟩,⟨Z1510,Z5701,Z1510,Z1510⟩,⟨Z2327,Z6418,Z2327,Z2327⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7521 u18 18) u82 82),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5191,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1655 96),Z5841,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2461 48),(R Z6620 u58 58),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3859⟩,⟨⟨Z1192,Z5299,Z1192,Z1192⟩,⟨Z1993,(R Z6098 u70 70),Z1993,Z1993⟩,⟨Z2832,(R (R (R Z6948 u18 18) u70 70) u82 82),Z2832,Z2832⟩,Z4789⟩⟩,⟨⟨⟨Z360,Z4957,Z360,Z360⟩,⟨Z1410,Z5537,Z1410,Z1410⟩,⟨Z2218,Z6324,Z2218,Z2218⟩,⟨Z3121,(R (R Z7404 u18 18) u82 82),Z3121,Z3121⟩⟩,⟨⟨Z677,Z5097,Z677,Z677⟩,⟨(R u32 Z1533 32),Z5738,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2343,Z6458,Z2343,Z2343⟩,⟨Z3434,(R (R (R Z7549 u18 18) u58 58) u82 82),Z3434,Z3434⟩⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z5214,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1797,Z5870,Z1797,Z1797⟩,⟨(R u112 Z2484 112),(R Z6676 u54 54),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3886⟩,⟨⟨(R u96 Z1229 96),Z5339,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2022,Z6138,Z2022,Z2022⟩,⟨(R Z2891 u116 116),(R (R Z7068 u18 18) u82 82),(R Z2891 u116 116),(R Z2891 u116 116)⟩,Z4816⟩⟩,⟨⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5000,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1452 96),Z5566,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2239,(R (R Z6357 u18 18) u82 82),Z2239,Z2239⟩,⟨(R (R Z3179 u54 54) u58 58),Z7460,(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩,⟨⟨Z739,Z5138,Z739,Z739⟩,⟨(R u32 Z1576 32),Z5768,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2376 112),Z6502,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3589,Z7576,Z3589,Z3589⟩⟩,⟨⟨Z1095,Z5248,Z1095,Z1095⟩,⟨Z1873,(R Z5978 u68 68),Z1873,Z1873⟩,⟨(R u52 (R u50 Z2643 50) 52),Z6712,(R u52 (R u50 Z2643 50) 52),(R u52 (R u50 Z2643 50) 52)⟩,Z4750⟩,⟨⟨Z1281,Z5372,Z1281,Z1281⟩,⟨(R u112 Z2061 112),(R (R (R Z6178 u18 18) u74 74) u82 82),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2985,(R (R (R Z7174 u18 18) u74 74) u82 82),Z2985,Z2985⟩,Z4860⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z4906,(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1370,Z5405,Z1370,Z1370⟩,⟨(R (R Z2133 u73 73) u97 97),Z6242,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3032,(R Z7265 u74 74),Z3032,Z3032⟩⟩,⟨⟨Z569,Z5057,Z569,Z569⟩,⟨Z1498,Z5683,Z1498,Z1498⟩,⟨(R u112 Z2287 112),(R (R (R Z6392 u18 18) u58 58) u82 82),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3250,(R (R (R Z7507 u18 18) u54 54) u82 82),Z3250,Z3250⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5170,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1643 96),Z5825,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2428 112),(R Z6590 u58 58),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3741,(R Z7849 u58 58),Z3741,Z3741⟩⟩,⟨⟨Z1173,Z5272,Z1173,Z1173⟩,⟨(R u98 Z1956 98),(R Z6052 u70 70),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R Z6814 u68 68),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩,Z4770⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z4929,(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨Z1398,Z5473,Z1398,Z1398⟩,⟨Z2189,(R (R Z6296 u18 18) u82 82),Z2189,Z2189⟩,⟨Z3051,(R Z7329 u58 58),Z3051,Z3051⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5077,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨Z1514,Z5706,Z1514,Z1514⟩,⟨Z2331,(R Z6430 u54 54),Z2331,Z2331⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7535 u18 18) u82 82),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z971,Z5196,Z971,Z971⟩,⟨(R u98 Z1749 98),Z5853,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2472 112),Z6628,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3864⟩,⟨⟨Z1197,Z5304,Z1197,Z1197⟩,⟨Z2004,Z6112,Z2004,Z2004⟩,⟨(R Z2836 u117 117),(R (R (R (R Z6954 u18 18) u54 54) u70 70) u82 82),(R Z2836 u117 117),(R Z2836 u117 117)⟩,Z4793⟩⟩,⟨⟨⟨Z379,Z4967,Z379,Z379⟩,⟨(R u32 Z1419 32),Z5541,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2226,Z6336,Z2226,Z2226⟩,⟨Z3134,(R (R Z7409 u18 18) u82 82),Z3134,Z3134⟩⟩,⟨⟨Z681,Z5104,Z681,Z681⟩,⟨(R u96 Z1547 96),Z5742,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2347,Z6466,Z2347,Z2347⟩,⟨Z3452,(R (R (R (R Z7558 u18 18) u54 54) u58 58) u82 82),Z3452,Z3452⟩⟩,⟨⟨(R (R (R Z1041 u68 68) u82 82) u116 116),Z5223,(R (R (R Z1041 u68 68) u82 82) u116 116),(R (R (R Z1041 u68 68) u82 82) u116 116)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5883,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R Z6686 u54 54),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117)⟩,Z4736⟩,⟨⟨(R u96 Z1238 96),Z5355,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2026,(R Z6152 u54 54),Z2026,Z2026⟩,⟨(R u113 Z2927 113),(R (R Z7082 u18 18) u82 82),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4820⟩⟩,⟨⟨⟨Z519,Z5015,Z519,Z519⟩,⟨Z1463,Z5577,Z1463,Z1463⟩,⟨(R u48 Z2243 48),(R (R Z6365 u18 18) u82 82),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3189,Z7484,Z3189,Z3189⟩⟩,⟨⟨Z747,Z5142,Z747,Z747⟩,⟨(R u32 Z1580 32),Z5775,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2386 112),(R Z6516 u54 54),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3617,(R Z7583 u54 54),Z3617,Z3617⟩⟩,⟨⟨Z1125,Z5253,Z1125,Z1125⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z5998 u68 68),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u52 Z2647 52),(R Z6744 u68 68),(R u52 Z2647 52),(R u52 Z2647 52)⟩,Z4754⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z5378,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u112 Z2070 112),(R Z6184 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2994 u114 114),(R Z7184 u74 74),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4870⟩⟩⟩,⟨⟨⟨⟨Z263,Z4911,Z263,Z263⟩,⟨Z1376,Z5409,Z1376,Z1376⟩,⟨Z2140,Z6262,Z2140,Z2140⟩,⟨Z3037,(R (R Z7307 u18 18) u82 82),Z3037,Z3037⟩⟩,⟨⟨Z590,Z5061,Z590,Z590⟩,⟨Z1502,Z5693,Z1502,Z1502⟩,⟨Z2305,(R (R Z6398 u18 18) u82 82),Z2305,Z2305⟩,⟨Z3259,(R (R Z7511 u18 18) u82 82),Z3259,Z3259⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5179,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1647 96),Z5829,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2432 112),Z6598,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3761⟩,⟨⟨Z1181,Z5285,Z1181,Z1181⟩,⟨(R Z1974 u70 70),(R Z6066 u70 70),(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨Z2818,(R Z6827 u68 68),Z2818,Z2818⟩,Z4775⟩⟩,⟨⟨⟨Z346,Z4933,Z346,Z346⟩,⟨Z1402,Z5522,Z1402,Z1402⟩,⟨Z2204,Z6304,Z2204,Z2204⟩,⟨(R Z3099 u116 116),Z7352,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z660,Z5082,Z660,Z660⟩,⟨Z1518,Z5720,Z1518,Z1518⟩,⟨Z2335,(R Z6438 u58 58),Z2335,Z2335⟩,⟨Z3337,(R (R Z7539 u18 18) u82 82),Z3337,Z3337⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5202,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5857,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2476 112),Z6640,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3876⟩,⟨⟨Z1201,Z5330,Z1201,Z1201⟩,⟨Z2010,(R (R Z6116 u18 18) u82 82),Z2010,Z2010⟩,⟨(R Z2864 u54 54),(R (R (R Z6958 u18 18) u70 70) u82 82),(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z4801⟩⟩,⟨⟨⟨(R Z404 u68 68),Z4974,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u32 Z1430 32),Z5550,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2230,Z6344,Z2230,Z2230⟩,⟨Z3147,(R Z7418 u54 54),Z3147,Z3147⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z5113,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨(R u96 Z1557 96),Z5746,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2352 48),Z6480,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3465,(R (R Z7562 u18 18) u82 82),Z3465,Z3465⟩⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z5228,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1818,Z5951,Z1818,Z1818⟩,⟨(R u113 Z2615 113),Z6696,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z4741⟩,⟨⟨(R u96 Z1245 96),Z5360,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2032 48),(R Z6160 u58 58),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2934 113),(R (R Z7087 u18 18) u82 82),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4839⟩⟩,⟨⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5032,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨Z1476,Z5581,Z1476,Z1476⟩,⟨(R u48 Z2255 48),(R (R Z6370 u18 18) u82 82),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3202,(R (R Z7492 u18 18) u82 82),Z3202,Z3202⟩⟩,⟨⟨Z762,Z5146,Z762,Z762⟩,⟨(R u96 Z1600 96),Z5779,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2390 112),(R Z6524 u58 58),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3656,Z7614,Z3656,Z3656⟩⟩,⟨⟨(R Z1145 u70 70),Z5257,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z6020 u58 58) u68 68),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2776,(R (R (R Z6793 u18 18) u68 68) u82 82),Z2776,Z2776⟩,Z4758⟩,⟨⟨Z1310,Z5389,Z1310,Z1310⟩,⟨(R u112 Z2076 112),(R Z6198 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2999,(R (R (R Z7204 u18 18) u74 74) u82 82),Z2999,Z2999⟩,Z4877⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z4917,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1386,Z5415,Z1386,Z1386⟩,⟨(R (R Z2162 u34 34) u58 58),(R Z6274 u54 54),(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,⟨Z3043,(R (R Z7312 u18 18) u82 82),Z3043,Z3043⟩⟩,⟨⟨(R Z616 u68 68),Z5065,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨Z1506,Z5697,Z1506,Z1506⟩,⟨Z2314,Z6406,Z2314,Z2314⟩,⟨Z3264,(R (R (R Z7517 u18 18) u54 54) u82 82),Z3264,Z3264⟩⟩,⟨⟨Z936,Z5184,Z936,Z936⟩,⟨(R u96 Z1651 96),Z5835,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2436 112),(R Z6612 u54 54),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3826⟩,⟨⟨Z1187,Z5291,Z1187,Z1187⟩,⟨Z1988,(R (R Z6082 u54 54) u70 70),Z1988,Z1988⟩,⟨Z2822,(R (R (R Z6918 u18 18) u70 70) u82 82),Z2822,Z2822⟩,Z4779⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4942,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1406,Z5528,Z1406,Z1406⟩,⟨Z2211,Z6316,Z2211,Z2211⟩,⟨Z3105,(R (R Z7399 u18 18) u82 82),Z3105,Z3105⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5091,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1523 32),Z5729,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2339,Z6446,Z2339,Z2339⟩,⟨Z3397,(R (R Z7544 u18 18) u82 82),Z3397,Z3397⟩⟩,⟨⟨Z995,Z5207,Z995,Z995⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z5864,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2480 112),Z6648,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3880⟩,⟨⟨(R u32 Z1215 32),Z5335,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2016,Z6126,Z2016,Z2016⟩,⟨Z2882,Z7059,Z2882,Z2882⟩,Z4807⟩⟩,⟨⟨⟨Z475,Z4995,Z475,Z475⟩,⟨(R u96 Z1445 96),Z5562,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2235,(R (R Z6352 u18 18) u82 82),Z2235,Z2235⟩,⟨(R Z3155 u117 117),(R Z7431 u58 58),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z735,Z5132,Z735,Z735⟩,⟨(R u96 Z1561 96),Z5764,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2362 48),Z6488,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3542,(R (R Z7566 u18 18) u82 82),Z3542,Z3542⟩⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z5234,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R u98 Z1845 98),(R (R Z5964 u68 68) u74 74),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u52 (R u50 Z2639 50) 52),(R Z6704 u58 58),(R u52 (R u50 Z2639 50) 52),(R u52 (R u50 Z2639 50) 52)⟩,Z4745⟩,⟨⟨Z1255,Z5367,Z1255,Z1255⟩,⟨(R u48 Z2045 48),Z6168,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2942,(R (R (R Z7092 u18 18) u58 58) u82 82),Z2942,Z2942⟩,Z4847⟩⟩,⟨⟨⟨(R (R Z559 u67 67) u73 73),Z5042,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1482,Z5657,Z1482,Z1482⟩,⟨(R u112 Z2273 112),(R (R Z6376 u18 18) u82 82),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3210,(R (R Z7497 u18 18) u82 82),Z3210,Z3210⟩⟩,⟨⟨Z767,Z5150,Z767,Z767⟩,⟨(R u96 Z1604 96),Z5785,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2404 48),Z6570,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3707,Z7635,Z3707,Z3707⟩⟩,⟨⟨Z1151,Z5261,Z1151,Z1151⟩,⟨Z1924,(R Z6030 u70 70),Z1924,Z1924⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R (R Z6798 u18 18) u68 68) u82 82),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z4762⟩,⟨⟨(R (R Z1354 u74 74) u82 82),Z5394,(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R Z6216 u54 54) u74 74),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z3018,(R (R (R (R Z7210 u18 18) u54 54) u74 74) u82 82),Z3018,Z3018⟩,Z4885⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z4903,Z161,Z161⟩,⟨Z1360,Z5402,Z1360,Z1360⟩,⟨Z2121,Z6236,Z2121,Z2121⟩,⟨Z3026,(R Z7225 u74 74),Z3026,Z3026⟩⟩,⟨⟨Z565,Z5050,Z565,Z565⟩,⟨Z1488,Z5668,Z1488,Z1488⟩,⟨(R u112 Z2281 112),(R (R (R Z6389 u18 18) u58 58) u82 82),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3236,(R (R Z7503 u18 18) u82 82),Z3236,Z3236⟩⟩,⟨⟨Z774,Z5160,Z774,Z774⟩,⟨(R u32 Z1628 32),Z5817,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2409 48),(R Z6584 u54 54),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3716,Z7769,Z3716,Z3716⟩⟩,⟨⟨Z1164,Z5266,Z1164,Z1164⟩,⟨(R u98 Z1951 98),(R (R (R Z6046 u18 18) u70 70) u82 82),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2796,(R (R (R Z6804 u18 18) u68 68) u82 82),Z2796,Z2796⟩,Z4767⟩⟩,⟨⟨⟨Z310,Z4926,Z310,Z310⟩,⟨Z1395,Z5459,Z1395,Z1395⟩,⟨(R u98 Z2170 98),Z6290,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3048,(R (R Z7318 u18 18) u82 82),Z3048,Z3048⟩⟩,⟨⟨Z628,Z5070,Z628,Z628⟩,⟨Z1511,Z5702,Z1511,Z1511⟩,⟨Z2328,Z6420,Z2328,Z2328⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7531 u18 18) u82 82),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z5192,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1656 96),Z5842,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2466 48),Z6622,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3860⟩,⟨⟨Z1193,Z5301,Z1193,Z1193⟩,⟨Z1996,(R Z6102 u74 74),Z1996,Z1996⟩,⟨Z2833,(R (R (R Z6950 u18 18) u70 70) u82 82),Z2833,Z2833⟩,Z4790⟩⟩,⟨⟨⟨Z366,Z4960,Z366,Z366⟩,⟨Z1411,Z5538,Z1411,Z1411⟩,⟨Z2219,(R Z6330 u54 54),Z2219,Z2219⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z7406 u18 18) u54 54) u82 82),(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z678,Z5100,Z678,Z678⟩,⟨(R u32 Z1534 32),Z5739,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2344,Z6460,Z2344,Z2344⟩,⟨Z3436,(R (R Z7550 u18 18) u82 82),Z3436,Z3436⟩⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u116 116),Z5216,(R (R (R Z1038 u68 68) u82 82) u116 116),(R (R (R Z1038 u68 68) u82 82) u116 116)⟩,⟨Z1799,Z5871,Z1799,Z1799⟩,⟨(R u112 Z2485 112),(R (R Z6680 u54 54) u58 58),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z4733⟩,⟨⟨(R u96 Z1232 96),Z5342,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2023,Z6140,Z2023,Z2023⟩,⟨(R Z2892 u116 116),Z7073,(R Z2892 u116 116),(R Z2892 u116 116)⟩,Z4817⟩⟩,⟨⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5001,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1456 96),Z5573,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2240,(R (R Z6358 u18 18) u82 82),Z2240,Z2240⟩,⟨(R (R Z3180 u54 54) u58 58),Z7470,(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩⟩,⟨⟨Z740,Z5139,Z740,Z740⟩,⟨(R u32 Z1577 32),Z5770,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2377 112),Z6504,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3614,Z7577,Z3614,Z3614⟩⟩,⟨⟨Z1098,Z5250,Z1098,Z1098⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),(R Z5982 u68 68),(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,⟨(R u52 (R u50 Z2644 50) 52),(R (R (R (R Z6717 u18 18) u68 68) u70 70) u82 82),(R u52 (R u50 Z2644 50) 52),(R u52 (R u50 Z2644 50) 52)⟩,Z4751⟩,⟨⟨Z1284,Z5374,Z1284,Z1284⟩,⟨(R u112 Z2064 112),(R (R (R Z6179 u18 18) u74 74) u82 82),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2988,(R Z7179 u74 74),Z2988,Z2988⟩,Z4861⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z4907,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1372,Z5406,Z1372,Z1372⟩,⟨(R (R Z2134 u73 73) u97 97),Z6244,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3033,(R Z7274 u74 74),Z3033,Z3033⟩⟩,⟨⟨Z579,Z5058,Z579,Z579⟩,⟨Z1499,Z5684,Z1499,Z1499⟩,⟨Z2295,(R (R Z6393 u18 18) u82 82),Z2295,Z2295⟩,⟨Z3251,(R (R Z7508 u18 18) u82 82),Z3251,Z3251⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5172,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1644 96),Z5826,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2429 112),(R Z6592 u58 58),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3758,(R Z7850 u58 58),Z3758,Z3758⟩⟩,⟨⟨Z1175,Z5274,Z1175,Z1175⟩,⟨Z1958,(R Z6054 u70 70),Z1958,Z1958⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z6816 u68 68),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,Z4772⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z4930,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨Z1399,Z5488,Z1399,Z1399⟩,⟨Z2193,Z6298,Z2193,Z2193⟩,⟨Z3052,Z7335,Z3052,Z3052⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5078,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨Z1515,Z5712,Z1515,Z1515⟩,⟨Z2332,(R Z6432 u54 54),Z2332,Z2332⟩,⟨Z3331,(R (R (R Z7536 u18 18) u58 58) u82 82),Z3331,Z3331⟩⟩,⟨⟨Z980,Z5197,Z980,Z980⟩,⟨(R u98 (R u66 Z1751 66) 98),Z5854,(R u98 (R u66 Z1751 66) 98),(R u98 (R u66 Z1751 66) 98)⟩,⟨(R u112 Z2473 112),(R Z6634 u54 54),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3873⟩,⟨⟨Z1198,Z5305,Z1198,Z1198⟩,⟨Z2006,(R (R Z6113 u18 18) u82 82),Z2006,Z2006⟩,⟨(R Z2837 u117 117),(R (R (R Z6955 u18 18) u70 70) u82 82),(R Z2837 u117 117),(R Z2837 u117 117)⟩,Z4796⟩⟩,⟨⟨⟨Z389,Z4969,Z389,Z389⟩,⟨(R u32 Z1424 32),Z5543,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2227,(R Z6338 u58 58),Z2227,Z2227⟩,⟨Z3135,(R (R Z7410 u18 18) u82 82),Z3135,Z3135⟩⟩,⟨⟨Z694,Z5106,Z694,Z694⟩,⟨(R u96 Z1548 96),Z5743,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2349 48),Z6468,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3456,(R (R (R Z7559 u18 18) u54 54) u82 82),Z3456,Z3456⟩⟩,⟨⟨Z1042,Z5224,Z1042,Z1042⟩,⟨(R (R Z1814 u67 67) u97 97),(R Z5887 u74 74),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u113 Z2612 113),(R Z6688 u54 54),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z4737⟩,⟨⟨(R u96 Z1241 96),Z5357,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2027,Z6154,Z2027,Z2027⟩,⟨(R u113 Z2928 113),(R (R Z7083 u18 18) u82 82),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4821⟩⟩,⟨⟨⟨Z522,Z5017,Z522,Z522⟩,⟨Z1466,Z5578,Z1466,Z1466⟩,⟨(R u48 Z2247 48),(R (R Z6366 u18 18) u82 82),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3191,(R Z7486 u58 58),Z3191,Z3191⟩⟩,⟨⟨Z748,Z5143,Z748,Z748⟩,⟨(R u32 Z1581 32),Z5776,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2387 112),Z6518,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3618,(R Z7585 u58 58),Z3618,Z3618⟩⟩,⟨⟨Z1130,Z5254,Z1130,Z1130⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z6002 u68 68),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u52 Z2648 52),(R (R (R (R Z6750 u18 18) u68 68) u74 74) u82 82),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z4755⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z5379,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R u112 Z2071 112),(R Z6186 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2996 u114 114),(R Z7193 u74 74),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4873⟩⟩⟩,⟨⟨⟨⟨Z267,Z4912,Z267,Z267⟩,⟨Z1379,Z5411,Z1379,Z1379⟩,⟨Z2143,Z6264,Z2143,Z2143⟩,⟨Z3038,(R (R Z7308 u18 18) u82 82),Z3038,Z3038⟩⟩,⟨⟨Z591,Z5062,Z591,Z591⟩,⟨Z1503,Z5694,Z1503,Z1503⟩,⟨Z2311,(R (R Z6400 u18 18) u82 82),Z2311,Z2311⟩,⟨Z3260,(R (R Z7513 u18 18) u82 82),Z3260,Z3260⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5181,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1648 96),Z5831,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2433 112),Z6600,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3762⟩,⟨⟨Z1184,Z5286,Z1184,Z1184⟩,⟨Z1977,(R Z6070 u70 70),Z1977,Z1977⟩,⟨Z2819,(R Z6879 u68 68),Z2819,Z2819⟩,Z4776⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4935,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1403,Z5524,Z1403,Z1403⟩,⟨Z2205,Z6306,Z2205,Z2205⟩,⟨Z3101,Z7379,Z3101,Z3101⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5083,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1520 32),Z5726,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2336,(R Z6440 u58 58),Z2336,Z2336⟩,⟨Z3339,(R (R (R Z7541 u18 18) u54 54) u82 82),Z3339,Z3339⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5203,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1765,Z5861,Z1765,Z1765⟩,⟨(R u112 Z2477 112),(R Z6642 u58 58),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3877⟩,⟨⟨(R u32 Z1203 32),Z5332,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2013,Z6118,Z2013,Z2013⟩,⟨Z2869,(R (R (R Z7039 u18 18) u74 74) u82 82),Z2869,Z2869⟩,Z4803⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),Z4985,(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,⟨(R u32 Z1432 32),Z5559,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2231,Z6346,Z2231,Z2231⟩,⟨Z3150,Z7419,Z3150,Z3150⟩⟩,⟨⟨(R Z721 u70 70),Z5116,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u96 Z1558 96),Z5747,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2359 48),(R Z6482 u58 58),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3467,(R (R Z7563 u18 18) u82 82),Z3467,Z3467⟩⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5229,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1827,(R (R Z5954 u68 68) u70 70),Z1827,Z1827⟩,⟨(R u113 Z2616 113),Z6698,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4742⟩,⟨⟨(R u96 Z1247 96),Z5363,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2035 48),Z6162,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2936 113),(R (R Z7088 u18 18) u82 82),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4840⟩⟩,⟨⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5035,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨Z1477,Z5585,Z1477,Z1477⟩,⟨(R u48 Z2260 48),(R (R Z6372 u18 18) u82 82),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3206,(R (R Z7493 u18 18) u82 82),Z3206,Z3206⟩⟩,⟨⟨Z763,Z5147,Z763,Z763⟩,⟨(R u96 Z1601 96),Z5780,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2401,Z6526,Z2401,Z2401⟩,⟨Z3672,(R (R Z7624 u54 54) u58 58),Z3672,Z3672⟩⟩,⟨⟨(R (R Z1146 u70 70) u82 82),Z5258,(R (R Z1146 u70 70) u82 82),(R (R Z1146 u70 70) u82 82)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R Z6022 u68 68),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2780,(R (R (R Z6794 u18 18) u68 68) u82 82),Z2780,Z2780⟩,Z4759⟩,⟨⟨(R Z1330 u58 58),Z5391,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨Z2079,(R Z6202 u74 74),Z2079,Z2079⟩,⟨Z3005,(R (R (R Z7206 u18 18) u74 74) u82 82),Z3005,Z3005⟩,Z4878⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z4920,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1388,Z5416,Z1388,Z1388⟩,⟨(R u98 Z2164 98),(R Z6276 u54 54),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3044,(R (R Z7313 u18 18) u82 82),Z3044,Z3044⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z5066,(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨Z1507,Z5698,Z1507,Z1507⟩,⟨Z2315,Z6408,Z2315,Z2315⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7518 u18 18) u82 82),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z941,Z5185,Z941,Z941⟩,⟨(R u96 Z1652 96),Z5836,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2437 112),Z6614,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3829⟩,⟨⟨Z1188,Z5292,Z1188,Z1188⟩,⟨Z1989,(R (R Z6084 u54 54) u70 70),Z1989,Z1989⟩,⟨Z2823,(R (R (R Z6932 u18 18) u70 70) u82 82),Z2823,Z2823⟩,Z4780⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4946,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1407,Z5529,Z1407,Z1407⟩,⟨Z2212,Z6318,Z2212,Z2212⟩,⟨Z3108,(R (R Z7400 u18 18) u82 82),Z3108,Z3108⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5092,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1530 32),Z5730,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2340,Z6448,Z2340,Z2340⟩,⟨Z3399,(R (R Z7545 u18 18) u82 82),Z3399,Z3399⟩⟩,⟨⟨Z997,Z5208,Z997,Z997⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z5865,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2481 112),Z6650,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3881⟩,⟨⟨(R u32 Z1218 32),Z5336,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2018,Z6128,Z2018,Z2018⟩,⟨(R Z2887 u116 116),Z7060,(R Z2887 u116 116),(R Z2887 u116 116)⟩,Z4810⟩⟩,⟨⟨⟨Z478,Z4996,Z478,Z478⟩,⟨(R u96 Z1446 96),Z5563,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2236,(R (R Z6354 u18 18) u82 82),Z2236,Z2236⟩,⟨(R Z3156 u117 117),Z7453,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z736,Z5133,Z736,Z736⟩,⟨(R u32 Z1573 32),Z5765,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2363 48),Z6492,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3564,Z7571,Z3564,Z3564⟩⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),Z5236,(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨(R u98 Z1846 98),(R Z5966 u68 68),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u52 (R u50 Z2640 50) 52),(R Z6706 u58 58),(R u52 (R u50 Z2640 50) 52),(R u52 (R u50 Z2640 50) 52)⟩,Z4746⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5368,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u48 Z2048 48),(R Z6170 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2978,(R (R Z7093 u18 18) u82 82),Z2978,Z2978⟩,Z4853⟩⟩,⟨⟨⟨(R (R Z560 u67 67) u73 73),Z5043,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1483,Z5658,Z1483,Z1483⟩,⟨(R u112 Z2274 112),(R (R (R Z6384 u18 18) u54 54) u82 82),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3211,(R (R (R Z7498 u18 18) u58 58) u82 82),Z3211,Z3211⟩⟩,⟨⟨Z768,Z5151,Z768,Z768⟩,⟨(R u96 Z1605 96),Z5786,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2405 48),Z6572,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3708,(R Z7682 u58 58),Z3708,Z3708⟩⟩,⟨⟨Z1159,Z5262,Z1159,Z1159⟩,⟨Z1928,(R (R Z6034 u70 70) u74 74),Z1928,Z1928⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R (R Z6799 u18 18) u68 68) u82 82),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z4763⟩,⟨⟨(R Z1356 u74 74),Z5395,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z6218 u74 74),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z7211 u18 18) u74 74) u82 82),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,Z4887⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36730 ok36730)
