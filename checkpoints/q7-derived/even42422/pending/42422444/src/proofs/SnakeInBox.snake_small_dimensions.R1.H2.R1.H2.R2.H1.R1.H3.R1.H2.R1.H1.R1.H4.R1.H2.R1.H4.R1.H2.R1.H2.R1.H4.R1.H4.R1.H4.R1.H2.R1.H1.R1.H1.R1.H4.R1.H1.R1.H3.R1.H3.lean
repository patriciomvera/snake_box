import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s37179 : Store4 := (node (node (node (node (node (node (lf 1220745) (lf 3309867) (lf 8707745990788493377558) (lf 1220745)) (node (lf 59926403964965) (lf 7822194189957278826520) (lf 59926403964965) (lf 59926403964965)) (node (lf 1459212463857270853) (lf 7822230230848925761582) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1827025) (lf 882795691481792545) (lf 1827025) (lf 1827025))) (node (node (lf 44533509398537) (lf 3539297) (lf 130852890460196) (lf 44533509398537)) (node (lf 16174686381) (lf 6862972507520915324956) (lf 16174686381) (lf 16174686381)) (node (lf 100949364644900102929465358) (lf 8043708256622689763380) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057627309) (lf 13557309514) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1269787) (lf 6715299469142098378768) (lf 8781560004074392862770) (lf 1269787)) (node (lf 135802102669491) (lf 9371783745845017919518) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470319253) (lf 9150548940839411433544) (lf 134704470319253) (lf 134704470319253)) (node (lf 1684412239320891446) (lf 7231862342004387381256) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1351717) (lf 7822239221555506102288) (lf 1351717) (lf 1351717)) (node (lf 8389107771) (lf 8855364989270316662824) (lf 8389107771) (lf 8389107771)) (node (lf 122610245066955) (lf 1107974028146950152) (lf 122610245066955) (lf 122610245066955)) (node (lf 1056881) (lf 9076861011850404134926) (lf 1056881) (lf 1056881)))) (node (node (node (lf 4899151881) (lf 3473719) (lf 91269800181786) (lf 4899151881)) (node (lf 1062952877965025450) (lf 6862999526919656341528) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 12101532535098593320968) (lf 9371783754641110941742) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1908903) (lf 882796797234806822) (lf 1908903) (lf 1908903))) (node (node (lf 1243039678521868309) (lf 3260783) (lf 107763280150566) (lf 1243039678521868309)) (node (lf 31339638579221) (lf 7600896313666168111132) (lf 31339638579221) (lf 31339638579221)) (node (lf 5436448841) (lf 9150485880549023481910) (lf 5436448841) (lf 5436448841)) (node (lf 17114734831) (lf 1157552661139882058) (lf 17114734831) (lf 17114734831))) (node (node (lf 119859250954395) (lf 7822122127965194256400) (lf 9076707919149887209540) (lf 119859250954395)) (node (lf 1515577) (lf 6641602578033813061672) (lf 1515577) (lf 1515577)) (node (lf 12617996333166656897046) (lf 8043744299713359953998) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 136905775554793) (lf 107761266884616) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3691372583) (lf 9298239956233342550032) (lf 3691372583) (lf 3691372583)) (node (lf 16980091037) (lf 7379481350381815316524) (lf 16980091037) (lf 16980091037)) (node (lf 8389369941) (lf 1062927584633036814) (lf 8389369941) (lf 8389369941)) (node (lf 3383707) (lf 8560027921910960783380) (lf 3383707) (lf 3383707)))) (node (node (node (lf 3020136465) (lf 3408201) (lf 8560172040397571784730) (lf 3020136465)) (node (lf 97318524477583) (lf 7896107267041817853976) (lf 97318524477583) (lf 97318524477583)) (node (lf 1486246156383649867) (lf 9371873826633658515502) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 16712016041) (lf 1157522972178006058) (lf 16712016041) (lf 16712016041))) (node (node (lf 47830836387863) (lf 3252619) (lf 8707664936990316838954) (lf 47830836387863)) (node (lf 101716973740197) (lf 9298140883638609985564) (lf 101716973740197) (lf 101716973740197)) (node (lf 8855378520966094717072) (lf 7896125300132025040954) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507057856689) (lf 1071986461069115425) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1302559) (lf 9371657637358869921808) (lf 134155988795496) (lf 1302559)) (node (lf 12416622745) (lf 9297942731852075089960) (lf 12416622745) (lf 12416622745)) (node (lf 8120901719) (lf 9372062998708729348180) (lf 8120901719) (lf 8120901719)) (node (lf 8389484603) (lf 8560235080896750436360) (lf 8389484603) (lf 8389484603))) (node (node (lf 97318121824421) (lf 9297861658262689251352) (lf 97318121824421) (lf 97318121824421)) (node (lf 12819226783) (lf 9371765739143089799212) (lf 12819226783) (lf 12819226783)) (node (lf 6376087639) (lf 1157536164841340948) (lf 6376087639) (lf 6376087639)) (node (lf 3408153) (lf 97866467393556) (lf 3408153) (lf 3408153)))) (node (node (node (lf 43433863667727) (lf 3277139) (lf 7231889378995314442276) (lf 43433863667727)) (node (lf 3288719405) (lf 9150296715071022415900) (lf 3288719405) (lf 3288719405)) (node (lf 7315497029) (lf 7822239241346715402292) (lf 7315497029) (lf 7315497029)) (node (lf 7181262891) (lf 13153894433) (lf 7181262891) (lf 7181262891))) (node (node (lf 1253401) (lf 3391869) (lf 8781713122063677227050) (lf 1253401)) (node (lf 9002857885867424645268) (lf 7527082316872943042590) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 46734814781461) (lf 9150666026733141884986) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028053) (lf 6124985639985762959368) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 105014031999119) (lf 9371720687753653223440) (lf 105014031999119) (lf 105014031999119)) (node (lf 103916399648923) (lf 8855274917277769089064) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564270233) (lf 1157506477221642248) (lf 14564270233) (lf 14564270233)) (node (lf 1153060609204256956) (lf 8781415869095107444750) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 8560118009301034107016) (lf 6641584554839210524696) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1564833) (lf 9371864818334892130348) (lf 1564833) (lf 1564833)) (node (lf 14967038111) (lf 738678859909857306) (lf 14967038111) (lf 14967038111)) (node (lf 3408159) (lf 8707773011286746021908) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1613973) (lf 3457325) (lf 115458787917846) (lf 1613973)) (node (lf 7315234853) (lf 9150359763266782461976) (lf 7315234853) (lf 7315234853)) (node (lf 117111747322053) (lf 7527091332868290822190) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810641) (lf 17248321572) (lf 1810641) (lf 1810641))) (node (node (lf 114910844559503) (lf 3260771) (lf 9003056033251550101540) (lf 114910844559503)) (node (lf 1466419) (lf 7379508363183486566428) (lf 1466419) (lf 1466419)) (node (lf 131406606491851) (lf 9150539922645040398388) (lf 131406606491851) (lf 131406606491851)) (node (lf 131957301805228) (lf 15570108449) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 50031738740763) (lf 7600743184681767469072) (lf 111063828348996) (lf 50031738740763)) (node (lf 105015642841255) (lf 9371864810638310735902) (lf 105015642841255) (lf 105015642841255)) (node (lf 134704470204565) (lf 9372062992111659581512) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130775) (lf 9076536749378697986056) (lf 16712130775) (lf 16712130775))) (node (node (lf 160531650773029) (lf 7527172381168909221904) (lf 160531650773029) (lf 160531650773029)) (node (lf 4094009373) (lf 7896161319033439420456) (lf 4094009373) (lf 4094009373)) (node (lf 999920078253867210) (lf 1157515273717448718) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 2105585) (lf 7748308132271480815636) (lf 2105585) (lf 2105585)))) (node (node (node (lf 40134926082057) (lf 3408193) (lf 7748398207562563272730) (lf 40134926082057)) (node (lf 26941189349415) (lf 7379517368183718068248) (lf 26941189349415) (lf 26941189349415)) (node (lf 128106595131529) (lf 7896107279136445759534) (lf 128106595131529) (lf 128106595131529)) (node (lf 135255904026790) (lf 11141128230) (lf 135255904026790) (lf 135255904026790))) (node (node (lf 117108525703317) (lf 3375473) (lf 9076680881059448520742) (lf 117108525703317)) (node (lf 29140480991253) (lf 9150422815860589019164) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436416017) (lf 7896134305132256542774) (lf 5436416017) (lf 5436416017)) (node (lf 140203907735727) (lf 1098989367538040865) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 4093878299) (lf 6198817656675055681552) (lf 127556905664586) (lf 4093878299)) (node (lf 8120639543) (lf 7822194198753371848744) (lf 8120639543) (lf 8120639543)) (node (lf 135804653068499) (lf 9371909873022863589454) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905641238713) (lf 8707745983091911983112) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12282306727) (lf 5829873772398985314328) (lf 12282306727) (lf 12282306727)) (node (lf 4228309039) (lf 9371729710346070769708) (lf 4228309039) (lf 4228309039)) (node (lf 8389369885) (lf 1157559254183215118) (lf 8389369885) (lf 8389369885)) (node (lf 3260685) (lf 6567788569145960087572) (lf 3260685) (lf 3260685)))) (node (node (node (lf 147337511141392) (lf 3539273) (lf 115459056353306) (lf 147337511141392)) (node (lf 131403384971431) (lf 7896125281440327368728) (lf 131403384971431) (lf 131403384971431)) (node (lf 119860593524939) (lf 9150548926545760272430) (lf 119860593524939) (lf 119860593524939)) (node (lf 132506789159081) (lf 1157536166317735978) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 5838725143) (lf 3424633) (lf 8781532978078582079530) (lf 5838725143)) (node (lf 134702859460787) (lf 6862945487022662680606) (lf 134702859460787) (lf 134702859460787)) (node (lf 185823505580115) (lf 8043708259921224646714) (lf 185823505580115) (lf 185823505580115)) (node (lf 9445818464107209818288) (lf 1157559260625666158) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 52228882915343) (lf 7527028265980833103888) (lf 135255768875116) (lf 52228882915343)) (node (lf 16711622809) (lf 7822230227550390878248) (lf 16711622809) (lf 16711622809)) (node (lf 5973385241) (lf 9372026971011221946454) (lf 5973385241) (lf 5973385241)) (node (lf 8523571259) (lf 7748299121773691174926) (lf 8523571259) (lf 8523571259))) (node (node (lf 97318121824393) (lf 6641539518842936737816) (lf 97318121824393) (lf 97318121824393)) (node (lf 516145) (lf 8043618180232095678508) (lf 516145) (lf 516145)) (node (lf 6376054863) (lf 1157559254585868308) (lf 6376054863) (lf 6376054863)) (node (lf 3522841) (lf 9076599806370551054356) (lf 3522841) (lf 3522841)))) (node (node (node (lf 113811198828687) (lf 3391829) (lf 97867541135396) (lf 113811198828687)) (node (lf 3288703017) (lf 7527028272577902870556) (lf 3288703017) (lf 3288703017)) (node (lf 130305886871749) (lf 7822257255745224917044) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792478765) (lf 945863679390810145) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 84122774184073) (lf 3506557) (lf 8781532982476628590642) (lf 84122774184073)) (node (lf 34638307680295) (lf 6863008537417445982238) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327672045589) (lf 9372080998813587701818) (lf 64327672045589) (lf 64327672045589)) (node (lf 138555110105300) (lf 7453151213295266594824) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 8191210140627843104918) (lf 7527055287578597376016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015911211163) (lf 7600959370658021179432) (lf 105015911211163) (lf 105015911211163)) (node (lf 51133398278171) (lf 765700456466169864) (lf 51133398278171) (lf 51133398278171)) (node (lf 8523800671) (lf 8707745986390446866446) (lf 8523800671) (lf 8523800671))) (node (node (lf 1342130966160048171) (lf 7527028270378879615000) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 1548449) (lf 8855364991469339918380) (lf 1548449) (lf 1548449)) (node (lf 778329) (lf 10805788698) (lf 778329) (lf 778329)) (node (lf 3309861) (lf 9076897043945958047764) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 188425) (lf 3227955) (lf 134150485868566) (lf 188425)) (node (lf 103915460059301) (lf 6715398552731947221016) (lf 103915460059301) (lf 103915460059301)) (node (lf 116561924391109) (lf 9371765740242601426990) (lf 116561924391109) (lf 116561924391109)) (node (lf 2105561) (lf 1157554857613033508) (lf 2105561) (lf 2105561))) (node (node (lf 7674638256168252850312) (lf 3211625) (lf 8707628905994274553894) (lf 7674638256168252850312)) (node (lf 168229171806259) (lf 8043591149838238384156) (lf 168229171806259) (lf 168229171806259)) (node (lf 999913480378728590) (lf 9372062981116543303732) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 69826572574799) (lf 15839010924) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1270064576834289691) (lf 9150269686876188377104) (lf 130855037943876) (lf 1270064576834289691)) (node (lf 135801968418967) (lf 9371900839435329765406) (lf 135801968418967) (lf 135801968418967)) (node (lf 9002984002601856041108) (lf 9298086866831360507980) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577650871) (lf 7453232278088559411208) (lf 16577650871) (lf 16577650871))) (node (node (lf 11611218085) (lf 9371846788543219826704) (lf 11611218085) (lf 11611218085)) (node (lf 12685107373) (lf 9150548923247225389096) (lf 12685107373) (lf 12685107373)) (node (lf 990912328639266970) (lf 882794047180668942) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3318163) (lf 6125012668180596998164) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11342651529) (lf 3522881) (lf 7231925402294775332890) (lf 11342651529)) (node (lf 61027123585067) (lf 9371765728147973521432) (lf 61027123585067) (lf 61027123585067)) (node (lf 1044949476249731208) (lf 7822338317239982850094) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 62129453998121) (lf 945847192018108454) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 12147990677) (lf 3482023) (lf 129753513033766) (lf 12147990677)) (node (lf 64325255864357) (lf 9371846795140289593372) (lf 64325255864357) (lf 64325255864357)) (node (lf 16174948559) (lf 9150666024534118629430) (lf 16174948559) (lf 16174948559)) (node (lf 1974385) (lf 1062964968028782625) (lf 1974385) (lf 1974385))) (node (node (lf 103914386186389) (lf 6862900443329807499280) (lf 135253487173706) (lf 103914386186389)) (node (lf 3825541145) (lf 6862972514117985091624) (lf 3825541145) (lf 3825541145)) (node (lf 999917878962176150) (lf 9371927887421373104206) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 9445854497302812360888) (lf 127552476479496) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 22542605918217) (lf 6641530511643681980440) (lf 22542605918217) (lf 22542605918217)) (node (lf 8523341871) (lf 7600869300864496861228) (lf 8523341871) (lf 8523341871)) (node (lf 14832853149) (lf 1157509776561881108) (lf 14832853149) (lf 14832853149)) (node (lf 3457297) (lf 8560036929110215540756) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1171471) (lf 3260747) (lf 134150754304026) (lf 1171471)) (node (lf 105015105872015) (lf 9371900836136794882072) (lf 105015105872015) (lf 105015105872015)) (node (lf 1679437) (lf 9371927869829187059758) (lf 1679437) (lf 1679437)) (node (lf 893035) (lf 1157560355573907498) (lf 893035) (lf 893035))) (node (node (lf 118208171548823) (lf 3539321) (lf 127554758180906) (lf 118208171548823)) (node (lf 134702591025317) (lf 7527046288075924013086) (lf 134702591025317) (lf 134702591025317)) (node (lf 119861130461395) (lf 9371873833230728282170) (lf 119861130461395) (lf 119861130461395)) (node (lf 68727597867093) (lf 5534662808028219293704) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 86441664234464075638292494) (lf 9371702673355143708688) (lf 8781596046065551425610) (lf 86441664234464075638292494)) (node (lf 4094124059) (lf 7527091329569755938856) (lf 4094124059) (lf 4094124059)) (node (lf 14564384981) (lf 9372026973210245202010) (lf 14564384981) (lf 14564384981)) (node (lf 1702428835981246522) (lf 6124994650483552600078) (lf 1702428835981246522) (lf 1702428835981246522))) (node (node (lf 128105521160357) (lf 7822131139562495524888) (lf 128105521160357) (lf 128105521160357)) (node (lf 466977) (lf 7822320301741961707564) (lf 466977) (lf 466977)) (node (lf 6375989279) (lf 1157516373765963798) (lf 6375989279) (lf 6375989279)) (node (lf 3277083) (lf 111060607123476) (lf 3277083) (lf 3277083)))) (node (node (node (lf 927837191354318991) (lf 3359067) (lf 7748515306650433257508) (lf 927837191354318991)) (node (lf 7583703081) (lf 6862963500321660567580) (lf 7583703081) (lf 7583703081)) (node (lf 990906280989769924) (lf 7822320306140008218676) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 62129722466349) (lf 1062957275004371012) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 101715094446217) (lf 3506559) (lf 115460666966066) (lf 101715094446217)) (node (lf 65424633258007) (lf 7527109338470707314718) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311307530437) (lf 8043708267617806041160) (lf 119311307530437) (lf 119311307530437)) (node (lf 1135043461982617780) (lf 9076464691784659927048) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 270367) (lf 6715425569931664982032) (lf 270367) (lf 270367)) (node (lf 855787295844221082) (lf 9371846801737359360040) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6107586635) (lf 17248092168) (lf 6107586635) (lf 6107586635)) (node (lf 1153061708850118846) (lf 129751902421006) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 102266259734699) (lf 9371702677753190219800) (lf 102266259734699) (lf 102266259734699)) (node (lf 2105529) (lf 9371900847131911159852) (lf 2105529) (lf 2105529)) (node (lf 761889) (lf 1157552657918656538) (lf 761889) (lf 761889)) (node (lf 3424553) (lf 90170020102166) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 319511) (lf 3391797) (lf 8781713111068560949270) (lf 319511)) (node (lf 130304812884133) (lf 7600842268271616311320) (lf 130304812884133) (lf 130304812884133)) (node (lf 48933166948361) (lf 8043618181331607306286) (lf 48933166948361) (lf 48933166948361)) (node (lf 9445732885817342951584) (lf 1157560355171254308) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 46731190542357) (lf 3309933) (lf 8560090982201348735014) (lf 46731190542357)) (node (lf 12483723443) (lf 7822239228152575868956) (lf 12483723443) (lf 12483723443)) (node (lf 5436465229) (lf 8855274924974350483510) (lf 5436465229) (lf 5436465229)) (node (lf 13503584177088541573198) (lf 17248977012) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 120409073901723) (lf 6198808649475800924176) (lf 8560199085085080240196) (lf 120409073901723)) (node (lf 7010591510958326464662) (lf 9371927861033094037534) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106587159) (lf 9371927886321861476428) (lf 48934106587159) (lf 48934106587159)) (node (lf 113643749955258445950943320) (lf 93467615510536) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1368103) (lf 9371873810140984098832) (lf 1368103) (lf 1368103)) (node (lf 12685058205) (lf 9372026945722454507560) (lf 12685058205) (lf 12685058205)) (node (lf 6241869901) (lf 17248141326) (lf 6241869901) (lf 6241869901)) (node (lf 3482023) (lf 6125057704176870785044) (lf 3482023) (lf 3482023)))) (node (node (node (lf 110511187435657) (lf 3260741) (lf 9076599809669085937690) (lf 110511187435657)) (node (lf 91277957943850287122137102) (lf 8043618169236979400728) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1663051) (lf 7896134300734210031662) (lf 1663051) (lf 1663051)) (node (lf 1621361843598065704) (lf 1157554857747251238) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 954862087519273109) (lf 3277173) (lf 9002956955159259398182) (lf 954862087519273109)) (node (lf 93089501971846011145191444) (lf 8043708243428550230044) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14027432081) (lf 8043681238323460374586) (lf 14027432081) (lf 14027432081)) (node (lf 111225898279994892218925104) (lf 1157554862176436328) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 990879889489084564) (lf 7895918111459421437968) (lf 134154512400466) (lf 990879889489084564)) (node (lf 12416639145) (lf 7895990182247599030312) (lf 12416639145) (lf 12416639145)) (node (lf 1108007568553951382) (lf 9372062995410194464846) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8523849835) (lf 135249057988616) (lf 8523849835) (lf 8523849835))) (node (node (lf 57727112224777) (lf 7600761203478323494936) (lf 57727112224777) (lf 57727112224777)) (node (lf 12819325087) (lf 7379517379178834346028) (lf 12819325087) (lf 12819325087)) (node (lf 16980353229) (lf 882794047583322132) (lf 16980353229) (lf 16980353229)) (node (lf 3277077) (lf 9076545763175022510100) (lf 3277077) (lf 3277077)))) (node (node (node (lf 43433863553039) (lf 3490127) (lf 6567788577942053109796) (lf 43433863553039)) (node (lf 8781505959783715651750) (lf 9372080980121890029592) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6241755211) (lf 9372062977818008420398) (lf 6241755211) (lf 6241755211)) (node (lf 7449960523) (lf 1157554858552557618) (lf 7449960523) (lf 7449960523))) (node (node (lf 117658348617879) (lf 3277179) (lf 135251339690026) (lf 117658348617879)) (node (lf 134702322458773) (lf 7600842271570151194654) (lf 134702322458773) (lf 134702322458773)) (node (lf 1744981) (lf 8855419042361449857082) (lf 1744981) (lf 1744981)) (node (lf 1675407239156768852) (lf 7453124191697502322696) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 87421577519247) (lf 7379472327789397770256) (lf 87421577519247) (lf 87421577519247)) (node (lf 3959840811) (lf 9371765736944066543656) (lf 3959840811) (lf 3959840811)) (node (lf 14564368585) (lf 9372081028500401651824) (lf 14564368585) (lf 14564368585)) (node (lf 8389566525) (lf 91268994875406) (lf 8389566525) (lf 8389566525))) (node (node (lf 8560118009301034123428) (lf 9297870665461944008728) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 96718788214909369626001440) (lf 7822338316140471222316) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 17114587355) (lf 1157552657650221078) (lf 17114587355) (lf 17114587355)) (node (lf 3391773) (lf 130851816718356) (lf 3391773) (lf 3391773)))) (node (node (node (lf 3288473615) (lf 3440993) (lf 111061680865316) (lf 3288473615)) (node (lf 11879702673) (lf 8043555121041219354652) (lf 11879702673) (lf 11879702673)) (node (lf 1062970472298815684) (lf 7822338320538517733428) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 13429734148749316948012) (lf 1098986069003108385) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 7969714099905612644488) (lf 6198790635077291409424) (lf 134152364916786) (lf 7969714099905612644488)) (node (lf 93696104730989123407855638) (lf 8043618172535514284062) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134705007206611) (lf 7896161336625625464904) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528440148023) (lf 7453160220494521352200) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1319071) (lf 7896017190651223769104) (lf 1319071) (lf 1319071)) (node (lf 1548349) (lf 8043699242826365239336) (lf 1548349) (lf 1548349)) (node (lf 104575551798932480008470554) (lf 1157554855733985288) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105473) (lf 8707773007988211138574) (lf 2105473) (lf 2105473))) (node (node (lf 12483674283) (lf 6862963498122637312024) (lf 12483674283) (lf 12483674283)) (node (lf 9445588753034933305504) (lf 9372080991117006307372) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 663585) (lf 1157560354500165658) (lf 663585) (lf 663585)) (node (lf 3162411) (lf 8781415873493153955862) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 1351817) (lf 3326251) (lf 8781532967083465801750) (lf 1351817)) (node (lf 4094009387) (lf 7895981166252251250712) (lf 4094009387) (lf 4094009387)) (node (lf 178125984563269) (lf 9371756733043346669614) (lf 178125984563269) (lf 178125984563269)) (node (lf 2105567) (lf 11006148641) (lf 2105567) (lf 2105567))) (node (node (lf 82209907429036952849072136) (lf 3162467) (lf 134151425392676) (lf 82209907429036952849072136)) (node (lf 11879653521) (lf 7822203199355556839452) (lf 11879653521) (lf 11879653521)) (node (lf 12322920488879407095822) (lf 8855364995867386429492) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 139104127393965) (lf 17248632906) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 32437673631771) (lf 6862873421732043227152) (lf 9076707909254282559538) (lf 32437673631771)) (node (lf 101717107859607) (lf 7600977379558972555294) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704738771141) (lf 8855419050058031251528) (lf 134704738771141) (lf 134704738771141)) (node (lf 1684415537855774774) (lf 90169080578056) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 29140078370853) (lf 9371765723749927010320) (lf 29140078370853) (lf 29140078370853)) (node (lf 4094074925) (lf 9150512894450206359592) (lf 4094074925) (lf 4094074925)) (node (lf 122610245066907) (lf 1157560353292206088) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105599) (lf 6124994653782087483412) (lf 2105599) (lf 2105599)))) (node (node (node (lf 22541666230281) (lf 3506487) (lf 8707610884998695272474) (lf 22541666230281)) (node (lf 1062952877763674276) (lf 7379508360984463310872) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 99135754527527676485861384) (lf 7527172397661583638574) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2023663) (lf 882796795087323174) (lf 2023663) (lf 2023663))) (node (node (lf 1243039680132513813) (lf 3285391) (lf 7748515307749944885286) (lf 1243039680132513813)) (node (lf 64325255864371) (lf 7822257242551085383708) (lf 64325255864371) (lf 64325255864371)) (node (lf 7583965261) (lf 9371846809433940754486) (lf 7583965261) (lf 7583965261)) (node (lf 16175194319) (lf 1062960569982205985) (lf 16175194319) (lf 16175194319))) (node (node (lf 119859250970779) (lf 8043483056850111528976) (lf 8781713136357328388164) (lf 119859250970779)) (node (lf 3825655861) (lf 6715389554328785485864) (lf 3825655861) (lf 3825655861)) (node (lf 135804250415315) (lf 8855401038958056620110) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775554777) (lf 7453367386077380771848) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1324087980348211239) (lf 9372026932528314974224) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 4228341815) (lf 7527055302971760164908) (lf 4228341815) (lf 4228341815)) (node (lf 6241820701) (lf 1157554856136638478) (lf 6241820701) (lf 6241820701)) (node (lf 3457287) (lf 8781388850795878055956) (lf 3457287) (lf 3457287)))) (node (node (node (lf 5167620113) (lf 3424585) (lf 8707745992987516633114) (lf 5167620113)) (node (lf 131403519221903) (lf 9371846792941266337816) (lf 131403519221903) (lf 131403519221903)) (node (lf 1486246157188956235) (lf 8043735274921919152174) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 15638012073) (lf 11408850977) (lf 15638012073) (lf 15638012073))) (node (node (lf 3691192343) (lf 3277175) (lf 107763548586026) (lf 3691192343)) (node (lf 101716973740181) (lf 9371927859933582409756) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728595) (lf 8043699252721969889338) (lf 1728595) (lf 1728595)) (node (lf 132507057660081) (lf 1157555961956515948) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 17044242358287) (lf 6420223621556246741008) (lf 135255500439656) (lf 17044242358287)) (node (lf 16711622837) (lf 9371729708147047514152) (lf 16711622837) (lf 16711622837)) (node (lf 5973401625) (lf 9372081013107238862932) (lf 5973401625) (lf 5973401625)) (node (lf 8389353531) (lf 8707809033486695284744) (lf 8389353531) (lf 8389353531))) (node (node (lf 101716168335525) (lf 9371648634557661675544) (lf 101716168335525) (lf 101716168335525)) (node (lf 17114325167) (lf 7527109346167288709164) (lf 17114325167) (lf 17114325167)) (node (lf 6376087631) (lf 945837291111456788) (lf 6376087631) (lf 6376087631)) (node (lf 3424537) (lf 7453286327881157722132) (lf 3424537) (lf 3424537)))) (node (node (node (lf 96217938927759) (lf 3293523) (lf 93469494558756) (lf 96217938927759)) (node (lf 3288719401) (lf 9371657643955939688476) (lf 3288719401) (lf 3288719401)) (node (lf 114912724082885) (lf 9371765743541136310324) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 13154394180) (lf 1941613) (lf 1941613))) (node (node (lf 84628054252200188107210772) (lf 3416479) (lf 9076870034442821681194) (lf 84628054252200188107210772)) (node (lf 1499191) (lf 7822230222052832739358) (lf 1499191) (lf 1499191)) (node (lf 64327135158293) (lf 9298239979323086733370) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028021) (lf 6272559592575707807752) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 122606218043535) (lf 6641611572038928285712) (lf 122606218043535) (lf 122606218043535)) (node (lf 103916399583387) (lf 9150422822457658785832) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711884953) (lf 738665114336788488) (lf 16711884953) (lf 16711884953)) (node (lf 1153060609204125884) (lf 97866064740366) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1400875) (lf 6715371531134182948888) (lf 1400875) (lf 1400875)) (node (lf 2105535) (lf 7822347323339725979692) (lf 2105535) (lf 2105535)) (node (lf 17114587343) (lf 1157516374034399258) (lf 17114587343) (lf 17114587343)) (node (lf 3178789) (lf 9003056024455457079316) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1613989) (lf 3457327) (lf 127553416003606) (lf 1613989)) (node (lf 90673421238059478307651620) (lf 9297933715856727310360) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758963909) (lf 7600878309163263246382) (lf 13758963909) (lf 13758963909)) (node (lf 2105565) (lf 1157536165915082788) (lf 2105565) (lf 2105565))) (node (node (lf 114910844559497) (lf 3309923) (lf 6567806593440074252326) (lf 114910844559497)) (node (lf 32439284441139) (lf 7527082315773431414812) (lf 32439284441139) (lf 32439284441139)) (node (lf 122609439694991) (lf 9371900851529957670964) (lf 122609439694991) (lf 122609439694991)) (node (lf 138554371571884) (lf 15570575464) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 1270046982769180699) (lf 7822104113566684741648) (lf 115461874925636) (lf 1270046982769180699)) (node (lf 105015642841239) (lf 7896134291938117009438) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003002018649834406084) (lf 9372081006510169096264) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130743) (lf 6567788562548890320904) (lf 16712130743) (lf 16712130743))) (node (node (lf 160532187643941) (lf 7600959357463881646096) (lf 160532187643941) (lf 160532187643941)) (node (lf 8389107757) (lf 8043735271623384268840) (lf 8389107757) (lf 8389107757)) (node (lf 8191345281055680184474) (lf 1157516373229092878) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3187075) (lf 8559964871516177481748) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10268844169) (lf 3440961) (lf 8707628899397204787226) (lf 10268844169)) (node (lf 61026184060971) (lf 7527091320773662916632) (lf 61026184060971) (lf 61026184060971)) (node (lf 128107668906121) (lf 8855337970971087274030) (lf 128107668906121) (lf 128107668906121)) (node (lf 1908841) (lf 17248337958) (lf 1908841) (lf 1908841))) (node (node (lf 12147957909) (lf 3408241) (lf 111061815083046) (lf 12147957909)) (node (lf 64324987412517) (lf 9297996768450533867548) (lf 64324987412517) (lf 64324987412517)) (node (lf 7583965201) (lf 9150512902146787754038) (lf 7583965201) (lf 7583965201)) (node (lf 132507191861423) (lf 1157559258209747018) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 6241361947) (lf 6346391609265000529936) (lf 129755928952906) (lf 6241361947)) (node (lf 3825639465) (lf 7895981175048344272936) (lf 3825639465) (lf 3825639465)) (node (lf 122609976631447) (lf 8855419053356566134862) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905641107641) (lf 9076680864566774104072) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12282355879) (lf 6198808653873847435288) (lf 12282355879) (lf 12282355879)) (node (lf 4228309023) (lf 6715425585324827770924) (lf 4228309023) (lf 4228309023)) (node (lf 14832853205) (lf 1107974028549603342) (lf 14832853205) (lf 14832853205)) (node (lf 3293453) (lf 7231871355800711905300) (lf 3293453) (lf 3293453)))) (node (node (node (lf 147339658625040) (lf 3162443) (lf 127553684439066) (lf 147339658625040)) (node (lf 105015105904783) (lf 9371864807339775852568) (lf 105015105904783) (lf 105015105904783)) (node (lf 13826097355) (lf 9371909855430677545006) (lf 13826097355) (lf 13826097355)) (node (lf 136904835670185) (lf 1157552658992398378) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 47832447049751) (lf 3449251) (lf 9076680883258471776298) (lf 47832447049751)) (node (lf 99517816152213) (lf 7527028273677414498334) (lf 99517816152213) (lf 99517816152213)) (node (lf 185823505596499) (lf 8855364999165921312826) (lf 185823505596499) (lf 185823505596499)) (node (lf 9445818464106941382832) (lf 1157560360137310318) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 52231030431771) (lf 7600815242275805528080) (lf 134156391448686) (lf 52231030431771)) (node (lf 9150418326558640242840) (lf 7896017203845363302440) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8120901705) (lf 9372062999808240975958) (lf 8120901705) (lf 8120901705)) (node (lf 7181393979) (lf 8559955861018387841038) (lf 7181393979) (lf 7181393979))) (node (node (lf 101716168335497) (lf 6862900447727854010392) (lf 101716168335497) (lf 101716168335497)) (node (lf 499761) (lf 9297996777246626889772) (lf 499761) (lf 499761)) (node (lf 8523604055) (lf 1157560354097512468) (lf 8523604055) (lf 8523604055)) (node (lf 3162395) (lf 107762072190996) (lf 3162395) (lf 3162395)))) (node (node (node (lf 95668115996815) (lf 3424597) (lf 7453286336677250744356) (lf 95668115996815)) (node (lf 3288702993) (lf 7895963154052764991516) (lf 3288702993) (lf 3288702993)) (node (lf 130306960629963) (lf 8043618184630142189620) (lf 130306960629963) (lf 130306960629963)) (node (lf 59930564993069) (lf 1044942872669356065) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 119307280507029) (lf 3539325) (lf 9002893911361545863218) (lf 119307280507029)) (node (lf 65425170161715) (lf 7527091324072197799966) (lf 65425170161715) (lf 65425170161715)) (node (lf 64327135043605) (lf 7600977402648716738632) (lf 64327135043605) (lf 64327135043605)) (node (lf 138555110105268) (lf 7748299118475156291592) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 8191210140627843104910) (lf 7822203192758487072784) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 102816351084699) (lf 7822320299542938452008) (lf 102816351084699) (lf 102816351084699)) (node (lf 6376087635) (lf 882780302412906504) (lf 6376087635) (lf 6376087635)) (node (lf 8523735103) (lf 111060204470286) (lf 8523735103) (lf 8523735103))) (node (node (lf 1342130966965354539) (lf 7600815246673852039192) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 2105533) (lf 9371873825534146887724) (lf 2105533) (lf 2105533)) (node (lf 778321) (lf 17248239642) (lf 778321) (lf 778321)) (node (lf 3326245) (lf 6272586621870053474326) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 319497) (lf 3277107) (lf 135249997512726) (lf 319497)) (node (lf 130303739125925) (lf 6862972505321892069400) (lf 130303739125925) (lf 130303739125925)) (node (lf 1646665) (lf 7527109347266800336942) (lf 1646665) (lf 1646665)) (node (lf 1777825) (lf 1071946878649925665) (lf 1777825) (lf 1777825))) (node (node (lf 936845490254913672) (lf 3309929) (lf 7231925408891845099558) (lf 936845490254913672)) (node (lf 102816619602099) (lf 8855247889082935050268) (lf 102816619602099) (lf 102816619602099)) (node (lf 1071971074416656526) (lf 9372080995515052818484) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 69826572574767) (lf 17248911468) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 102815008792731) (lf 9297843639466133225488) (lf 134153572876356) (lf 102815008792731)) (node (lf 105015642742935) (lf 8855419026968287068190) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002017000365523092) (lf 9371900864724097204300) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1144050661371592886) (lf 8560036922513145774088) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 12148088997) (lf 7896125277042280857616) (lf 12148088997) (lf 12148088997)) (node (lf 12685107357) (lf 9371909852132142661672) (lf 12685107357) (lf 12685107357)) (node (lf 999919527894007962) (lf 9529729038) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3350935) (lf 6567734525950431543316) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13490135177) (lf 3547567) (lf 97866870046746) (lf 13490135177)) (node (lf 61026049810447) (lf 7379535382582227583000) (lf 61026049810447) (lf 61026049810447)) (node (lf 1044953874296242312) (lf 7896125293534955274286) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 66527500509225) (lf 1044926379994693665) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14295474325) (lf 3506545) (lf 130853024677926) (lf 14295474325)) (node (lf 33538661720085) (lf 7896125283639350624284) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027448465) (lf 9372026953419035902006) (lf 14027448465) (lf 14027448465)) (node (lf 62129856946281) (lf 1157555960211685458) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 121506572230805) (lf 7379409277394614468624) (lf 127557442535506) (lf 121506572230805)) (node (lf 8120639529) (lf 7379481348182792060968) (lf 8120639529) (lf 8120639529)) (node (lf 9076798002144061571222) (lf 9150666037728258162766) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854497302812229816) (lf 129751499767816) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 57727112241189) (lf 6862891440528599253016) (lf 57727112241189) (lf 57727112241189)) (node (lf 8523341855) (lf 7822230229749414133804) (lf 8523341855) (lf 8523341855)) (node (lf 14832804045) (lf 747686058761961492) (lf 14832804045) (lf 14832804045)) (node (lf 3490065) (lf 8707610881700160389140) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2080514063) (lf 3293515) (lf 135250265948186) (lf 2080514063)) (node (lf 131403384938639) (lf 9371909843336049639448) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436448843) (lf 9150666020136072118318) (lf 5436448843) (lf 5436448843)) (node (lf 7315742795) (lf 11946696754) (lf 7315742795) (lf 7315742795))) (node (node (lf 118209782161559) (lf 3187075) (lf 129753781469226) (lf 118209782161559)) (node (lf 134702591025301) (lf 7822194193255813709854) (lf 134702591025301) (lf 134702591025301)) (node (lf 14363033811) (lf 8043735281518988918842) (lf 14363033811) (lf 14363033811)) (node (lf 68727597867061) (lf 5682236760618164142088) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 86441664369572614550798358) (lf 6420241635954756255760) (lf 8781713139655863271498) (lf 86441664369572614550798358)) (node (lf 4228341811) (lf 7822239234749645635624) (lf 4228341811) (lf 4228341811)) (node (lf 14564384969) (lf 9372081016405773746266) (lf 14564384969) (lf 14564384969)) (node (lf 1702429935492874298) (lf 82472901722126) (lf 1702429935492874298) (lf 1702429935492874298))) (node (node (lf 128104447385737) (lf 8043492068447412797464) (lf 128104447385737) (lf 128104447385737)) (node (lf 1056825) (lf 7896107278036934131756) (lf 1056825) (lf 1056825)) (node (lf 8523603999) (lf 1157522970835828758) (lf 8523603999) (lf 8523603999)) (node (lf 3293467) (lf 115458653700116) (lf 3293467) (lf 3293467)))) (node (node (node (lf 113261375897743) (lf 3318163) (lf 8560172045895129923620) (lf 113261375897743)) (node (lf 7583703057) (lf 7379472334386467536924) (lf 7583703057) (lf 7583703057)) (node (lf 1062963875027697860) (lf 7896107282434980642868) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 68726792233005) (lf 1157554859760517188) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 119309428007061) (lf 3539327) (lf 127555295051826) (lf 119309428007061)) (node (lf 65424633159703) (lf 7600896314765679738910) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771155) (lf 8855365006862502707272) (lf 134704738771155) (lf 134704738771155)) (node (lf 2023543) (lf 5682272789415183171592) (lf 2023543) (lf 2023543))) (node (node (lf 270365) (lf 7379508356586416799760) (lf 270365) (lf 270365)) (node (lf 855787295844155546) (lf 7600977385056530694184) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 50033349713947) (lf 1157540562082611208) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153061708849987774) (lf 130851414065166) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 102266259734699) (lf 6420241640352802766872) (lf 102266259734699) (lf 102266259734699)) (node (lf 1450145) (lf 9371909854331165917228) (lf 1450145) (lf 1450145)) (node (lf 729169) (lf 1157554856941944858) (lf 729169) (lf 729169)) (node (lf 3457321) (lf 91269531746326) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1179963994568507400) (lf 3424565) (lf 90170288537626) (lf 1179963994568507400)) (node (lf 846773498580123812) (lf 7822203197156533583896) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 57729259970569) (lf 8855274920576303972398) (lf 57729259970569) (lf 57729259970569)) (node (lf 2900074) (lf 801732003941990438) (lf 2900074) (lf 2900074))) (node (node (lf 46732801155093) (lf 3342701) (lf 8707664934791293583398) (lf 46732801155093)) (node (lf 12483739827) (lf 9371765730346996776988) (lf 12483739827) (lf 12483739827)) (node (lf 5436465225) (lf 9150422830154240180278) (lf 5436465225) (lf 5436465225)) (node (lf 13503584177088541573166) (lf 16510099574) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 102265185861787) (lf 6641530507245635469328) (lf 8707773037675025088580) (lf 102265185861787)) (node (lf 9076653869361651925158) (lf 9372026940224896368670) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65427317907539) (lf 9372026965513663807564) (lf 65427317907539) (lf 65427317907539)) (node (lf 113643749955258445950812216) (lf 7231925392399170682888) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 30239724216359) (lf 7896161305839299887120) (lf 30239724216359) (lf 30239724216359)) (node (lf 16980091061) (lf 9372062974519473537064) (lf 16980091061) (lf 16980091061)) (node (lf 8389369947) (lf 909815644944941070) (lf 8389369947) (lf 8389369947)) (node (lf 3514795) (lf 7231862348601457147924) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110512261177481) (lf 3293509) (lf 107762474844186) (lf 110512261177481)) (node (lf 97318524510375) (lf 7527172385566955733016) (lf 97318524510375) (lf 97318524510375)) (node (lf 50033081294923) (lf 8043708253324154880046) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175145161) (lf 1157555957258895398) (lf 16175145161) (lf 16175145161))) (node (node (lf 1237015) (lf 3309941) (lf 7231925411090868355114) (lf 1237015)) (node (lf 93091568025198314593337380) (lf 8043735265026314502172) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16174948553) (lf 8855337977568157040698) (lf 16174948553) (lf 16174948553)) (node (lf 132507192107241) (lf 1157555961688080488) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 8117414157133615939732) (lf 8043492064049366286352) (lf 135254024044626) (lf 8117414157133615939732)) (node (lf 12416639129) (lf 8043564134837543878696) (lf 12416639129) (lf 12416639129)) (node (lf 1777753) (lf 9372081009808703979598) (lf 1777753) (lf 1777753)) (node (lf 8523849819) (lf 7748542312855034740744) (lf 8523849819) (lf 8523849819))) (node (node (lf 89462576903014139050622984) (lf 8043483061248158040088) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 17114325179) (lf 7527091331768779194412) (lf 17114325179) (lf 17114325179)) (node (lf 14832738461) (lf 9932382228) (lf 14832738461) (lf 14832738461)) (node (lf 3293461) (lf 93468420816916) (lf 3293461) (lf 3293461)))) (node (node (node (lf 3154370575) (lf 3539279) (lf 7231871364596804927524) (lf 3154370575)) (node (lf 8781505959783715651726) (lf 6346391615862070296604) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7315497035) (lf 9372080992216517935150) (lf 7315497035) (lf 7315497035)) (node (lf 7449960491) (lf 1157555958064201778) (lf 7449960491) (lf 7449960491))) (node (node (lf 117659959230615) (lf 3309947) (lf 8707773023381373927466) (lf 117659959230615)) (node (lf 6936804533563976614036) (lf 7895990176750040891422) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972369477) (lf 9150566947541339553850) (lf 48933972369477) (lf 48933972369477)) (node (lf 1675407239156768820) (lf 7748272096877392019464) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 122606218076311) (lf 7527046280379342618640) (lf 122606218076311) (lf 122606218076311)) (node (lf 3959840795) (lf 7379535391378320605224) (lf 3959840795) (lf 3959840795)) (node (lf 16711885013) (lf 9372081032898448162936) (lf 16711885013) (lf 16711885013)) (node (lf 114852675792886373586534460) (lf 8560036925811680657422) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8560081976655523119240) (lf 9371657641756916432920) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1564861) (lf 7896125292435443646508) (lf 1564861) (lf 1564861)) (node (lf 14967070879) (lf 1157554856673509398) (lf 14967070879) (lf 14967070879)) (node (lf 3440925) (lf 134150351650836) (lf 3440925) (lf 3440925)))) (node (node (node (lf 5435957263) (lf 3473761) (lf 115459727441956) (lf 5435957263)) (node (lf 16174686383) (lf 9297933718055750565916) (lf 16174686383) (lf 16174686383)) (node (lf 1695823) (lf 8043699249423435006004) (lf 1695823) (lf 1695823)) (node (lf 13429788191944845393964) (lf 1157559257807093828) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 7969822190145161576596) (lf 6346364587667236257808) (lf 135251876560946) (lf 7969822190145161576596)) (node (lf 93696104730989123407757334) (lf 8855274911780210950174) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510330785941) (lf 9150539933640156676168) (lf 121510330785941) (lf 121510330785941)) (node (lf 69826975031351) (lf 84671522357256) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1319069) (lf 9371756716550672252944) (lf 1319069) (lf 1319069)) (node (lf 4094124085) (lf 9371864816135868874792) (lf 4094124085) (lf 4094124085)) (node (lf 121510733439179) (lf 1071945231127920648) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056895) (lf 8781559984283183562766) (lf 1056895) (lf 1056895))) (node (node (lf 1417261) (lf 7379472332187444281368) (lf 1417261) (lf 1417261)) (node (lf 1613893) (lf 7379508373079091216430) (lf 1613893) (lf 1613893)) (node (lf 106390194915959185433296928) (lf 747687700647411745) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3195179) (lf 97866601611286) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 1613961) (lf 3391789) (lf 9002893895968383074326) (lf 1613961)) (node (lf 7315234859) (lf 8043555118842196099096) (lf 7315234859) (lf 7315234859)) (node (lf 178126521434181) (lf 6863008546213539004462) (lf 178126521434181) (lf 178126521434181)) (node (lf 1826977) (lf 11007172644) (lf 1826977) (lf 1826977))) (node (node (lf 97316511015049) (lf 3195235) (lf 135250937036836) (lf 97316511015049)) (node (lf 16174686377) (lf 9371729701549977747484) (lf 16174686377) (lf 16174686377)) (node (lf 131405666967755) (lf 7896161325630509187124) (lf 131405666967755) (lf 131405666967755)) (node (lf 138554573168844) (lf 14094180434) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 50029859676187) (lf 7379382255796850196496) (lf 9076743938051301589042) (lf 50029859676187)) (node (lf 135802102669479) (lf 7896125284738862252062) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771093) (lf 9298239987019668127816) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114800375) (lf 7748371176069194350600) (lf 17114800375) (lf 17114800375))) (node (node (lf 1315079681447624741) (lf 7822257235954015617040) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 4094074909) (lf 9298086847040151207976) (lf 4094074909) (lf 4094074909)) (node (lf 122610245001371) (lf 725160913396727822) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105597) (lf 7231799298206673846292) (lf 2105597) (lf 2105597)))) (node (node (node (lf 40133852274697) (lf 3350935) (lf 7231889373497756303386) (lf 40133852274697)) (node (lf 1062952877965025444) (lf 7527082313574408159256) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 128107132035269) (lf 7600959373956556062766) (lf 128107132035269) (lf 128107132035269)) (node (lf 1958055) (lf 11140382753) (lf 1958055) (lf 1958055))) (node (node (lf 10537345173) (lf 3309935) (lf 8560172046994641551398) (lf 10537345173)) (node (lf 33538661834789) (lf 8043618171436002656284) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436448785) (lf 7822338321638029361206) (lf 5436448785) (lf 5436448785)) (node (lf 16175194287) (lf 1157554860163170378) (lf 16175194287) (lf 16175194287))) (node (node (lf 1286173) (lf 9150287701274697891856) (lf 9076861041537218084932) (lf 1286173)) (node (lf 3825655849) (lf 7379472340983537303592) (lf 3825655849) (lf 3825655849)) (node (lf 119311441748119) (lf 9150548944137946316878) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775554745) (lf 7748515291257270468616) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 100617059377319) (lf 9372062961325334003728) (lf 100617059377319) (lf 100617059377319)) (node (lf 4228341791) (lf 7600842279266732589100) (lf 4228341791) (lf 4228341791)) (node (lf 8389369933) (lf 1071945231530573838) (lf 8389369933) (lf 8389369933)) (node (lf 3178765) (lf 9002749779680795328532) (lf 3178765) (lf 3178765)))) (node (node (node (lf 5167751185) (lf 3457353) (lf 8781532969282489057306) (lf 5167751185)) (node (lf 105015105904807) (lf 7600977376260437671960) (lf 105015105904807) (lf 105015105904807)) (node (lf 1486246157188972619) (lf 9371900848231422787630) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 136905372803273) (lf 11409825834) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 47832447000599) (lf 3309943) (lf 7453367404769078444074) (lf 47832447000599)) (node (lf 134702591025331) (lf 9372026939125384740892) (lf 134702591025331) (lf 134702591025331)) (node (lf 50033618231379) (lf 9298077849736501100602) (lf 50033618231379) (lf 50033618231379)) (node (lf 9445818464107210014928) (lf 1157559260491448428) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 34636696870935) (lf 6641584550441164013584) (lf 130857722298476) (lf 34636696870935)) (node (lf 12416524441) (lf 7379508369780556333096) (lf 12416524441) (lf 12416524441)) (node (lf 5973385289) (lf 9371927891819419615318) (lf 5973385289) (lf 5973385289)) (node (lf 8523702363) (lf 9002956938666584981512) (lf 8523702363) (lf 8523702363))) (node (node (lf 92919941079177) (lf 6198817661073102192664) (lf 92919941079177) (lf 92919941079177)) (node (lf 17114325151) (lf 7600896322462261133356) (lf 17114325151) (lf 17114325151)) (node (lf 8523604059) (lf 1157552657516003348) (lf 8523604059) (lf 8523604059)) (node (lf 3473689) (lf 8560090972305744085012) (lf 3473689) (lf 3473689)))) (node (node (node (lf 113810124972175) (lf 3342675) (lf 8781415881189735350308) (lf 113810124972175)) (node (lf 3288719377) (lf 6641584557038233780252) (lf 3288719377) (lf 3288719377)) (node (lf 130306155323595) (lf 7527109350565335220276) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727060930667) (lf 17248583748) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 84628054252200188107210760) (lf 3441021) (lf 107764085456946) (lf 84628054252200188107210760)) (node (lf 31339772796967) (lf 8043591150937750011934) (lf 31339772796967) (lf 31339772796967)) (node (lf 48933972254741) (lf 9372026955618059157562) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905641074869) (lf 6567707497755597504520) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7010483411371519295630) (lf 6715398548333900709904) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 105015911276715) (lf 9371783751342576058408) (lf 105015911276715) (lf 105015911276715)) (node (lf 9150562459341049888920) (lf 747672307484598280) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1153060608667254972) (lf 107761669537806) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 32438747504683) (lf 6862945483724127797272) (lf 32438747504683) (lf 32438747504683)) (node (lf 1548473) (lf 7896134299634698403884) (lf 1548473) (lf 1548473)) (node (lf 14966972575) (lf 1157518573057687578) (lf 14966972575) (lf 14966972575)) (node (lf 3227941) (lf 9076843000750429503508) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 107763146588296) (lf 3162419) (lf 129752439291926) (lf 107763146588296)) (node (lf 97318390292645) (lf 9371720692151699734552) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295834821) (lf 7896026214343152943150) (lf 14295834821) (lf 14295834821)) (node (lf 1810593) (lf 1157552658589745188) (lf 1810593) (lf 1810593))) (node (node (lf 792721505079378056) (lf 3342691) (lf 7231889380094826070054) (lf 792721505079378056)) (node (lf 168228903354419) (lf 7600869292068403839004) (lf 168228903354419) (lf 168228903354419)) (node (lf 131405532717199) (lf 9371909858729212428340) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135039063399170220) (lf 17248878696) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 1270064574955225115) (lf 7895891089861657165840) (lf 127556503011396) (lf 1270064574955225115)) (node (lf 100617327796375) (lf 8855364983772758523934) (lf 100617327796375) (lf 100617327796375)) (node (lf 8117540287063797563540) (lf 7896134317226884448332) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905775308983) (lf 7231871349203642138632) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 160532187676709) (lf 7822320286348798918672) (lf 160532187676709) (lf 160532187676709)) (node (lf 8389107741) (lf 9371900844932887904296) (lf 8389107741) (lf 8389107741)) (node (lf 999920078253867162) (lf 801729253887852558) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3252619) (lf 9002686729286012026900) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11342585993) (lf 3473729) (lf 8781415875692177211418) (lf 11342585993)) (node (lf 25841409253391) (lf 7822239225953552613400) (lf 25841409253391) (lf 25841409253391)) (node (lf 1044953874766045380) (lf 9150485876150976970798) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 66528037642313) (lf 909818394999078950) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14295441557) (lf 3441009) (lf 115459861659686) (lf 14295441557)) (node (lf 64324987412501) (lf 9371783744745506291740) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027448525) (lf 9371900852629469298742) (lf 14027448525) (lf 14027448525)) (node (lf 16040714415) (lf 1157560357721391178) (lf 16040714415) (lf 16040714415))) (node (node (lf 4093878293) (lf 6420178585559972954128) (lf 130855440597066) (lf 4093878293)) (node (lf 3825639449) (lf 9371720700947792756776) (lf 3825639449) (lf 3825639449)) (node (lf 135804116164759) (lf 9150566958536455831630) (lf 135804116164759) (lf 135804116164759)) (node (lf 136904835801273) (lf 111059801817096) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 100067236446375) (lf 6346382606463792283672) (lf 100067236446375) (lf 100067236446375)) (node (lf 8523341879) (lf 7379508371979579588652) (lf 8523341879) (lf 8523341879)) (node (lf 14832853197) (lf 1157560353694859278) (lf 14832853197) (lf 14832853197)) (node (lf 3326221) (lf 91269397528596) (lf 3326221) (lf 3326221)))) (node (node (node (lf 147339658756112) (lf 3195211) (lf 129752707727386) (lf 147339658756112)) (node (lf 131404458746027) (lf 7822347312344609701912) (lf 131404458746027) (lf 131404458746027)) (node (lf 14631403723) (lf 8855419035764380090414) (lf 14631403723) (lf 14631403723)) (node (lf 1117024664621220008) (lf 1157554858015686698) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 5838921751) (lf 3473785) (lf 111062083518506) (lf 5838921751)) (node (lf 134702322573477) (lf 6862963501421172195358) (lf 134702322573477) (lf 134702322573477)) (node (lf 120410953392339) (lf 9150512904345811009594) (lf 120410953392339) (lf 120410953392339)) (node (lf 9445818463007429755056) (lf 1157560360539963508) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 52228882882575) (lf 7822176171160722800656) (lf 135255903092846) (lf 52228882882575)) (node (lf 1531963) (lf 6863008542915004121128) (lf 1531963) (lf 1531963)) (node (lf 5973286937) (lf 9372081014206750490710) (lf 5973286937) (lf 5973286937)) (node (lf 1702429936700964954) (lf 9002677718788222386190) (lf 1702429936700964954) (lf 1702429936700964954))) (node (node (lf 128104447402121) (lf 7379409281792660979736) (lf 128104447402121) (lf 128104447402121)) (node (lf 499745) (lf 7527172396562072010796) (lf 499745) (lf 499745)) (node (lf 6376054815) (lf 738672804677034006) (lf 6376054815) (lf 6376054815)) (node (lf 3195163) (lf 7453367392674450538516) (lf 3195163) (lf 3195163)))) (node (node (node (lf 113260302041231) (lf 3539285) (lf 8560090981101837107236) (lf 113260302041231)) (node (lf 7583703085) (lf 6420241642551826022428) (lf 7583703085) (lf 7583703085)) (node (lf 130306155323589) (lf 7527172400960118521908) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727060930637) (lf 1157552660737228868) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 101715094462601) (lf 3359103) (lf 9076680887656518287410) (lf 101715094462601)) (node (lf 30239992635415) (lf 8043600158137004769310) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762974726248130400632852) (lf 7822338331533634011208) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136355885252788) (lf 8559955857719852957704) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 8191210140627843072142) (lf 7895990169053459496976) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 7010609527555859234970) (lf 7896107275837910876200) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 52232909905947) (lf 1157532865501102088) (lf 52232909905947) (lf 52232909905947)) (node (lf 115457138711701987074490430) (lf 115458251046926) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1342130966965370923) (lf 7822176175558769311768) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 1515697) (lf 7896161321232462676012) (lf 1515697) (lf 1515697)) (node (lf 761945) (lf 1157536165243994138) (lf 761945) (lf 761945)) (node (lf 3211559) (lf 84672461881366) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 188431) (lf 3309875) (lf 8781559988681230073878) (lf 188431)) (node (lf 130304812884139) (lf 7379481339386699038744) (lf 130304812884139) (lf 130304812884139)) (node (lf 44535120437257) (lf 7600896323561772761134) (lf 44535120437257) (lf 44535120437257)) (node (lf 2105553) (lf 1157555957124677668) (lf 2105553) (lf 2105553))) (node (node (lf 1220629) (lf 3178861) (lf 97867675353126) (lf 1220629)) (node (lf 102266796671155) (lf 9371756723147742019612) (lf 102266796671155) (lf 102266796671155)) (node (lf 1071978771065200782) (lf 7600896327959819272246) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 62129856700463) (lf 15973228654) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 120407194837147) (lf 9371630615761105649680) (lf 135253084520516) (lf 120407194837147)) (node (lf 135802505322647) (lf 9150566932148176764958) (lf 135802505322647) (lf 135802505322647)) (node (lf 9003002018649834291348) (lf 8043744298613848326220) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2039929) (lf 9076545756577952743432) (lf 2039929) (lf 2039929))) (node (node (lf 12148121765) (lf 9371864802941729341456) (lf 12148121765) (lf 12148121765)) (node (lf 16980091067) (lf 8855419032465845207080) (lf 16980091067) (lf 16980091067)) (node (lf 1810525) (lf 10805690382) (lf 1810525) (lf 1810525)) (node (lf 3416479) (lf 84672327663636) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13490266249) (lf 3178821) (lf 8707664928194223816730) (lf 13490266249)) (node (lf 61027123585039) (lf 7527109335172172431384) (lf 61027123585039) (lf 61027123585039)) (node (lf 1044953874766045320) (lf 9371864819434403758126) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1621361844068098120) (lf 1157552658723962918) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 117110136348821) (lf 3539313) (lf 134151559610406) (lf 117110136348821)) (node (lf 64325524299813) (lf 8043699236229295472668) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027432137) (lf 9372062982216054931510) (lf 14027432137) (lf 14027432137)) (node (lf 111225898279995991998988336) (lf 1098993765584617505) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 121508719730843) (lf 7526983229984559317008) (lf 129756465823826) (lf 121508719730843)) (node (lf 8120639513) (lf 7527055300772736909352) (lf 8120639513) (lf 8120639513)) (node (lf 1108004270019068054) (lf 9298239990318203011150) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 9445854497302006923448) (lf 130851011411976) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 57727112241161) (lf 7379400274593406222360) (lf 57727112241161) (lf 57727112241161)) (node (lf 12819325111) (lf 7896017206044386557996) (lf 12819325111) (lf 12819325111)) (node (lf 16980353237) (lf 1157516373631746068) (lf 16980353237) (lf 16980353237)) (node (lf 3522833) (lf 8781397857995132813332) (lf 3522833) (lf 3522833)))) (node (node (node (lf 25840603766799) (lf 3342667) (lf 8781713113267584204826) (lf 25840603766799)) (node (lf 131404458745999) (lf 9372026936926361485336) (lf 131404458745999) (lf 131404458745999)) (node (lf 59928551710789) (lf 9298239972726016966702) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742763) (lf 17248436274) (lf 7315742763) (lf 7315742763))) (node (node (lf 118209782210711) (lf 3219847) (lf 130853293113386) (lf 118209782210711)) (node (lf 134702859460773) (lf 8043555122140730982430) (lf 134702859460773) (lf 134702859460773)) (node (lf 14631469267) (lf 9371900854828492554298) (lf 14631469267) (lf 14631469267)) (node (lf 66528305913909) (lf 6124958618387998687240) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 86441664369572614550798350) (lf 6641602564839673528336) (lf 9076870052035007725642) (lf 86441664369572614550798350)) (node (lf 4228341787) (lf 8855256902879259574312) (lf 4228341787) (lf 4228341787)) (node (lf 16711885015) (lf 9298276037806919712880) (lf 16711885015) (lf 16711885015)) (node (lf 2072701) (lf 84671925010446) (lf 2072701) (lf 2072701))) (node (node (lf 128105521160329) (lf 8855148807692109463576) (lf 128105521160329) (lf 128105521160329)) (node (lf 401441) (lf 9371846803936382615596) (lf 401441) (lf 401441)) (node (lf 14967070935) (lf 10805755926) (lf 14967070935) (lf 14967070935)) (node (lf 3326235) (lf 127553281785876) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1187857) (lf 3375457) (lf 8781532974780047196196) (lf 1187857)) (node (lf 11879702701) (lf 7527046286976412385308) (lf 11879702701) (lf 11879702701)) (node (lf 1062970472298815690) (lf 9371846808334429126708) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 13429788193594314408012) (lf 1071964470836232225) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 119309428007049) (lf 5756068777307456864272) (lf 129754318340146) (lf 119309428007049)) (node (lf 93694038668630720082395158) (lf 7822257243650597011486) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311307530389) (lf 9298086864632337252424) (lf 119311307530389) (lf 119311307530389)) (node (lf 69827109511255) (lf 6124994647185017716744) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 270361) (lf 7527082309176361648144) (lf 270361) (lf 270361)) (node (lf 846779546229620890) (lf 7822338313941447966760) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6107586587) (lf 1044909887320236040) (lf 6107586587) (lf 6107586587)) (node (lf 1153061708313116862) (lf 134149948997646) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 11678351531) (lf 6641602569237720039448) (lf 11678351531) (lf 11678351531)) (node (lf 2105521) (lf 9298140892434703007788) (lf 2105521) (lf 2105521)) (node (lf 1056857) (lf 1157555956453589018) (lf 1056857) (lf 1056857)) (node (lf 3506473) (lf 9076545764274534137878) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 1122313) (lf 3359031) (lf 6567788572444494970906) (lf 1122313)) (node (lf 8707709976289488486564) (lf 9371729699350954491928) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12101532535098593321028) (lf 9150422825756193669166) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1958121) (lf 1157522971909570598) (lf 1958121) (lf 1958121))) (node (node (lf 46732801187861) (lf 3211631) (lf 8781451911086266007590) (lf 46732801187861)) (node (lf 1482805) (lf 7379535384781250838556) (lf 1482805) (lf 1482805)) (node (lf 7583965263) (lf 7822320307239519846454) (lf 7583965263) (lf 7583965263)) (node (lf 13503521126143666798638) (lf 17248993398) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 119857371906203) (lf 6862891436130552741904) (lf 8781560013969997512772) (lf 119857371906203)) (node (lf 9076653869361651925142) (lf 9372062969021915398174) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232641470487) (lf 9372062994310682837068) (lf 52232641470487) (lf 52232641470487)) (node (lf 113643749955258445145505848) (lf 97865662087176) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3154452519) (lf 9371900831738748370960) (lf 3154452519) (lf 3154452519)) (node (lf 12684992669) (lf 9372080988917983051816) (lf 12684992669) (lf 12684992669)) (node (lf 6241869853) (lf 945844441963970574) (lf 6241869853) (lf 6241869853)) (node (lf 3547567) (lf 90169885884436) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110512261243017) (lf 3342661) (lf 7453367395972985421850) (lf 110512261243017)) (node (lf 97318524510351) (lf 7600959361861928157208) (lf 97318524510351) (lf 97318524510351)) (node (lf 58829979623499) (lf 9150512897748741242926) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175145129) (lf 1157559255793827878) (lf 16175145129) (lf 16175145129))) (node (node (lf 2080579607) (lf 3342709) (lf 97867943788586) (lf 2080579607)) (node (lf 93091568025198314593337364) (lf 8855419025868775440412) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14027399313) (lf 9150485882748046737466) (lf 14027399313) (lf 14027399313)) (node (lf 132507192107185) (lf 1157559260223012968) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 990895282853224602) (lf 8855148803294062952464) (lf 129757942218856) (lf 990895282853224602)) (node (lf 16711622839) (lf 8855220874082240544808) (lf 16711622839) (lf 16711622839)) (node (lf 5973401685) (lf 9371909876321398472788) (lf 5973401685) (lf 5973401685)) (node (lf 8523849787) (lf 8707773004689676255240) (lf 8523849787) (lf 8523849787))) (node (node (lf 89464347826477860678582280) (lf 8855139800492854706200) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12819292335) (lf 7822239236948668891180) (lf 12819292335) (lf 12819292335)) (node (lf 16980353181) (lf 10805739540) (lf 16980353181) (lf 16980353181)) (node (lf 3326229) (lf 9002776801278559600660) (lf 3326229) (lf 3326229)))) (node (node (node (lf 5301854223) (lf 3162451) (lf 91270471270436) (lf 5301854223)) (node (lf 8781505959783715618958) (lf 6862900449926877265948) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436448837) (lf 7379517383576880857140) (lf 5436448837) (lf 5436448837)) (node (lf 876619) (lf 1157559256599134258) (lf 876619) (lf 876619))) (node (node (lf 963870386419859607) (lf 3342715) (lf 8781559999676346351658) (lf 963870386419859607)) (node (lf 9002857885867424759972) (lf 9371729702649489375262) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 51132995625029) (lf 9298140900131284402234) (lf 51132995625029) (lf 51132995625029)) (node (lf 1675405039931916340) (lf 8707502788712033533960) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 105014032031887) (lf 7822194185559232315408) (lf 105014032031887) (lf 105014032031887)) (node (lf 3959775259) (lf 7600896320263237877800) (lf 3959775259) (lf 3959775259)) (node (lf 14564368537) (lf 134151224172660) (lf 14564368537) (lf 14564368537)) (node (lf 139104664527069) (lf 93468018163726) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8560118005452542083208) (lf 6346436649659320827928) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1564857) (lf 8043699245025388494892) (lf 1564857) (lf 1564857)) (node (lf 14967038159) (lf 1157559254720086038) (lf 14967038159) (lf 14967038159)) (node (lf 3490077) (lf 135249863294996) (lf 3490077) (lf 3490077)))) (node (node (node (lf 3288473609) (lf 3490145) (lf 127554355527716) (lf 3288473609)) (node (lf 11879686313) (lf 9371720694350722990108) (lf 11879686313) (lf 11879686313)) (node (lf 61028197556239) (lf 9371864822732938641460) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104396091597) (lf 1107993268392067105) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7969822190145161576584) (lf 6420151563962208682000) (lf 8560199075189475590194) (lf 7969822190145161576584)) (node (lf 101717107957927) (lf 9150422816960100646942) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470319301) (lf 9371900862525073948744) (lf 134704470319301) (lf 134704470319301)) (node (lf 1684415537923154006) (lf 7748326140072920563720) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1319065) (lf 7379517363785671557136) (lf 1319065) (lf 1319065)) (node (lf 4094124077) (lf 7822347321140702724136) (lf 4094124077) (lf 4094124077)) (node (lf 121510733439131) (lf 1098966828892192776) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056893) (lf 9002956941965119864846) (lf 1056893) (lf 1056893))) (node (node (lf 3288703019) (lf 7527046284777389129752) (lf 3288703019) (lf 3288703019)) (node (lf 46734412161093) (lf 7527082325669036064814) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827037) (lf 765702107411333156) (lf 1827037) (lf 1827037)) (node (lf 3244331) (lf 107762206408726) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 1351829) (lf 3440941) (lf 111060741341206) (lf 1351829)) (node (lf 4094009381) (lf 8855211858086892765208) (lf 4094009381) (lf 4094009381)) (node (lf 178126521466949) (lf 7379517380278345973806) (lf 178126521466949) (lf 178126521466949)) (node (lf 1810649) (lf 11006910500) (lf 1810649) (lf 1810649))) (node (node (lf 114908697059465) (lf 3228003) (lf 9002956954059747770404) (lf 114908697059465)) (node (lf 16174686353) (lf 6862999529118679597084) (lf 16174686353) (lf 16174686353)) (node (lf 114912858300559) (lf 8043735278220454035508) (lf 114912858300559) (lf 114912858300559)) (node (lf 138554573168812) (lf 17248698450) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 50031738724379) (lf 7526956208386795044880) (lf 9003074055346641010738) (lf 50031738724379)) (node (lf 135802102669463) (lf 8043699237328807100446) (lf 135802102669463) (lf 135802102669463)) (node (lf 134705007206597) (lf 9372026963314640552008) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204444672183) (lf 8781388844198808289288) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1315079681447624741) (lf 8043618164838932889616) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 8389107765) (lf 9371873823335123632168) (lf 8389107765) (lf 8389107765)) (node (lf 120410684874907) (lf 1157506477624295438) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105593) (lf 82473304375316) (lf 2105593) (lf 2105593)))) (node (node (node (lf 40134926016521) (lf 3375425) (lf 93468823470106) (lf 40134926016521)) (node (lf 1433647) (lf 7822230218754297856024) (lf 1433647) (lf 1433647)) (node (lf 128107668906181) (lf 7822320302841473335342) (lf 128107668906181) (lf 128107668906181)) (node (lf 2023591) (lf 11141390374) (lf 2023591) (lf 2023591))) (node (node (lf 99516339658901) (lf 3342703) (lf 9002893904764476096550) (lf 99516339658901)) (node (lf 64325524299827) (lf 8855274910680699322396) (lf 64325524299827) (lf 64325524299827)) (node (lf 7583965257) (lf 9371864823832450269238) (lf 7583965257) (lf 7583965257)) (node (lf 140203907735759) (lf 1157555959674814538) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1946378261) (lf 9371648630159615164432) (lf 115462277578826) (lf 1946378261)) (node (lf 3825655833) (lf 7527046293573482151976) (lf 3825655833) (lf 3825655833)) (node (lf 135804250415255) (lf 9298122896727891165262) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905641238745) (lf 8560172030501967134728) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 11745435815) (lf 9372080975723843518480) (lf 11745435815) (lf 11745435815)) (node (lf 8523341883) (lf 7822203208151649861676) (lf 8523341883) (lf 8523341883)) (node (lf 6241755165) (lf 1157555955648282638) (lf 6241755165) (lf 6241755165)) (node (lf 3244301) (lf 6272640663966070390804) (lf 3244301) (lf 3244301)))) (node (node (node (lf 5167751197) (lf 3490121) (lf 111061009776666) (lf 5167751197)) (node (lf 96218744414351) (lf 7822338305145354944536) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410416455883) (lf 8855401021365870575662) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905372803241) (lf 17248370730) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 3691241495) (lf 3408249) (lf 8707746001783609655338) (lf 3691241495)) (node (lf 103915996995749) (lf 9372080982320913285148) (lf 103915996995749) (lf 103915996995749)) (node (lf 185823237144659) (lf 7896134307331279798330) (lf 185823237144659) (lf 185823237144659)) (node (lf 9445818464107210014896) (lf 1157560360003092588) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 52228882915351) (lf 7379454313390888255504) (lf 134156257230956) (lf 52228882915351)) (node (lf 16711622825) (lf 7527082322370501181480) (lf 16711622825) (lf 16711622825)) (node (lf 8120901717) (lf 9150666042126304673878) (lf 8120901717) (lf 8120901717)) (node (lf 8523702331) (lf 81373390077966) (lf 8523702331) (lf 8523702331))) (node (node (lf 128104447402149) (lf 6346391613663047041048) (lf 128104447402149) (lf 128104447402149)) (node (lf 516153) (lf 7822257251347178405932) (lf 516153) (lf 516153)) (node (lf 6376087583) (lf 1098959680723755028) (lf 6376087583) (lf 6376087583)) (node (lf 3490073) (lf 8707664924895688933396) (lf 3490073) (lf 3490073)))) (node (node (node (lf 113811198713999) (lf 3375445) (lf 7231925407792333471780) (lf 113811198713999)) (node (lf 7583703087) (lf 6862945485923151052828) (lf 7583703087) (lf 7583703087)) (node (lf 121509793849541) (lf 7600896326860307644468) (lf 121509793849541) (lf 121509793849541)) (node (lf 68726792478797) (lf 1157536168062566468) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 84628054252200188107194376) (lf 3473789) (lf 7453367409167124955186) (lf 84628054252200188107194376)) (node (lf 65424767508531) (lf 9371756724247253647390) (lf 65424767508531) (lf 65424767508531)) (node (lf 64327672045637) (lf 9372062984415078187066) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104664330421) (lf 81372987424776) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8191075032088930599054) (lf 7379481334988652527632) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 105015911276699) (lf 7527172394363048755240) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794139) (lf 747686057956655112) (lf 1794139) (lf 1794139)) (node (lf 8523800687) (lf 7748515294555805351950) (lf 8523800687) (lf 8523800687))) (node (node (lf 58827831894059) (lf 7379454317788934766616) (lf 58827831894059) (lf 58827831894059)) (node (lf 1548465) (lf 8043708252224643252268) (lf 1548465) (lf 1548465)) (node (lf 17114587295) (lf 1157522971104264218) (lf 17114587295) (lf 17114587295)) (node (lf 3260709) (lf 9003074038853966594068) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 122889) (lf 3195187) (lf 130851950936086) (lf 122889)) (node (lf 130304007577771) (lf 6641611576436974796824) (lf 130304007577771) (lf 130304007577771)) (node (lf 14295867589) (lf 9150404811357684154414) (lf 14295867589) (lf 14295867589)) (node (lf 1777873) (lf 1062939679260966945) (lf 1777873) (lf 1777873))) (node (node (lf 936845490254913678) (lf 3178857) (lf 93469628776486) (lf 936845490254913678)) (node (lf 168229171789875) (lf 7822230220953321111580) (lf 168229171789875) (lf 168229171789875)) (node (lf 1071978771065200842) (lf 9372026952319524274228) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1957999) (lf 15838576673) (lf 1957999) (lf 1957999))) (node (node (lf 1270064576834273307) (lf 8043465042451602014224) (lf 129755526299716) (lf 1270064576834273307)) (node (lf 135801968418983) (lf 9371873817837565493278) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002018649834406036) (lf 8855365009061525962828) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783959) (lf 91268592222216) (lf 17114783959) (lf 17114783959))) (node (node (lf 99517413531813) (lf 7896107262643771342864) (lf 99517413531813) (lf 99517413531813)) (node (lf 12685107381) (lf 8855401018067335692328) (lf 12685107381) (lf 12685107381)) (node (lf 999920078253801626) (lf 1157522970298957838) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3285391) (lf 9076473705580984451092) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13490069641) (lf 3506497) (lf 9076563780872066908186) (lf 13490069641)) (node (lf 61026049810471) (lf 7896026202248525037592) (lf 61026049810471) (lf 61026049810471)) (node (lf 972891882211803272) (lf 9371846805035894243374) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 66528037642281) (lf 1157536166049300518) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 117110136316053) (lf 3457393) (lf 127554489745446) (lf 117110136316053)) (node (lf 31339638464533) (lf 7822320292945868685340) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027448521) (lf 9371927874227233570870) (lf 14027448521) (lf 14027448521)) (node (lf 1144046262788145326) (lf 1157552661676752978) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 85837127663781805736280084) (lf 6641539514444890226704) (lf 134153975529546) (lf 85837127663781805736280084)) (node (lf 8120639541) (lf 6715398561528040243240) (lf 8120639541) (lf 8120639541)) (node (lf 1108007568621101266) (lf 9298140911126400680014) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 9445854497302812360920) (lf 115457848393736) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1384489) (lf 6420169582758764707864) (lf 1384489) (lf 1384489)) (node (lf 4228243487) (lf 7527082324569524437036) (lf 4228243487) (lf 4228243487)) (node (lf 16980353243) (lf 1157507577538592788) (lf 16980353243) (lf 16980353243)) (node (lf 3440913) (lf 7748380189865518874644) (lf 3440913) (lf 3440913)))) (node (node (node (lf 147339658756124) (lf 3244363) (lf 130852219371546) (lf 147339658756124)) (node (lf 131403384971407) (lf 7896161310237346398232) (lf 131403384971407) (lf 131403384971407)) (node (lf 14631420107) (lf 9298140893534214635566) (lf 14631420107) (lf 14631420107)) (node (lf 7449976939) (lf 1157555957527330858) (lf 7449976939) (lf 7449976939))) (node (node (lf 100615985504407) (lf 3506553) (lf 115460130095146) (lf 100615985504407)) (node (lf 134702322573461) (lf 7379472335485979164702) (lf 134702322573461) (lf 134702322573461)) (node (lf 119861130461395) (lf 9298086856935755857978) (lf 119861130461395) (lf 119861130461395)) (node (lf 2007157) (lf 5460875831733246869512) (lf 2007157) (lf 2007157))) (node (node (lf 86440483642843358226989070) (lf 7895963147455695224848) (lf 135256305746036) (lf 86440483642843358226989070)) (node (lf 4094124083) (lf 7379517376979811090472) (lf 4094124083) (lf 4094124083)) (node (lf 8120901657) (lf 9150666044325327929434) (lf 8120901657) (lf 8120901657)) (node (lf 1702429936700964922) (lf 9076464695083194810382) (lf 1702429936700964922) (lf 1702429936700964922))) (node (node (lf 128104984289445) (lf 7526983234382605828120) (lf 128104984289445) (lf 128104984289445)) (node (lf 466993) (lf 7600959372857044434988) (lf 466993) (lf 466993)) (node (lf 8523604047) (lf 1157515274254319638) (lf 8523604047) (lf 8523604047)) (node (lf 3244315) (lf 8560172037099036901396) (lf 3244315) (lf 3244315)))) (node (node (node (lf 113261375783055) (lf 3359063) (lf 107763145932836) (lf 113261375783055)) (node (lf 3288670225) (lf 6641602571436743295004) (lf 3288670225) (lf 3288670225)) (node (lf 8707854109071898132676) (lf 7600959377255090946100) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727060930605) (lf 1062957271447273505) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 119307280507017) (lf 3383707) (lf 111062620389426) (lf 119307280507017)) (node (lf 65424633258023) (lf 7379535385880762466334) (lf 65424633258023) (lf 65424633258023)) (node (lf 102762974726248130400518164) (lf 9371864833728054919240) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 138554908508340) (lf 9002677715489687502856) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 1318945) (lf 9371729694952907980816) (lf 1318945) (lf 1318945)) (node (lf 855787295844221098) (lf 9298059825442386935848) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6376087579) (lf 10805641224) (lf 6376087579) (lf 6376087579)) (node (lf 1153061708850118878) (lf 127552879132686) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 102816082665643) (lf 7895963151853741735960) (lf 102816082665643) (lf 102816082665643)) (node (lf 1515681) (lf 8043735273822407524396) (lf 1515681) (lf 1515681)) (node (lf 761937) (lf 1157540563290570778) (lf 761937) (lf 761937)) (node (lf 3408169) (lf 8781343815899115896854) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 319503) (lf 3326259) (lf 9002956946363166375958) (lf 319503)) (node (lf 130304007577765) (lf 7527055291976643887128) (lf 130304007577765) (lf 130304007577765)) (node (lf 57730333745221) (lf 7822257252446690033710) (lf 57730333745221) (lf 57730333745221)) (node (lf 1712289) (lf 1157559255659610148) (lf 1712289) (lf 1712289))) (node (node (lf 29139004497941) (lf 3244397) (lf 7453286337776762372134) (lf 29139004497941)) (node (lf 12215287987) (lf 6863008536317934354460) (lf 12215287987) (lf 12215287987)) (node (lf 1071978770998050958) (lf 8043618185729653817398) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 69826438094895) (lf 17248927854) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 120409073885339) (lf 5829873768000938803216) (lf 7748542345840383574084) (lf 120409073885339)) (node (lf 135801968320663) (lf 9298140884738121613342) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761367) (lf 9371909871923351961676) (lf 1761367) (lf 1761367)) (node (lf 66528440393833) (lf 7231889363602151653384) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 98967590600869) (lf 7896134284241535614992) (lf 98967590600869) (lf 98967590600869)) (node (lf 12685058221) (lf 9298239969427482083368) (lf 12685058221) (lf 12685058221)) (node (lf 6241869909) (lf 9530515470) (lf 6241869909) (lf 6241869909)) (node (lf 3449251) (lf 9076491719979493965844) (lf 3449251) (lf 3449251)))) (node (node (node (lf 92919001391241) (lf 3227973) (lf 8781451904489196240922) (lf 92919001391241)) (node (lf 91276186993368266130636814) (lf 7822257240352062128152) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8560262142083443753096) (lf 7822347324439237607470) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1621361844068098088) (lf 1062940778772611105) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 14295670933) (lf 3178869) (lf 135251071254566) (lf 14295670933)) (node (lf 64324987297813) (lf 9371864809538799108124) (lf 64324987297813) (lf 64324987297813)) (node (lf 16174948557) (lf 9372080996614564446262) (lf 16174948557) (lf 16174948557)) (node (lf 111225898279995991730552880) (lf 1157559258746617938) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 846764701413228692) (lf 7822131135164449013776) (lf 130855977467986) (lf 846764701413228692)) (node (lf 12416639157) (lf 7822203205952626606120) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568621101206) (lf 9372026966613175435342) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 9445854496202495295672) (lf 134149546344456) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 57727649128485) (lf 7526974227183351070744) (lf 57727649128485) (lf 57727649128485)) (node (lf 12819325103) (lf 9371756731943835041836) (lf 12819325103) (lf 12819325103)) (node (lf 14832803997) (lf 882786895388745748) (lf 14832803997) (lf 14832803997)) (node (lf 3178773) (lf 9002758786880050085908) (lf 3178773) (lf 3178773)))) (node (node (node (lf 43432789811215) (lf 3359055) (lf 6272640672762163413028) (lf 43432789811215)) (node (lf 7010555477762724118670) (lf 9372062965723380514840) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5167996997) (lf 9372026949020989390894) (lf 5167996997) (lf 5167996997)) (node (lf 909419) (lf 1157552659529269298) (lf 909419) (lf 909419))) (node (node (lf 100066162573463) (lf 3244411) (lf 134151828045866) (lf 100066162573463)) (node (lf 134702859460757) (lf 6862972508620426952734) (lf 134702859460757) (lf 134702859460757)) (node (lf 14631485651) (lf 8043744288718243676218) (lf 14631485651) (lf 14631485651)) (node (lf 68727329169461) (lf 78074452492296) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 86441664369572614550765582) (lf 6715389541134645952528) (lf 9003083080138081812562) (lf 86441664369572614550765582)) (node (lf 32439015923739) (lf 9150404808059149271080) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564384921) (lf 9372063014101892137072) (lf 14564384921) (lf 14564384921)) (node (lf 8389566573) (lf 90169483231246) (lf 8389566573) (lf 8389566573))) (node (node (lf 6789194545579406164104) (lf 9150296712871999160344) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1056817) (lf 7600977387255553949740) (lf 1056817) (lf 1056817)) (node (lf 14967070927) (lf 17248206870) (lf 14967070927) (lf 14967070927)) (node (lf 3375389) (lf 129752305074196) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1140973577) (lf 3408225) (lf 9002893903664964468772) (lf 1140973577)) (node (lf 11879702697) (lf 7822194192156302082076) (lf 11879702697) (lf 11879702697)) (node (lf 1062970472097464516) (lf 7600977391653600460852) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13429788193594314407980) (lf 1157555959272161348) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 6789122479188201341064) (lf 5829855753602429288464) (lf 130853829984306) (lf 6789122479188201341064)) (node (lf 93696104730989123407855654) (lf 7896044219945569435678) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510330785989) (lf 9371873840927309676616) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827109511223) (lf 82472499068936) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 270353) (lf 7822230214356251344912) (lf 270353) (lf 270353)) (node (lf 855786745484361882) (lf 7896125290236420390952) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6107521051) (lf 1157552656710696968) (lf 6107521051) (lf 6107521051)) (node (lf 9445881518900173848766) (lf 135249460641806) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 12483657899) (lf 6715389545532692463640) (lf 12483657899) (lf 12483657899)) (node (lf 2105505) (lf 9372026947921477763116) (lf 2105505) (lf 2105505)) (node (lf 729121) (lf 1157559254988521498) (lf 729121) (lf 729121)) (node (lf 3522857) (lf 93468555034646) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1677860873) (lf 3424567) (lf 7231871359099246788634) (lf 1677860873)) (node (lf 1062946280693907620) (lf 6715425574329711493144) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12101460473106039078920) (lf 9297996778346138517550) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2023657) (lf 882796790993436705) (lf 2023657) (lf 2023657))) (node (node (lf 1243022086335823893) (lf 3244399) (lf 9076599816266155704358) (lf 1243022086335823893)) (node (lf 31339638579237) (lf 7527109337371195686940) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436465169) (lf 8855337975369133785142) (lf 5436465169) (lf 5436465169)) (node (lf 13503584176538449985582) (lf 1157540566511796298) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 981886983952629915) (lf 7379400270195359711248) (lf 9002920942854914785348) (lf 981886983952629915)) (node (lf 9076653869361651826838) (lf 9372080983420424912926) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426781003799) (lf 9372081008709192351820) (lf 65426781003799) (lf 65426781003799)) (node (lf 113643749955257345633878072) (lf 9002812823478508863496) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 3691323431) (lf 9371909838938003128336) (lf 3691323431) (lf 3691323431)) (node (lf 16980091053) (lf 6641611587432091074604) (lf 16980091053) (lf 16980091053)) (node (lf 6241820749) (lf 1157552657113350158) (lf 6241820749) (lf 6241820749)) (node (lf 3358983) (lf 7748371182666264117268) (lf 3358983) (lf 3358983)))) (node (node (node (lf 900812294652559497) (lf 3375433) (lf 7748515301152875118618) (lf 900812294652559497)) (node (lf 131403519221931) (lf 7822320290746845429784) (lf 131403519221931) (lf 131403519221931)) (node (lf 1486237360290627659) (lf 9298086850338686091310) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16712016073) (lf 1157560355305472038) (lf 16712016073) (lf 16712016073))) (node (node (lf 30238650343447) (lf 3211639) (lf 7453286339975785627690) (lf 30238650343447)) (node (lf 93091568025198314593222676) (lf 9150566931048665137180) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16174948497) (lf 9371846811632964010042) (lf 16174948497) (lf 16174948497)) (node (lf 132507057856721) (lf 1157560359734657128) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 990895282853224596) (lf 9297870661063897497616) (lf 130857453863016) (lf 990895282853224596)) (node (lf 12416622761) (lf 9150368779262130241576) (lf 12416622761) (lf 12416622761)) (node (lf 5973401673) (lf 9372026969911710318676) (lf 5973401673) (lf 5973401673)) (node (lf 8389484635) (lf 9002920909869565952008) (lf 8389484635) (lf 8389484635))) (node (node (lf 89464347826477860678565896) (lf 9150287705672744402968) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12819292319) (lf 7896026213243641315372) (lf 12819292319) (lf 12819292319)) (node (lf 1826911) (lf 17248190484) (lf 1826911) (lf 1826911)) (node (lf 3375385) (lf 7231925398996240449556) (lf 3375385) (lf 3375385)))) (node (node (node (lf 5301985295) (lf 3227987) (lf 8781397866791225835556) (lf 5301985295)) (node (lf 1450033) (lf 8043492070646436053020) (lf 1450033) (lf 1450033)) (node (lf 6241755205) (lf 7527091336166825705524) (lf 6241755205) (lf 6241755205)) (node (lf 876587) (lf 1157560356110778418) (lf 876587) (lf 876587))) (node (node (lf 117659959279767) (lf 3375485) (lf 8781596028473365381162) (lf 117659959279767)) (node (lf 9002857885867424759956) (lf 6862999530218191224862) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135158341) (lf 9371927876426256826426) (lf 64327135158341) (lf 64327135158341)) (node (lf 1675407238955171892) (lf 6051198663690790535176) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 122606218076303) (lf 7895981161854204739600) (lf 122606218076303) (lf 122606218076303)) (node (lf 103916399648939) (lf 8043618178033072422952) (lf 103916399648939) (lf 103916399648939)) (node (lf 16711885001) (lf 725157614459142152) (lf 16711885001) (lf 16711885001)) (node (lf 139104664527037) (lf 8707628892800135020558) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8560118009301034123400) (lf 6420223625954293252120) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1564849) (lf 8855355984270085161004) (lf 1564849) (lf 1564849)) (node (lf 17114587351) (lf 1157560354231730198) (lf 17114587351) (lf 17114587351)) (node (lf 3359007) (lf 8560199058696801173524) (lf 3359007) (lf 3359007)))) (node (node (node (lf 5435957257) (lf 3514795) (lf 129753378816036) (lf 5435957257)) (node (lf 11879686289) (lf 6641611578635998052380) (lf 11879686289) (lf 11879686289)) (node (lf 12322920488879407095882) (lf 7822347327737772490804) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 139104396091565) (lf 13556596769) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7969822190145161560200) (lf 6641512492847125954576) (lf 8707773027779420438578) (lf 7969822190145161560200)) (node (lf 101717107957911) (lf 9297996769550045495326) (lf 101717107957911) (lf 101717107957911)) (node (lf 117112149942421) (lf 8855401035659521736776) (lf 117112149942421) (lf 117112149942421)) (node (lf 1684415537923153974) (lf 6272631650169745866760) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1319057) (lf 7527091316375616405520) (lf 1319057) (lf 1319057)) (node (lf 4094124061) (lf 7896134297435675148328) (lf 4094124061) (lf 4094124061)) (node (lf 121510733373595) (lf 1157559253780561928) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056889) (lf 8781713106670514438158) (lf 1056889) (lf 1056889))) (node (node (lf 3020251173) (lf 7600833261072361553944) (lf 3020251173) (lf 3020251173)) (node (lf 1459212463857270853) (lf 7600869301964008489006) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1827033) (lf 801730896981164065) (lf 1827033) (lf 1827033)) (node (lf 3260715) (lf 7748515298953851863062) (lf 3260715) (lf 3260715)))))))
set_option maxRecDepth 524288 in
private def p37179 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4564261818516b20ccc41d83ff195a1e2465982710d0a198c30a86110be6152c35c8ca3115a10243cb87f1037e00742174a7b8f061e2465982710f0e32d419991590cc61de430a83f707ea232446687970f3222b43f986b9037e12ac00e8093130520ee36885470b421c7c2769233118d0ffe0c287890f0a1a14228868703f645643c18787196a32dc65683ff1b8a140427f8ebd1cda1b4c0c3c187080d0ffe3c18cad0f0e32d42288785196e1e2430e864d082610241ff829d0da61bac764865724d10ffe1ff8e770cae1e4630d91f111050ffe1ff8187907a47dc0c641858f121e1434284510d0e07ec3c381af030e1ba437584d909fa0a740c78e09030a1fa43c8883b080e39923f5c7e905bb21cc41d41878f061e1c65a92731946152c3c48cb3094e06bc3c2868508a21a1c0fd9159196e0fc41f5927518c60b740c782e10536025474c86d1195a13fc0578a3114f6383473681870fd648142034a7b8f0a1e0c3c38cb5066a05d43c48687031e45643318cb30ef20fc43108a7b003a039c3e18797115a1ae41338c1124c149d63c18787196a1e1493a8cb6a4e7190c3c187890f0a1a1493b91590f0e32d465b8ebd0da649cc63152778f0e1e1430a86110dd21024321842ca4eb1b4c74c52738f121e141fa83f10d0e063c936c03503c145663c1878919661e1c65a862d19461e14936868522b210243c28783196e1e1c65a8cad0da23a628acc7830f1232cc3c38cb50c5a328c3159158a4e31e743e4526f827e2a6a936c7830f1232cc3c38cb50c5a328c31586150c2210b43c487850d0a1e0c6598787196a18b465184090dd149ae16c86eaa4d339ec933c40324cb186c41a926391a6220a930c7850f120fd41f5925f84361a1a726ce4d03fe384292ec7890f0a1a1a608c1ef1821496e1b58294a4b3196430d52579c9a3b0c1178e38a4ab056408e517d88ae45f2929c60b07ee0fac26a811d016604fa928c2b70319493e330861aa49b1e243c28684a497191c39b524987520c8c1ec4a7b84fa063c0eb4381a4920e041be8a7aa49329c41c58aaaa48f0f8c301816aa46b17ec91a84eea48b17ec3b688ed10e9490e0bd8393076a0fe2920c275044148fe20485b308e11b363c486cca47b20a41ec51678c36459c0f4523b83ae18840f05239831e078291bc79d11012cbe3cb88c8900b2d641d88b2e8747238c40242b987460ae291ac8772467238c434487d8f3621f42fd523186461bec915c3d90eda209c476c8ef11d90ae61bd832305160f6491582b8a45f238c40c522d857e0f64915c81911c620a2914c55f0e69489e088922590be1f3e46087cea1770d6c85d522386120a6a910c64b0e6d487e4ec86d313ad487613e8397031e086a90dc17d242618441fc52199196206a16ec18f072e0b726dac39704fa0fe207bc17d01ed36ce6d98db507f1485e45187fea42b11048c3d18703d5484e0be80fca4230edc1b9416582f20ee40b2520fa3fa217a906c7d30a3b21cc46d45198a3a14642fd476d8ef61db2905c3d9115e22c4416520989fe13526a9c85f1153230446b486f91de21ba42bc8a911de215a3fcc7f9112b234c44a4ce9910a186a5b1c7890f0a1e0c62d8c570cda30d25b0c6150c16001423c4b5b87ea0fac00582248e8f18541fb83f5011d1ce63c287830e721d043a3874b1aa51d163c4878716c62d6c3168b608e731e143c1873919be1cfc67447398e8a1ce466e5207845a07b221fc7890f0a111421f865308a21a147264d478f121e1c6a347938f26200a902c7931079480e001821aa40319848ffc445230e07b2658c7890f0e18c43198cb09a8f18c43198d46a3fb230442751fb8c9e186a3c6c7fd03121e343f251f989be475a8fbc7930fd547d632d9172a3e7114420351f18f161f8c0c651ef831a47b68d687f8a3d713248f4c40722f621728e7c7890f0a473a8f3c127021e028c3e587b791a61eda8f2c127021d478e3c3878523c6132426c86e91d31478e3c3878510c61e4440a828f053a1bac74c51e18da61b448efc28f238a13228eec87310c5476e8ea861aa3b31b5c8ebc61b0992475644491d3914621828e8c7890f0e1e143c18d570da635628e7c2130d0d473611781e8a397196c1ab9196a39311a434251c789960a448e2c86310e620528e1c1b30315470617791978c36465c14851bf813637228dec7890f0e1854308842f0c9946ee308860b000e002c28a51b9824e028a8dbc0171b3146d61768ddea36713f437451b19112186a8d2c2ab234a46be0c6880d235b234c3f151aba34a46a68cb861aa34f1e1c3c283f107d61bac8ce82daa34b0aac14751a38f961e9646987a4a343194c8c1519fa2ca213a8cec7870f0a1404374519b855a466630d828f232f22248cac8a31025464e8b481eaa323198410281eb10021e44429845b0885463e37d8c58a31b1be469c518b8f0e1e1416686eaa3134604222517d888645f42015187900246164398852a3074604221515d8cb645728c0d16d109d45fe221840722fb212c8bdc8d3106945e6104845b22ef049c0275175840238528b9c61b22ce07b28b8c8c10ff945be6fa8ea70ae63aca8b6c78d22d7221c30d515da2ba45a630d91678ffa45964608886a2c700646eb47ed91aa1fb28b0c22f22bf196c0f6515d845e07b28adc7870f0a1e0c38982930dd5456630a86110859) (ReplayFast.packedGroup 6 0x1e1c3c1877916362c7431684230d72210c46588ac830b0fec19387890f0e1e143c187791156108c42188450f2e1e6445688cd0d7235646ab81850eb21c7a455c7890f060fd41f8862b153618b431988ab17312a6e31587890f0e1e0c1fa83f11aae18c45cd88ab801600140f045a587ea0fc41c5c1d90006077a0c2c051064e05d43c487830ef21ebc415808307b2268c1d4806318ad02a63c487870f0a1e0c3bc86110c1632dc6598cb5030a328c253854b0c5a32bc1c585a5146205d419a80a9178209b433786b9115a1e5c3e188431156039c762842281531e0c1c58caf0f1232cc3c38cb5030a328c31680a90f0a32dc1f883eb15361b4c6318b59194e19b475c9159016e0b828acc7890f0e063c3264ec587f6025428a4b5991561e0c3c38cb50f0a32dc54d86d318c6169451883350f1232cc0c28ca30c5a152c25380a90c2a182c1fa83eb08f208941fd8181031e108c5ac884904e206fc706c79d0fed2a6e3c18787196a1694518833507161e246598185194618b42a584a701521e1465b87790c2a182c762871f0cda23346538799108a22ac706842291571e0c2d28a31030a328c00e80251d92260a2d2c38b1d3216941c58caf01521e0c3c38cb50f0a32dc308860b0da6318c0578b5b0a2916961c58caf0f061e246598787196a02a43c28cb70c22182c1fb83f1178219bc76286d318c602bc28a800501fd0e2e65787830f1232cc3c38cb5030a328c316854b094e02a43c28cb70ef218441fb83f10d9e1bac8ac8bc104da19bc1c586b9115622b43ca879711c223243ad871f0b52169419a8a9b194e28c405a91f0a2b345643c387850f120614375864d01520fd41f5818f044945663c1878919661e1c65a8185194618b40548785196e18543058eb90cda329c23c86cf195e14243c1878919661e1c65a8185194618b46e28785196e02a475c866d194e19bc5e086110c160fdc1fa83f107d6089409f8a9b22b228c48f8cb6101fd45660c087830f1232cc3c38cb5030a328c316854b0ef20cd404b871f18c623340c7879916b21fcc1388029037d32be3c18787196a1e1465b8cad0a1f1b444208e98830b02a43c18787196a1e246598785196e143c653866d030a32b43688cae830b10340c24e9f831e0b820c2c185003a392e3088615085d38361fd8478995f3b14420c7870f0a1ba2287c0a90c2a182c23c87830f0a32dc2878185003a1e1c65a87790c22182c1fb83f107d60fec2048cad0da2151c2d088410c561c7c463879510d213bc04a80ff146202649374841830a007420ec6150c2210d20c2c0a90f061e1c65a878919661e1465b86150c220fd41f881850c5618bc5ac841d1af210dc0f0866f0cda2f04653818f0812318c37886d31afd10763c1878919661e1c65a81850c5e00d45ac418581521e0c3c48cb30f0a32dc30a860b108219b4653850f083a061423c450f8f061e1c65a861107ee0fc419a832f0a1e28c463180ab01fd10763c18787196a32b43c28cb70da210743748d7e883b1e0c3c38cb5195a151c3c28cb70da21de438f88cd0f321fcc3c48cb3108219b4653866f178202a430a860b07ea0fac20e8479044a10a40c08ebd037e1bc40c78b58908302a4749450f86660cd45ac803d14611076138827316b200ec4c1418581521e0c3c48cb30f0a32dc2048ca70cda35e42148eb881531e0c3c38cb50f121e14308860b0d0a061405485470a96153c6568ca314621024285850d015e1baa054c1850f121e1434291590f061e1c65a8cb70c22182c301850f012a02a436786d10da632b4631850b015e02d41fd8469081228c454d8ca302ea16a41c6841d0f2a1f6409781010b1632bc2ba883b8aee3a7a20ec7830f1232cc2538841083902a68ac86630f061e1c65a878919661e1465b87790c2a0fdc1fa80a9153616a41c685f30eb60f3c199833511c22d64518879511561ae425384ab1946260c01e80928153143c04a878922b2198c3c18787196a32cc3bc883b0e3e231c46488cf0f2a1e5c3cd88e1115a1f1c0548a3102ea039c00e8ec91306304613984ab0d7102a63c28783196e1de405480a7195a318c2d08a7b870e1d6a41dc335065e28c40538c628a1f06143c1860b07ee0fac287926f22b2198c3c18787196a1e246598785196e1de430883f707e216a41c6875b0be623841e78333066a1e545ac8a31115603fc35c803d094e328a287c7830f0e32d43c28cb70c22182c36786d10a1e32b22f9c38d0b521c7c3ad85ef918e0ffe47188e0830b1e243c291590cc61e0c3c38cb5196632dc3bc860b07ee0fac0c28b59066609c41ff80950be620ec38f88c711921e543cb88e1115a1ae42f7875b071a49ba41dc3ff012a1e0c3c38cb50c220fdc1f8854b0a9e328c518803301fd17ce1ff8095030a1e243c2868703f61a148ac87830f0e32d465b86110c160fc41f586cf0da21b4c6568c630a2a0b7c170846908120a6c8e7864d069a392c750866123250ffe3c18787196a06145ac833309861e148ac8cb70ef218441fb83f1107632b41ff8a7b0be61c7c3698c63182238347648983004628c405780fe9d9318541fb83f5012538366b08d7709fe46f2608c7830f1232cc1388787196a0ccc8ac86630ef200740df87f10fe61e5c3cc88ad0f8a1ae42fc84a70956039c6518983007228c22f9c7790f0a1e0c65b8787196a)) (q (ReplayFast.packedGroup 6 0xccc20088350f16217426385410be632bc558450f8a1e1ec2689c7890f06344c3168d1c9a271e243c18d131a0d26961fa83f124711ec600487b1134921d68ac8874934b00044d24c918bf6295e3e188cb10f126963c1878714ae185430883f707ea10bc6848093134a00946b847b18f0e1e0c8cf86d7015632423ccc7990f61467e26c80ab0f0e1e143788e98a2b323bc3ef450f89b2143a766c703101f203c762c8d5117d3a7e1ad91969ce7131c8e2828c9bb7376c72c83f107c60c747638e3d85e202a2708c0e901b535e611a924d04da22ac3f58e929a9735c420d8e8c85b30b641364c638c22185421787890f0e1e14326926b0cc91fae3c487850f061fac6318d5896c70fd41f582250fd62d8a6a0c7870f0a0b3c3754d3d8126268a68ec63317310b6616c81e09a2718bc5b84cb5804e35da529ca570df2294a659c7850f061e1c6ad87891ab2185430884371a1618b40128d76995f1e1c3c286eb016a1ba2631c67117f12d8e3c287830c2a0fdc1fa83eb012608944d38b59808a2fe23f5c7890f061faa58ec62d1d1926563c487870c9a1e0c6ab8a551732341c31980291aed1fbe72f91b51c7d1fae336867317ed19961fa83f10cc9107636991be8577101c3f5818a846b0aec11a924d0f061e1468f87891a361e1c30583f707ea0fac20e822517c219bc6bc8001027e2adc02089950f6b00b4017864c8f3b1e743da441d8f060fc400e82bb07ea08d420e8b7b0ccb18840eb441d803a08d492687830f0a347c3c48d1b0c2a18441fb83f507e20fac112809317c2265433780231c22292c0c1804101fe31f40588ab6857708d492683f507d6089411a924d0f061e1c68e87851a3e1e2468d83f507e22f843378eb90c5a18bc677926d16f508d60c087870f0634743c28d1f0f12346c30a86110c160fdc1f582350c5618b43178cef16f60aec4ca866502ee1fbc0c78c7d070e107409f8ab7086a0cbc00e803d1496153c04b80e710330afc91787c0883b1e1c3c18d1d065e1e1468f83870f12346c3178b7b0c5a33bc04a82bf10321e543e0841d003a00f4525854f01cd1076315841c8fdf1e0c3c38d1d0f12346c11a862d19de18bc5bd82bb132a182c1fb83eb17c2010455b8007027d19963c187871a3a1e2468d82350c5e2dec3c28d1f0da62d6215dc61507ee0fd401d8092846b32bc3f787830f0e34743c28d1f046a1b4463142358cca1e243c3861d0f0634745bd83330c9a1fbc31082bb18fa060458e8235059639723f7c6650c421e0c15d8c7d03021e1c68e87890d9e0b646578b7b0c9a187419982358f061e1468f83eb0c160fdc09f8ab7071a16a40b9861107e232cc4ca8235003a008c07f8a4a846b1e243c18d1b095609c43c28d1f0ef20fd41f181bf0fde1fc43ca879711c21ebc41588ad0eb6020c1ec86b700a208d412e8b6299671e243c18d1b04e21e1c68e87790c2a0fdc1fa8093003a00e40df8a4b0fe6153c3cc88cd0e3d32be3c182bb16b3064c63e42bb8f0e1e1414e86eb0f061e1468f87871a3a0cbc1c386d303021de45ac82bb10321e54463871f0a8e318e8dd8d1296b319943c387831a3a1e1468f86d3163b0a241f883e30c42187c71e8ecd06361e3e17780a88ccb49343c187851a3e3ae433287571d79199692687830f12346c3c28d1f1d7219943c3918b1cae1bac374829d09b21e3c75784fd1cda2226932840690c3220c30d478f8c3622243c7881310c20a3c3a184c89623186c8cf844091c71f6447187c095cf1e6445748ab87ea0fac0ca82248eb31e243c38ebd1c2e074c3264185815202fc04a83270f121e1c3c287830ef2182c1fb83eb030a1b3c3ac8b1f16362c7431685f3027e298a3acc1850d9e02ec05480bf0eb2031404a832701c2184430183f707c605a4420826d1156462c14d836b02322c44573853709ad2c4630183e307ee05b420987890f0e1e143c186150c22182c1fa83f107d61c4c311861f0c4e14c412c81d909fa35c401f80650436113c34384711d4a39cc92b8457186922ae1f883eb11560b6a573c7890f0e1e0c3bc86110c16180c286853307f635246a5862d15371c7c21188cd128322c4422426d8f0e1e143754185817602a405f8759012a180c1fb83e3030a2504136816c9283104c04a87890f0e1e143c183f107d62c7c58d8b1d162218b4368809b1afe3af4573864d03a60b82136c09507e20fac13682e111570654001925d1af109b60548095017602fc0628759030a22ac19387870f0609b46a0809b192109b605d809501521e0c3bc86110c0618b44a0826d0d7222b43cb88431192108c38e84eb0de614dc69e49419d7a187c14b8ecd05e23972455c0950f121e0c30583f707d634fc04c813f15891d663c487830c060fdc1f184a70952126c58d89a31a6e01940b641858c22182c28a83270f121e0c30a860307ee0fd41f181850eb205b458d8273011e25023acc6110c1614543c487830c2a0fdc1fa8759163609cc4a0800501251d66308860b0a2a0fec3c487870f0622ac21188450f3223343ac8d5704ce09cc62c806313491d663c487830ef20fc41f5871f04da474464791bb05c109b63c2878304ce09b413882730eb21b4c4d3806318b51d663c183f107d61d64031897b12c23a7c4a847598f060fc41f58c0317523a7c5a1418587f6180c1fb83e30eb206140b647598f12) (q (ReplayFast.packedGroup 6 0xfdc0b48b1b0c22030405f8d4901521334388853281031e5437988c70e3501f63c1878907c6180c01c80bb07ee05a458d810319ca051c0a281730f0a35643c38d570ef218441f883c910d234fc3688547010203ec03e8a55003a001405f8099236a107405486f30de20a4c18e40818f061e1c3c48d570a8e00e405d87851ab20e342d481730ef218541fb83f507e20fac1f180950002024c90d8541134629543ca83350f8220a443b80e707b202042fd48698f061e241f1860301760fdc0b48b1b0f0e1e14308860b10d202b405b800914aa03046a484cd0dd6142a434c7830f120f8c30180bb07ee05a458d86110c160fc407d8a55018235243f5c4cd0b190f2601c80bb0f121e0c308860b07ee0fc40038003001603ec52a80c11a9201f469f84cd0a1901f63c187870f12355c1fb83f1007202ec30880fb14aa0cd430a83f50126268c3c28d59071a05cc3bc854107921e546b0882900fa0f623f0c7890f060024002840b081e341c69f83c90fc114261f583f504361e243c282350d1a1fac726407b8c16180c8d9858c80731e143c187891ab20e342d487871aae1de41f883eb00721e54470807b0a12198c53d875b191e1b3c36882e1016e34fa284c7830f120fac1fa807b044a2fdc30a850907ee01044d18b610125142603d87890f060fd41f58235249a08940238bf680f7000c03d415188ea1fac11a414f8da60cbc15f407b80721e543c287830f1235643c38d570c2a0fdc1fa80931346150469f85090d9e1b4c647807b00822fdc0c7814f1a0e265405787e0829f1e0c3c480390f2a15040a88d3e80f71e243c185411a7e18541fa83f70126268c308860b012a053c03d85148a131e243c180390f2a150469f88e10fb21e146ac838d0b521de43ad86630a1205440a7c7830f120fdc1f88611012a03fc52a8097191e18541fa80931346053c4ca45098f061e2430a83f507ee024c4d187851ab20e342d481730c16180c0978043020208d423c84091a0e1f8428484ff0b1a3adc2ba8d508fc31e0c3c4861507ea0fdc04989a30c220fc407f8d61004a29522a0c7830f1218541fa83f70126268c47088690f0a35641c685a90f0e355c3bc860b0da2151c3ad8663079213bc02183fb08f208d21e4c7890f0618441fb83f1012a026407f8a5482a31e0c3c4861507ea0fdc04989a31c9601ee2048079808608d201cc7830f1205cc3c38d570c2a0fdc1fa87c1118e01e4647803914aa153c19a80e501c6007404a80931346008c5cc807b029f063c0208bf680f71de41fa83f107d60b840f086cf0c561c7a01cc7830f1201e464787870f0a18441fb83f1007203ec8e880af0dd2377201cc8c70f061e1c3c48d570ef218541fb83f5029e35242a0807b1346024c93980e9006e00e45cc864d0666371438e812702a101ee3c187870f12355c0a78d490a8221dc3f087851ab216a40b9877907920f1c19480a9019e2c6c2e685fb00f6055a1e4c7830f1201e4647814f1a9202ac3c187890ef2231c3c38d570a8218441fb83f107d603fc001926f05c21b3c38f414f8f061e2403c8c8f118e20a43c28d59071a05cc3c38d570ef218541fb83f501a2034c58d80a906520eac1ec814f23a203a405780931a7e268c2a3826f04d61c7c5cc8bf70c5626920a7c7830f121f840b987871aae185430883f707ea0fc407f83c91cda268c01b808f24e619340288dc5024e053a736c7890f0609bc0188b9887931e243c18039007a268c1378b9880f320a43f087c10f0a1e0c3c48d59071a05cc3c38d570ef218541fb83f5065e49b452a8e6d0bd215042a3854b1a9234fc68383c901a2034c58d80a907560f640ab8051011e01e44d143c98c220fdc1f880ad01f501e63c487830c220fc41e4826f00f22e640ab803d163603449094e6d8f061e243c38d570f8249b452a832f0f0a356436988c70ef218441fb83f10e3e39b404a926f01fd49ce01b80391a25054643b87e10f0a1e0c3c48d590b5205cc3c38d570ef218541fb83f50df202a40678b1b0b9a17ec0a8805100f6023c4d14e6d8f061e1c3c48d57065e1e146ac86d30ef2231c38f87c124da295414e8e6d04da3722937c0330062344a736c3f507e20fac1f18e6d0002486a736c62b0f061e1c3c48d5707ea0fc40748e6d0c2a18440048436a4db0cbc0b9854f012e038a935cdf10e2e37e23f9c8b10fe546ce3c38785236520ae1ec80e51056397646587c2883b1e143c187891ab21e1c6ab86110c160fc41f5841c9c2f385c6e482a91cb949a641583d8883b14541708d3f083a323a930c7c311961eba902cd3f016a323a8f8c6150c220fd41f881df086a26528e8c7850f061e246ac87871aae1b443698d3f015e323a40ec8ef103946fe3318478a36b0cd438d80e7119e467e43f87c68a1f38ac723822f1d2d0b663c487870c2a1844004842f05b21934003866485b3184430a8009085e0b6428787870f0610046848cfd233e3af436980b718e9467e00486110f06185421784010f0e34241fa83f11cdb344c00381e0996b18c465a4d4b8f121e1c3c18d571a72316434a8e969a3b1e243c284510d0929ee3698a7a85b31e1c3c282d90f63142437442d98f0e1e0c30a8611085e318c20082d91a1110066a58e6485b3318c28783f507e20b643c186110c2a10bc67e850118c635e422886cf0ef2344c5b88e6d1d5e) (ReplayFast.packedGroup 6 0x18bc74647d7894e18b42a58a9a8f631e1c3c2829d0dd51e6e000879a8f431e1c6ad80390c2a18442168b1d1a151e6e3c287830c2a18443cd84351a160024200479b8f0a1e1c3d88c628f2f00e43c287830c2a18441fa83f103c210d45ce8cb51a151e5612380728f171854305925d08f117a63c3878314a5162e1ff88288af3103c23c454185b22b0c556810914c50b6616c8b01020a337a285cdf50d6637c2284c7850f062b1c5618743155913fe27f835b06ba390227fcde506b2379a097c7890f0a08d4346812e8793482c35c42df80721e1c3c18ce70c5e2d9216cc10702062c6215cc3f507d602020c2c35d03d505463c2878318b631443a18c20825f1e0c1fa83eb044204bc493804712c104be021804514f901e601c87830ef226445588a43197e31d40bb8273012e0ae201cc3eb0c160fdc3c1878900722b1409f800100f21e0c3c48039158a0fac30583f7195e04fa03cc7830f1218541fa83f70126268c03c860b07d600e4562813f0c2235fc0978a55004a341c004842e825f1e0c3c48039158a02be1f5860b07ee01ee052813e80f30fac30583f70f061e2401c8ac5027e1e146ac87871aae1b44369920480731e0c3c4861507ee0fd401c8093134601ec03c4081a49a089203dc61500f6182c3f08470807301ec01c80bb0f0a1e0c3c48d59071a16a43c38d570ef2185430583f107c600740408d3f05b202bc52a854f066a04bc16f86cf02a208d491f84751a0e198c0c2875b0be623846898795118e1c6c37981a9063d05463c1878907ea0fac0238bf71a3a054216fc7850f061e246ac85a9071a00740408d3f05b202bc52a87871aae153c19a812f012a184430580050a2905460018224829f116c6f6412f82e61422057c2d900f600e405d87850f061e246ac838d0b5205cc3c38d570ef21854308860b07ee0fd41f883eb01f647440578095191e04bc3ed87dd0f2e1e6c40d88e9029e1d6c0c08663044a054216cc07b007202ec3c487830c2a1844305860307ee0fc41f1810102d22c6c0828d510b160f2452a80fb23a2467427f8e7b1d5611c422b8234810301ec01c80bb0f061e24305860307ee0f8c040810102d22c6c082858f1aa102063c187870f12355c2a387851ab21b4403d803901760e342d481730ef21854308860b07ee0fc42858a5501f6025409787db0fba1e5c3cd886b11d213bc3ad83fb08e2118411a407b807202ec3c287830f1235641c685a90f0e355c30883f707e201ec08082d9003a020469f850b14aa0b7c07d450b8a8e05cc19a80990a13039c471812e85bf000416c408185b201ec3c48783010235442c381010f0a35641c685a902e61de430a86110c160014286850b012a1b3c6bc812f08f21f74331879b11d21d6a16cc7890f0601ec08082df05b234fa16fc7830f0e1e246ab83f507c60fac1f880390176486c52a83350a9e18541fb809313461e146ac838d0b5205cc3bc86110da202642a0812f0f2a1f6c3e088c70f2e039c38f886b004a18ac2778d0707f610da16cc4d90f061e241fa83e307d60fc401c80bb2436295430a83f70126268c03d80811aa2161c16c8d07004a35cc02184c9046a21743f0878b1ada20d420342d98f0e1e14308860b081a143428580b70dd5020601c80bb0f061e24308860307ee0fd41f883eb07c6159c04085e90bd6170c2e385c11a6e2c6c6a4816d00a2019403489a318ae14c429b82650de6135431382d92436187c8f842d9807202ec0b987830f0e1e246ab87790c22182c1fb83f1003a0004002808301f614543d78a550d9e1e5c19a88c90e3502062b3807b024a04842b3807b020200e405d87890f061e14308860b07ee0fd41f883eb05b20dac16f80fb0102295404c8d3f089a1f6423485152316497a16fc56700f60b641b5810108721e143c187891ab20e342d481730c2a182c1fa83eb012a04bc3eb87dd0f421e6c43888e90af2130c16f822117ee001c00484790a111f6630a860b089a1f8423c42df8f0a1e0c3c48d59071a16a43c38d570ef2184430586630eb6113436786d108d2142c69f42d980f6040401c80bb024a1e243c187851ab2180c1fb83f507d60f8c1b7844f089a0b7c040811d02da01a40fa80070002089433182d8810300e405d87890f0618441fb83f101f6020452a42df807202ec3c487830c2a1844305860307ee0fc41f5809501f6295404b8099191e34fc16d82df239e11e427e8533015203142988d488a670fc41f1807d8632189c18e407b807202ec3c487830c060fdc1f18169163601ec6a881050b8e01f452a80bf0152020404b8c8f0f0a1e0c3c48d5907d60f8c3a18ce505260dc2040c7830f0e1e246ab83350a9e1e146ac838d0b5205cc3bc861507ee0fd409787d90f2a1f0443b80e70bf6007403f8d3c80fb1e0c3c483e30c0600e405d83f702d22c6c08287851ab218441f883eb01f647446fb874319ca35041b8407b807202ec3c287830f1235641c685a902e61de430a86110c160fdc1f8807d0102295407d809523a204bc6fb87dd1af21e6c474875b00f646fa040c07d0f061e241f18603007202ec1fb816916361e146ac87871aae182c06080bf1a9202a404087eb1a7d020619a854f071a16a40b987870f0a1de41f883e309b21b4404c8df7025e36c437882cf0fb2020418e441d800203ea1e4c7830f120f8c30180390176)))) (q (q (ReplayFast.packedGroup 6 0xfd41f186af0c4a095a3d8c17301320cc407347a181660e74274479b8f0209c431886b88f2f184c3038399027d1d6613f808e8e3b303c8c78c4888670c2c14d83b901ad10c6218860f08651c661d087648ccb000409c45a1896a16b430c458b8f021ada2a5c17d01a205b22a3c4bd011d146637385b50ec513a60bd813e894707bc920403d81a60cec01e44378aa617742578618885f17ec43a815688530e1c3be82610ce6108e924858b03a510362a283fd083d0cce2a180c101c5074e3be85a10dae1d6a0dec2ab056e3f020a9c50109a903f619a854f0bf6295c071403d8aae03ea01ac3eb07e2182c30883f70f061e140a981d3006a03f428a803d1a8604fc563809d1926000c17040fd800200d201ec03503a6054c6e48003084500d60e981530f0a1e0c3c38d5b07ee1854308860b07ea0fac04989a702ee03f405d803d14b20cd42a7803511961f0c07180950a2a04fc0de403d8c2a18440e9803d086e18ac3c1878507ea0fdc04989a70f0e356c01c87790c160fc407f80ab19260cbc05280ad158e350c2a386d50e3e010c4648d1f119611e445684e8807b1e0c3c2861507ea0fdc04989a703a618441f88d0b0666296407f800700790cce3c287830f0e356c2a580fd017618541fa83f70126269c0bb8335006a009446587c301c903f63c187850c2a0fd41fb8093134e05dc0e987871ab61de430883f101fa296419a854f196618ac01a88cb11921f0c38f83331a1600946b680e7012a128a199c6110c2a074c21740358f061e1430a83f507ee024c4d381d3196618ac01c84ab04e605dc01a80510ef2182c3d788ad010630440118663173a11e468f833303222d8a1e3cebb045e38d2199c7830f0a2d6468f43298c2a182c1fa83eb044211d409741d382a61e143c187871ab60fdc30a86110c160fd41f883eb000a002c004813f01260b8407f8ac7134e324c52c80971b92358436a80251a86103468541cd848e07e20decd4301322b1a0a6cda91b3e1c5c6d640358f061e1430a83f507ee00d404889a70c2206f40a68434837b1e0c3c2861507ea0fdc01a8091134e1e1c6ad80391a1618b40de8d9f00ee35da0dec7830f0a18541fa83f7006a02444d3814d8c421c6201ec6110c2a10bc3c487870f2e199432640358f0a1e0c3c38d5b007200f4316862f1a1600d45ce403d8f0a1e0c3c38d5b029a14640a6871d1d1a10a43ac87830f0a1e6c4d38177003a073443f8329116a20cc3fb88af116223343e387871ab61de40de8b9d007a074c52c854f01ce1c7c04a8422865300e43c287830ef2185430586b90cc60ca473241bd837a066438c41cd8f061e143cd89a7029a3a343ac871d003a1e1c6ad80390ef21fd445986b70d1e0f1c0cc81cd173a0ccc0de479b805e05323acc7850f0600e41fb861507ea12ac04789a68e3b00e43c2878304e209cc5ce803b134d05360a68e8c8947054c3c287830c22182c1fd84eb094505363c18785029a29643c387890c9a073401b89a70e3318741e3c6150c060fd41f183c68847054c3c287830f0e356c308860b07e20fac170851519261b546a1414d8f0a1e0c3c38d5b066a342c2a5801d029a02ec0ba80e50072129c3e488331092108220ec5870a5d05363c287831a1600740a983f70c060f8c0b68b1f083a29642118ebd1b3e05346ec44238f061e1420e8a591a1600743c487870c9a074c38c80010f0a1e0c3c38d5b066a054c01c87790c22182c1f883eb05c2324c21187d71b920fec04d84a28e331e0c3c2841d14b2180c1f183f702da2c7c685801d02a61d646e7814d1b11108e3c287830c060f8c1fb816d163e0adc6d78d87029b0534211441d87ee18441f8841c89d3198c608442382e21e143c187871ab6152c01c862d094e054c3bc86110c16180c19a80c11a9a14dc379871d1192233446788cb116221fc43c88450f8e17ec21180e709d20fec04a84a38a2a350a1e3c49504ba1e143c18d3b0072316c34a87850f0634ec3c48c5b0d5e01646d3426d90fe1eca0a9c3c702a618ac3cd86cf0f0a1e0c3c38d5b00721e243bc83f70c160fac136813f158e128c685864d0a9600c40168a59134e0cd438f88c9119622b460880410cc622ac5fc44a38f0a1e0c1f5879b0c160fdc09f8ac70006054c31586cf0f0e356c01c877907ea00cc0178a59134e0cd42a7871f1192232c4568c110082198c1128bf8878f185430883c7085e0f1c2068840878f1e143c383f102a61e241fa864d0c421bac0c981d682a71e6c1fb860b07d604fc0a987830f0a1e82194c46108f2347a0a9c7830f0a1ec46498ac702e61e6c36787871ab600e43bc83f70c220fc41fd91b30946342c253862d0a96371475787d9003a1f5c21183c706520cd441f8847196e2964477887f01f61f7c46780bb01a6033c38c8d4d163e049c28d81528fb300e43c287830f0e356c31683f70c220fd41f880ff1aee29640148b9d03260782251c7830f0a2b1c30a8611086a1e143c187871ab6128c28cc333066a2e7401e8a5889471e6c3c287830f0e356c01c87d914b2128c3178b9d0076269c0218d1f0812350c04c8dbe89471e143c187871ab61f6452c854f003a46cc0b9879b0d9e00e43bc86110c063714757871f013223244678d43119621fc20488790f8e347c07284a30b4e02ec28c85311a991f663c287830f0e356c01c803d173a) (ReplayFast.packedGroup 6 0xbc41148dd1088e249e0ac812290af249c61747b38b0e1eca03dc159023601ec06c421d8652053c1f583e306e6215c10e8e971bd6189c1ae862b0f121e1c3c287830c2a184474e87670072339c359862d14b23a4a531cc49167218bc6234a59997e249e4938684843b215c31583eb07c60dcc19487890f0e0fd41f88259043a296460e8c1b0c5e0e2c5984a598652143a4d2c62b0f0e1e0c30a86110072339c35b86b30c5a495c65f892788d210b2463c7f70f121e0c665869319a1215e42b86211d19200e4018753104a237242bc8570c3e3a3242bc3f507c60ca412c83eb06e6143c3c18e9d043a30843b4c7671d2d1ade01c80350f121e1434282350cda495a285c3e307e20c6c3c487850f06308460f8c1b180a1cec60c84470d0a304c336850a84530f8c1f8831b0f0612043fe82291c761d9c3fb8cd089031e243c38783182a308460e8c1b180a1bdc3488eca84530f8c1f8831b0f121de43fe822f0452396c17780a9193232543b4849d0d6e215c24043299c8e1894311861d029e249c246844f118e0ca42c3813f023226947154a57a3b6132a52ac3f70c2a0fd406c806d14a700ac04949a58c22180c29787e10b4a3a3474e89a505c60bcc06f8dd6934b0fc41f18671063e004c06c806d005635c2338c7890f0e19c46588c9f0c5e3282194c61d091a1f8431285a50f121e0c3578227134a378c32f8328934b0fac1f183730c3a3a346f5835d0e8a06cc0da8e09000635c2463c48d0c4a188c1f883eb07c60dbc18d8a53115e38ac30e86250c463a341f183f10636265446389a494a71e243c186af044e13fc4d3c65f22e52696312861d0f121e1c64c8c9b0c5e16945a649a39c32000c6c149958fde0bbc1798dd2924f1894471d1b71b1519c63c4878716aa2d5c3168b4e829f053c72341e787ee18441f8829701ae02ac01580fe829f3a0c0a7867103ce3662464c6610f0a1e0c6208c3f0e7a1cec8ff41e787ea0f8c0f3862704b21854301848f108a22768b18e2a911b2e045c1862d16d121263c387831a262e6a38ec2ed232d19c6330814f03ce366438e86211092227474e888d0356069c4648671053523863b3869e91930fac1f1836f115e21c474b82df8ece0b7c463c3591ca922be0ac860b07d6046c06b80a509d1223642486210c22180c42285370df206a43f08e970ece223474646f98f0e1e0c37c489d8c421e1c3c18e9d0fc23a5c3fb87671a7200e458e8cf6911b344c6a548719d76376472b87671c79213e69486931a451c760a781e71b321e1c3c186150c22180c1fa83f107c6096424788450a6e0c7c2878e9d0df31c7437c86f70dea303237cc7830f0e1c7405486f9189521160ac80729083235444e47fd9d9608bc71f41e783ce3a0a3fac62d17211ece308860309ae048c0ac853683cf1ecc0f382270cc2188c3129173069a0d6409f8e548ce30d348b9413f87ee182c1f883eb07c60a6414d831f02b204fa21fc88d0c35079e0f38e8285b31bec3a9413f823602c409f41e78f121e0c357847b0c4a1874330843f05b216940f3924f1116221c43988c110a61ff422081eb0fc23a4c3c487870f0a19cc33887eb9aaa2e5c3198d048fc3185430887df885a1ce6002843483cf079c8c942d98f121e14342868708a207ec16c450b9c723b1c1778e58887f198421f85098e921d0c01a443f8fbe11120f3c2051d71053e0a78e470c16180c2c783eb07c60dcc0f38ded0e720ca61ae917283cf198410e9172829f182c301858f07d60f8c1b98227029e39246f287390aee079c72787f7087e213c46088871c9e496472441e78f121e0c357847b230210fa0a7c22707d60f8c1b987890f0a053c194866103ce1a1422891810fe90ca630586030b1e37b4753835d045e1fdc71788490651079e0a7860b0c06163c1f583e306e618540f3821d0a121fdc24783288a131e243c28ec30fd62f2466c866f19b90ca63c287831992334439d8cce843b0d746f541e78cc2053c1f583f503f608748c987890f0e1e143f084ff06ba08bc8c58df31bc637dc31086270eae49ac2858d54829f089c3c487830d5e1ecc30586030b1e0fac1f183730f0a053c34381fb03ce21c216cc6612429079e3c487850f66089c3c186af029e1a14228847b03ce186c445887310a611041ae8dec829f182c1f583f7027a180c2c783e306e61e243c2861507ea088423a814f05b20794284873b0652338c66286711d491426552804719850ca63c288450e76331216cc60b0c06163c3c282d917921cec5e542d98c2a182c23a86030b1e2104414414f8c2a182c23a83eb07ee04f4301858f07c60dcc3c18329046a142403282d9029d21d632a919290e31ce48c948698f062fac30a84390c1611d43c48bd717d22e94349883e909318543018625091d211621c8577029d21061ae814e907f116c761482997861d245ee414f829e37ca40dcbc90e7a2fd23fac4390c16180c2c78661088611043f587f50fef1a5c34a80388feb1e240a886910e92306a3f5c5771be91f861ae8df48fbf19848c047c988b61f223eec7890f062c3c586869315b11f6e3168d2c8fb315dc3ebc65d23051f2611a87890f0a343c3488bd70cde34423d9c6150c0612443d947c7984a33dc3498cf28f87182c308851507e20fac17087871b823a847568e671c163aac15b84eb0e2e32223d9c7890f06)) (q (ReplayFast.packedGroup 6 0x1e143c18d271a521cec690413f9182227a05bc0b706d604fa05bc7b5049e18a430180b70f060fdc30583f507e20fac2c68e971d3a3a1c6f587670aea04f456181271b7e00240038001158d1ed605b81f9069a0dac3da8e971d3a3a1c6f58a558cae1d9c2ba85328f6b1e243c186af08f612347438deb1d0615d411ac65d231102de11a84d70ace1ed405b834d1d2e3a7441ac6570ece14ca2bcc6150c1615e205bc23509ae1ed4314856709a613643c487850c2a182c1f883eb07c607dc14d8299063e02dc0ca8ad905c21a148d9845108e208a42238a55028237ac6df8e65024e101c086883511a61f2a556c7670ea51ed63c487830c16180c12786af03f212341b5858e846b1e243c286110c0614dc55686291d2e3a7432b8767006a00e43da8227161a07bc34382351d252c3628b87890f0a07dc14d81fb15b20b8c06a86850e06114446288c310e6228c3d588a10d3e11ec026807500d91ed63c4878503ea07e456c836b0d0a11443da84d509b2103c4448e64846b2c343368234961b1e243c386150c160fd41f88b6108f2102c00581d70c991ed630586030b1e111c3da4ad987ea0fac5ad82250322000c8de4ac783ae46f23dac7890f0e01bc3da8ec8955b1e243c1824f0d5e07e423d848d06d63a0c6f5865d0aee462254dc65d0aee1112457c6331a6514ce3a980afa2da235a03dc0790f0e1e0c471807b0c4614cc4578e971caa195c54d871305c62ab40ac80d9015e2ac608d834d232d2ab672a8e9f1bd52a6e74386231d2e195c45787890f0a145c3888a9b02b2269406b80af023604740f785670d0e132c5568e9295373a1c54d8dea94a70fdc30a83f514a52ab68ea91fa953715d452b4a7d8f121e1c6818d4f0c662e52457c7870f06184430188ae8a67187c3c387831c563a3472a8a7d0a6616943f087130ce214b41768dd694fb395474683eb07c60dc46f5835b043914263c487870a1114ce31186150c061c44299822902b2123c52a47458fc606cc0c4421d8f0e16943f0874503ce18c43178cbc80f7087403d4a638e76471a03dc3e307e20c6c74b8e9d1c5601ec72a4a59823201ca10ec3e311c601e41f5861d049e07e410e8370913b227474e421d87c60fc418d85a50fc2269410e86711d1926961fb861507ea056406b8a5300d5213e3c48783109e30e24cac1ff03d522be29985310e2521c620e830d035221c444ece870a3e375a438c8490a1e1a4c0a7c789029d10763c387850c22182c1fa83f107d60a5c0d6819308391fbe18680de8fd70fdc30183f507e20f8c039806f02d20c3414b81ad032600b491d43298c4a3a5a10ec9951ba21fbc1788e1c80f301e472341e790921e243c381e70e7a1d1467086331975079e3c487870f0a1faa0a8c7890f0a066c3498b970e762e5203cc32903ce1884313807903521f84438414f971e351c67f407983ce189c310821d00f20ca40a78d990fc205440d388719d2e3a3435bc6b710931e1c3c180391a2621243188d0890af1d4c6a984ca82a30a5c31387870f0a1844305860307ea0fc41f58151035a14dc0c98229083b48ec00080050a1a1ba417041e78652087403c814f03ce238c20e83111139143e3c4878714c5107630f87e10b4a0fd41f182590f121e1c3c186110c061c4c0a885310b0e143c3c78e8d0f66107462947b38c5e18c4616478f8f0a1e0c5a18b410e762cea284cc53167a10763198c2a83cf0fd41f1832904b208740a783f70c2a184430183f103ce0c7c6cc815900d60b7c2978a5301b10b7e2c3925283cf0fd41f1832904b2087403c814f0c22180c0f381510a6e143c3fe42298b0e135a0f3c6150c22180c6d38d8b1b5a125411786f9083a113a0a8c15903ce01aa03dc7670f1d01e61f583e306de0874194814f0f060fc4114862700f206ac18e807b1b4e36b46c785090ece0d64610407b8c22180c3d9852f00f501e60a78329043a0fac1f1836f0452189c31086110c063a5c03c81510f6614bc1e3850b10ae069c16f8e9c90af1844301852f0ffb1be474e415187ea0f8c12d81511b5901e60a78329043a0fac1f1836f04523a5c31386210c22180c11385090f6606b429783c70a1601e435bc7671d3901e631386210f121e141fb86150c22182c1fa83f107d600e405486b31bb61a143438469085a086c90e8181000e071407d84e90126100403c450b90e23afa284c6150c0612546c78359118d0f1e0ac80de84530fac1f1836f043a0ca43c487830c2a180c1fa82591d2e08a41e387110a6601ec6c584951b1e08bc1ac8c2118361a4460a407b87ee182c1f5807a878f053c194821d07d60f8c1b783f504b23a5c114861f078e1e243c3850b0a12307460d862f0b4a2cc2284c7890f0a14241ac86b70e7a315462786910d6630fc72c84470d091ade3c487870f0a1e0c30a861100723164359862d10ae3962285c7830f0e08a4389814f065208741f583e306de0fd412c8e970c3e0f1c3c487850c22180c1178d8b1c3a0d644d2869319c61cec66c8587115e14c21e3c7870f0a1e0c72b83c706b2308460f8c1d0e7630642c38eaf23c2478a114c14f065208741f583e306de0fd412c8e9707e218a418d862b0452054472f83590a1612020a8c6110c061d9c37c841d02a108a61f183f106360fd4194825907d60dbc10e814f08721ff411787671b16387435b80a906b2) (q (ReplayFast.packedGroup 6 0x2a472382330652143a054cea7107e08da01cc7870f0a0fc41f5850b029a06a414b819307ea18840f0800105c21ba426c800500620a7414d85790c06185401a8051092a069c31381af07ee184430581f506d60ae4923845108e2035c11b85370072053c1fb8051248e1f740548df90286377a2d2cb0f00aa26622bcc50b07ea0fc430e8625071502a63c387830af2463405445798dea1bec655450f9d5a2324728450b829a1884746814d0c4e3a740a686250a161da4424450b829a142631087e0883b1c5c380440b8b0e113a194cc0b0f0e1e0c62086f718790b7e45188c283cf228c46c4151815a0362048c03500a2184430183f507c6053431086250c4e14bc048825b1d1a391c74b82331d3a1be40d487e105bd053e3fb87fc80770fc41f582db0f121e1c3c28d331a6a320c3698e168073180c30a803500a2189424a844b0c4200ec0d38e8d081600e201dc03500a200ec3a38509161601544cb40918c06185401a8051029a189424a8621012207e40d38e8d1d2e1f840f388490d220ca2048c14f0c22180c0a686270a5e185401a80510c4a125431087890f0a182c1f583e306e20244746889d0fc23a5c0a881ab034e07bc06f867110921a1c08c86fb1d26113c23a80790f923ab20a8c6210f121e1c0fa81510352212416f87f70d261f1c457841c82a30fd41f881ad01b6064401881e08123053c1f583e306e21844301814d0c4e14bc30a803500a2189424a86210f121e140a881ab034e07bc343809100f2112c227811901be102c01c850a88171854308840b085902463c387831a52349465480910dee3b1a0a8c14f07d60f8c1b8834d0c22180c0a686270a5e185401a80510c4a1254310815100f2113c3a381190076142602c8061127105463c387850f0634a46928d27109e3b2c72d8eb30dee298a0a7c14d029e07e40d5829a829f180c0a686270c2a00d40288625092a18843c487850c160dac2c6844f00f2053c28481ef0d0e2b647468e9302a22c32284c7850f06310461f873b1875053e301860b0b1a184429787890f0e1e0c0a781511a5a34ac69886f50d263b2a16fc78705bd10763c4878711190ca60f387870f0a15e439e8b5d0c5e3332048c7890f0a348c693866f17c900ee02887890f0e1e0c1fb861507ea30e46238c4b18922b6c34880571d7625b4287862d012200ec614407980f23a5a17ad169240d0b7e28487b3167e18b4599422986d60a6a0a7c7850f06182c3018d291a4e1ed439e858d06d6331a0a6c035002e38aa01cc7870072169203dc20103d501e623e8e8280731e1c0a78d470fe900d603d86270c4a01e430a860307e20fac1f1814d0072091c0fa81f906e200d4114831d02b2211416f848e8453189c31286110c0606b44d281910a6e08a45634035829a0fac1f1807900f600e412381f906e2189c308860307e214bc01a831d02b20364529806a806b01ec0a6803900f2091c0fa862103f20fac1f183710652189c30886030a5e07ec0cc81e307ea0fc40d683c70322078400e803100020b6c32b80351cbe372c4d1821d85521e4201ac0350df100e60a6807b0c4e189431080790f121e1c3c28d8f1b4e367c6d686570ece00e43598da30d0e473c0fd8d890f220a7415586eb1b5100d63b380a9006a0bc46eb414d80f6189c312862100f21e243c38785043a369c6cf8dad0cae1d9c01c86b31b461a1c8e781fb1b121e4430d829d110a1bac14b88d5029a0b8c45f86fe843b087403d86270c4a01e43c387850c2a184430183f507d6091c0fa81f906d61fac24782f5088e493420e830d052614dc37584d3237608922d2c14f1a0218bc5b6441d91560a5a17ac61500f618943018079048e07e41b587eb091e08740fa81fb0c4e184430584d709aa113429b84d9081e11441868479052e06b48e7829d035e08dc32b87911c11099e30d92630fc508de70a82bb1ced08766cc807b0c4e18943108079048e10743f081a9043a3afc35b8eca843b189c30886030a5e18943108e9710e23a3201ac7830ef200d401c80a90bd2099c1d48175064e08dc40588b1105a20841ec82f5070e0314646415182a220ec6f741518aea15c46f640b78c9e46c203dc0790f0a1854301807b11c602dc311861f02a20dac0fc85a50fc23a5c7468849043a079c39e86910af2123c0348883024515e65c2863119e9054603c807b11c602dc30f86230f0e1e141fb860307c61d142d287e11d2e38ac74687db02a2159c441834d0f1e14b426681690dd215e23c7c7870f060fdc30183e30e261e3c188816891071f842d28e8d109238ac3c48785043a079c39e86910d663a4c34291cf088e38240d98b848f1f159c3118e97069a456c2bccb1b1d32220c74941518c3e3a343118e970fc21e243c284d709aa1134388829b02a21e3c0f786870af11e3e3c3878e8fb721246f58e970f0e185430586030b1e123c741857714fa1a443ed8cf096371e243c286850d0e111c0f780729107195c3ab91fb0ea222a44434151909205443384745816e187c31187890f0a182c301858d1d2e38ac7468e871bd6195c2ba85a50fc229f43598e930c361a1c8e7888303f638244698744961b1acc6954ad98f121e148b78ec31a5e34ac3378be68f1f1e3c3d98508958f1e243c283f70c2a182c30183f507d6123c0378093044a001423886848f8f1e243c187c68f6b) (ReplayFast.packedGroup 6 0x1d8433c48578ece215a5fbc51f14ad2fd6119917297d7161c2264be9a2f6101a5f2c73b16011d1e3a38ce88fb70bc43ed49a1808a268237ec7670df9221e443867a97971d144304b9d856e062a5cdc1ff24a12e66171829d052d2e5e171829a846f08dc0974b95816613a25c8c6570c352e3e0fd81889007200c0f64b8583ce1ffa5c1c4df10752c4622b8b108f1b1e340f54b81832a0a621ffc3ff0e612d96932840496c70d648cb4b618ae2132a5aec6ff16b70b7c8d84b59a3520a325abc4470b112d561b581f8969b33a43a38638968308bc8b3409183fe024259fc33d0c290f3e0bb87350e661e6472e8083079e039a59ec39302792cee2d5858e96630f040b54b1f8d66221c33c46378e2e18da58ec073163701b4587c27901252c360098b0b80323bda56dc0071f812b6619b831c87eb0d5c1fa4ac782ba09440394a7d8f12215253dc0d714c7155c07f4a598a3e131a529c4d90ace13524d2c0590105268e102919293330b2c14c499785e20a424b6c16900e523c60098f3691df0e5c13a83f891c7189485648d980263c7246bc4df0dbd1b6e38b86da91ab12dc36648d389be3eda465c2810d8d23260098f2e918f035c2ab852e91872cbc38f48c180263bea3e1c41b0f8522fe16682969173003c78748b780223fca3f5c51f0fd50136102804c91630c6c06b48af89fa1352455c56709ad228e16e8406913f0bc43f1489d867a184244bc625226d22460f583f187e20a3a445c5670c360b74445488f888622362b3888b89aa13642034887912a2182442c4fd09a5220e0078f56910312dc363487f89621b1a43dc44510f3483c264487787be0fb418e487389c6131a423c2f1108d21c63c4883c90d700144244869800a3cd2431c1b10311216611981e88d2b110434a867887eb0bbc1fa48538ace249a3e4c7c91189213e00b8f569093004c781484785560a32421c201031920fe38b86dc90771f2430d47eb85e21faa419c15900d520c622a8573230520be2de83a109d120b61a681ea904f1b74412c745101920861df816c80ef01dc026481f84021fda40bc29d0dd9204e00291109017147c7f8480988aa138420347fd9c0212023fbc1b903111fd60f587bd831a0d343de47f1a3ba1fa23f1c2a90fc51fae27182ad1ce51f8e8d7828c8fc30d343eec30d05351f6e6748ec50e011f5626f84c68fa721f447847d1840a116c33d47c9a3ba131a3e3c45b08811f0e22a84028f7b0a7414c47bb8ae6132a3dcc6b50f6b2b9c39a47b3875a48c207ec17501f917ce3be85f28f6315243d8440d89421032199c17506651eb63bf8a7a8f0f1e1c92547ab867e36d23d3c78724411c7e3bf871e8e371dfc38d46b98f021ae2073c17501cd038e0ba80e281cb05d4072475b8efa1d6a35ac7810d691e8e43f88588f3f21fc423479b904a205a3c7c8250fa91e2e41287bc8f1320943d6478590e61f4a3c1c8730f751de643987aa8e3322c438c47779162202a3bac8b110111dce465886a8ee3232c421476f9196207a00dc8ef00351da645188b88ecb228c3e8476391461ee23b0c8c1112d1d6646087a68e8f2354448474591a622da39bc8d3111d186e445861a8bf722042fd473590f617ea399c8790bf51cc643b85fa87b320bc1ec472f905a0f6200dc79f00351c663d1801a82ab05c40aa408382ee020a0abc17102ad1be6253879a8a9717842a5466582f6199228cc7850a311bde3c392288deb1e1438c454782fe1d62251c17f0a8d0e1e1c884a283a70e1c0e946cb8f023042049c17f012502360bf808c827705ec09d408f82fe023a09cc17b027104de0bd8136827b05ec09e416d82f205b20b4c17902d11b263c486ca8d8f1e2436446c58f121b1a35bc7890d891a4e330844281ff05f407f40f982fa03e207dc17d01f519c63c387368cdf1e0c3bb46158f0e1cd2308c7870e65182e3c387308c071e1c397416782f2059a0b5c17902d517a63c187748af31e0c3b9451d8f061dc2287c7830edd142e3c287648a131e143b144ff8f0a1d8201ec17d0079125e46587f089270a441f881ea89030f642fd92371061100641383d887ef0f64419883087eb0a440f683f1a42e204a1f5c15900d90f8e0f4819d03110b6630d91971116221c43988c110c6235c16c84ca865315c422282b9a41e132a11bc61b22ca227a0a7c4970c02124a0a6c455234104be32b88e08153145c52b409184ce0622040ca59089d01e63a9851d10a500ee0f0802d00d500e61238844806b142c048803500a21e243c286150c16180c0a686210c4a069c24a80a90816142403c8039038a06440058687080211c43e38ceb107e3a9a01cc6030c2a00d4028814d0c4a125428581a9034e0244054840b00f2189c0408039029e0ca43a386210f121e1430583f507e20fac8d381e1000a000423887c30076086c2748685025e1a4c761886922ea393a0a7ce511d9608cc28740a987d60f8c01c808106de180c30a803500a2053431284950a1606a40d3862709fe12044638e968103180c30a803500a2053431284950a16069c31080910c160fd41f883eb03ea07e4054840b032207840028471010102a601c83eb07c60dc201cc50b035e00d402887890f0e1e1430a860307ea0fc41f58579029a188431381a70352125414b829d03260784002800105c21ba426c803904361a1c3c5844b00f2))))) (q (q (q (ReplayFast.packedGroup 6 0x2aa605d8199063d015e30283e100ae274e2bc86230bd123ce0bf8179126209cc57d48cb82f205ec57e81051551206e0bc817b15551f4e0bf8179126212ac24f8afb0d4e2bca355c17902f605f44d981051395038e09380e28c972afc0818b148b1705e40bd817d13a6040c4dd40578c1a0fa4285817f02f205ec30b83f302fa15043bd8e1715fe2be44c38cdd154a28e42e985a91c32162c135827304de099440d8cd916be306446586cd0c8e19243558cdb197233242a780250952015c09383ce8b1705ec552860d07d2142c66e85a9071a05e457c85d3076605f451c817f130e1dec0b7861707e6162c1fb88f311a21db4379864b19b21b3431587d319b6191465c84a90a9a12023e9c60d07d2142c66e817d1472153c38f87571d21192e0b783f7116a05f451c817f130e184c1f784ab1a921204315854f0c2a336a2c5c17915f2174c1d9817d147205fc4c3877b0c260fbc0b78331064e0cd41968b5f192e336c6358e1d19b212ac2c586151bda1bcc3868cd30eda335c29e87d28b1718ac325858b197222cc2a6887c9c3b185c1f986470d9938660bc817b0a8218341f4850b1c2e2bfc3b3868f0c2e0fcc3638cd91d221acc745861f1d35385e0bc817b0e921cf45604aff82f205ec39d8aab95562bfa1fac22f07e9385619b831e9c1719641ad857715361d9c03c4e099c123e9427090769c13137c2718f9a9bf30d8414c4df786be0a626fac1ff031137ce0b98177009135d62ae80fe9acb37cc6ba81b31ac937ce0d881b91c6537c608a85b1027937be30e866e9bdb0d0c37286709bd709fc04945078a06141c1fc4de788d2113203dc65500f5379612781f88cd319a436f4de3872e0b6a6efc39f04ea086a6eecd4f0aea489a6edc44d095a113a2a5c509072a0b1c14c40d18a96155c06883dd01f537661f383df02320dca6ebc6a31ba712c4364499986d626626e8c36b03ed373e2f385789b97196c30d4dc9859a1bba6e2c24b047a0dda6e0c6e906861bba6dfc299066e0a6a6dac2a91b6306346d7c28f1b5b07ec6d4c34d03ed323e2568c3f09ae323c26a4da789c213226d1c64f10c1367e27a852509a1354e2648d530ea1366662985d70899363e858864f2165362e10481889b13089c09748578a3e215a6c3c64f163d360e28f91c690af195c42b4d7f8cae46c26bcc17f02f201b26b9cd731d0910b6309817f0c2e05f401f8005085935de3ab84eb056e1b7a6b9c5871bd135c68d7828e9adb0aa48cc4d6185520a3a6adc757110d35663498661230d355e72e926882ab174c1d981549aab0a4c16d40678966019a449c41b0e2e101444986389a9f15d42654d4d82b2249c6a5c11b044716c4274421f843e0f9c1114d4984e612ac2c54539a4c2020a29ac5390bfe14d26a3c4a50b3e1cca6a1c33904ee06940ef48b9802e22e26a0cd43053605960b283b902d614ac6a04d43877e32f40b58d418bb6135a69fc5750991085e10c821706ed14661cd851891270b744494d3d891a112a69dc5550c0534e62eb84949a6f12c435b4d35a1ee11f48774d33878a179c0b54d318b5e142a697c4b3012534b628586ee9a5707dc0fc8211041a09141bb4d298962326c0fa820d04261b32693c6230c3e30f2690c5b91a41019e13c8067011d349613d86869a4717f423c43c387860eec0fc4cb3877a32ca690cc510a16347e1ca81f69a3b0eec2bc4ccd8baa3332689c6b30cf1344622b84029a1f084c3454d0b8bc22cc2684c7570dbd21ee2b8887a9a0f15c42644d0583ee07d41db827706ed340e2dd84e89a0316dc2744cff899230e441f4cf58f12226a679c41b080533c62a8853699d717840b54ce78f1e2152672c44b0d0e11943644ce389761b22670c3ad090111de10881f688e711dc304847299bf155433841cb839606b2668c1f9072207d2667c24903e933362a985a0999711f42224cc785be2282662c5ad08e132fe0fc8cbb03e932f61df80d50bc205b203ac47b00ea01ba65dc27d07220dda65bc5770ea532d60d68cb3876a07e2608c17902fa3042658c24700d532be003850c99570dbc08d4ca98d0e1a241cd8ca18b72142264fcc9b09621b24247814f050e17940354c9b89621aac13d86c899331a2c64ac687192712dc3644c8f8aa232362ee83f896c7197c5b14c898772176c08c81689907024c631c27903e92276385889c98b7155430a47a78a5a134a38dc3470f4d1b4e06780fa865f0cbc369871a98b307e40fa839118af09fc1124c558caa07a2629c469089531461cf86830a15313e2b1834901fd312e14380929893158c2ab8712988f158c07d4c41800213a2532c9e1169202645324c3f8b5a16cc26a48ef8d761a2201ac03511dd168601a85a0886f00d421b47ab806a1eaa30cc03524850fe601a861886ef00d41fc437586ea0f6c1bb4c3d8d921adc13d8c21841e07d2560cac1162d307e10487909557041455549a786b2269a60ccc1f18421cec60c48bb85ba22ea61dc6df099230e68ee88ba985b1fc42644c2b815e1d42614c359233130760fd81f495ab138c8eb4ab5956a2c1c0818cc294b7296c56a81071599306e28f883a919b2b9c46642ed85da0a3260ac201031246b432a8860958333740818ac0982715dc8c14c11861a035a607d1ad03152d6e26f84048dfb2d6c37e4c0da32a0a32605c4e111113016318818897f3) (ReplayFast.packedGroup 6 0x198c302816f07c21c3c45a85fb0b862bcc1c68afb02121a9c0a5438d8c5e1b2a083c17902fe24c430b83f3020e23cc1328ad7028e18f435486c8820f038c0bc817b023e041c0954147823e038c0bc817b025715041f4860d0a122bfa083c0e302f205ec52e859d02fe24c403f811f0d560cd42a7877f00ae198c0b78107025618ac31e873115f504ae0bc817b14ba05fc498861302de185c1f9814715f61b243e985fb24e21c3c60c812a828f198c30283ef02de0fcc1f084ab0f7217ec347870f0cde007431381de820f05e408f80e30d5601fc02b86630c0a0f842f585c30b822bcc57b810702122bec1c6817902f629740bf8931066a153c30986170d1e1ad445988b519ae1c3c095caab15dd042630b83f30d4e1b22083c1790bd6198c31581070d7218f457d410782f205ec52e817f12621aac19a88b319ae190c577407f81c6047c084810502f2041c57e817b0256356c03f8aff0a8104ae08f80e30212041c0bc810515fa184c1f781468213038c08f810909da04ac1f786130c3e19c21bfc8b30f3e1082084c17902f6232c0848a608257038c30983ef09da1842071c0e3025621b41bf41498286052464880e4857b153c19a882a825705ec0bf80e3124605e452f805306fe04ac0bd80e3154a047c0bc8a5f074a05f44dd817f124605bc1f4860d06a214246ad85410ef6174c15e864b066a100439791590f32055c008808286ff18141f0817902f6047c56080e3154a1cf44e98540825705ec0718aa502f205fc491811f00ae1294255849f156a2af455c867d1582047c302817902f60f8439e81298a82040e35385e881c7047c071837f02060d54094410382fe05e408f80e3020624ec02b87810efa2af458b867d02550dfe0bf8179023e038c081893b04e62af402b817b04d6296c340812b80862c1a094c179023e038c081858b02f604a41938335065a2bb43258ae50e0e150470b83e90c1a1b8c284412982de038c1bf81290e5e2b9c0bf8179023e040c49d80570cc618140bd83e10082010c52d8ab50d061a045608abd0d6a2c5434785e8825305fc0bc811f01c6040c49d805702f612942558ab5157a1a0407ec04114b5038e08f805702fe05e40b7817b07e605f457c8a39130e04a407e86e50756192c3bf854f1ab615041d980e319b20f24315812b1bae3322095c16f023e05e457c817f130e05f451c83ab0c961dfc2a786e5025205ec02b8d5b0a820ecc0718cd90ba603f4331849f025609ac5e4867f158216a443e88e90eb50f263bf86630be61c7c66e88d10cfe0fdc1358bc887571b9407e812902fe261c0be8a39023e015c331861307de05bc1d585ed1aba19c431583c919b21e1c3228b5f007e008c6be45ed823e0eac37280fd025205fc4c3817d147205e457c80570cc605bc0bd8d5b0a821dec38d8cd904e6038c1fb85ed0a9223ac669875b0dc2337238dc17902f6047c6ad8c970a811b9607e812902fe261c0be8a3902f22be408f80570cc605bc0bd83d3064e0cd41968a970c9631ac38385410ba61c6c37186e51582334c2d485490eb623a4020804310fa2f2455a84ab0d02336238dc17d14720cd43258327152e184c44e40fd82fe261c07e8041179103f6367817f130e015c07e82730e3503f65488ac102fe261c02b80fd0e3733643408a7881fb16a43be812902fe261c0be8a3902f22be408f80570cc6184c1f7816f02f603f4255864b0ce20eac31586cb116a2b9c1fb8d7b064e2d7c54b871b0e0e32e42a0854d0ba61cd2548c17f130e015c3418a798086330a094c129023d0ffe3ad84a507fd0f2613984ab079121b60bd817f12462a9408f805704d609cc53c867f15791ed633e8afe8e6312ac3da86ca80ff05e40bd811f152213b40828ae90a8217143bd817f1262167435586cf02de1b843718af515be152404c832d00fd13b608f8a910d561b3c0bf817902de05ec48e8a5d15d2171c2a0877b15fe1b843718aa3150e165c2a4832d013601fe2ba84ed10da48cc938873100fe039a548c11f02f205ec57487490a810af60bc817b023e2ba42a08a5f074a162c367816f06a2385c1ad86e10dc62aec548832d013648f491782bc957b05e40bd8abd02062c4a64bcc9719b535ee198812907ed336e30983ef0c2a05fc4c3817d1472015c35d86470c8a2d7c01f80231b021d9c6bd4c978c2e0fcc39086230d912ba630283e10e0a15e2325c11f0c96336a560c11f02f205ec560464b82f205ec3254a97823e05e40bd8c9715d2041454b4e3390c21d1436f4e2f83fe1e42715c6270c4a19ba5a0c65b1681387611382378cae08da70cc48d089d1ad613986b48f7309cc25587b88e071d9c381411f82f205ec08f8de89bdf11442264abf86622afa6adc60507c2274a6abc29d0ddd3526420869a85730ae42214be58ae2460a58cc6511ab5015e0bc817b023e015c6f44b15962a1d0c39e8b18962b2f9457c48cf844e01aa387d27116290e36387866e8297187c33741478ce2187c3084145919e1c7a071c0e3095609cc095c12b0901038e13980e281fb09cc2a78335071a03f4071c14b028e0f648cf80e281fb0e342d484ab04e6153c19a8481028a049c07e43ab82f22be40bd83b3075615043838c9699af467c2a68c188e0f184c30283ef07c21c1c6f786149833009458ac12701cd2afe011826f1aae039a555c01d0869)) (q (ReplayFast.packedGroup 6 0xe4c661c39d03ed02be32880af0fc932e66f2824f091a020265ac4e109be3f8a64bc1ff1ae122d670688b499230aac1548fbc991f08248484c8d82221e1440a49d3855a274a641c65503d531ae8fb8c5091e713ac15b88f298ab0b746e54c518552062a625c6511d3d18e638a8638900747dc4014c478caa08041ab9192987330e4863865b224501ee154807a90870aa44214c398c9e19548644c1986b63772606c35703d5199e26f82ab0ccd301683681b520b12fe60d98b9c979300647ac4adf8c3645ac43082dd0ec246b456f840296bf004476b4b17818e471a58ac2f11d992c4e1ad865123551fc63f88b9c960f00447c34aff95ee402257ec653087d2bee8fb8b9c95f317f4304848e95ef00447974af597f220da579c4eb11112bc613c837695df004479c4aed9fb22ba641a8fdc95cf194432b914495cb15d432b91d695c72b8c8a2865b21a52b8e327865521a92b7e602867895af137c2708fda914711444514ac9878205a2560c5510a192afe22888888dbb22ec36e4abd997a046a55dc39703ed2ae6227844b0baa16b42c64ab5a4ca0e32555c65f10c114562a88514954f1d5c3288e328cd30d34334818c9543112c2eb858c953f06bc0c54a978c121252548c397071e07da3f2c7570ea119ae0c6867b0ec21f92334c1fb03ed199e33586670cd12a1e8e284c69503196c21f4a7986ae1e6c066829094e3183c29b4a67804625ca530c11714bd1aae1da83768d2b1a543554a5f872604ea52ec3950a11296e1788b58947306e444949d386ae0a3a4c3c44f1bb63232491c5fd0bfe145248ec33b01f523ce328866a91d3289c0608ae29197134c46584d691af0f040b648d18c9e186a465c5ab0a2922ce0c5889d981a1f9a436c5dd09ad20c68d6917b0e8a062c20286330db9209641286de903745ec1c648098ae6110a401c79b1b691f4e18782968fa3194c93288088f830c3414b47b986ba45823dac34d053116ce2d585b308991ece0098eda8f43156c30147878cc211123c0c0131dad1cc629284d28e37323c227470f8ca620c2176c2ab05d9144e1b582988a23144c303851088ab11544444669880e20f441c91f70ed219a40c6466ba36210fc444876923ee1b7c339818c8ccf19ac333818d11ae1da43f347078ae219748eb407b86b208048f7807a8dfb0d3411381f88deb159c16e91f308991b9e1ad8575238d1b9615586ca8da730e436e46cb86b615d48ef46b580323d4a355cf4909d63df2353c44b089e11442b391ea8d2b137c2708f4c8ce3475c325c8890c93159c6f7464383663dba308c6530d2917ce32b86fc8bdb1dec3d945eb8f021cc215ec1750579171e0bb8abe8b87197c40143358b660cd2071c32501c516a60bb8d468b3b194c3e8459388d236622c8c245196907766f58c8282531b8c09441db83ba0fb40ed458b86761b4a2a7c20518a915061b5812280af0eec02b44ed873a340a255c55b1bd9127e1e28dce881312fc62543ff8692311a1e5c5b918a10f262db87a0875716f437a43a58426065c00181f51a860a5a1c6c41b08090e06259808e866b1434307847885ab0e7c137c5b50a15052e16a819682930d7c6e241478b2617f42c8412b86220a5a094c39b0686047e28486070ce104262d78508820f05d4196923c820b0a1431e8dd681fb0fb41f38d5481c70ec42a180c50df6066c07282fb103a1efa02bc5d90bd1007e0bc817b023e007c6ad8540803f038c3a480e302f2047c00f810502fe24c402180e3023e007c082817915e205e40bd811f00ae038c00f81051ab615040bf893115fe1a0c07e407f81ce13bc91987c0803f047c07186ab02fe05ec48e801f02f205ec08f8057020e356c2a080e314ba171c0bf891d0d9e01fc35583350a9e1dfc331816f021204a4553812b079609ac53886810cfe2a7c1ff881a825705ec0b786ab02fe24740bc8a5d0b8e04a45538147094a1ed454f412984e612ac0a3410982f205ec52e811f00ae041c6ad85410766038c0bf891d0d5601fc3bf816f0b3616642cb826f10362a7c5518aa70d061b9c1398a71150e0e0c05e82bc820f038c08f8107020a1aac0a48057023e038c0948107020a05ec2cc8a9f0b2e2a8c0bf891d02122a9c03f86ab0cc6014c095414982f605fc00f891c825705fc0bd891d095609cc19a854f0c26183404187af04da397445980e70d960254316851508122a72094c17f02f6038c08f8107020a24740848aa7095609cc2e3807f0d560cd42a7877f02de17ec3ce801f0292020a084c17f02f6038c08f8107020a24742e3807f0d560cd42a7877f00ae18140bc816f07c209bc0948a67021217ec43e927111d2052c538826b02562a7c33e881b07021cec2408541075e17a43548a80829709bc0bf817b123a1aac19a854f0cc60fbc1f483f30cfe206c3d68a87031e0b8404a80e7003a00940f08649153904ae0bf817b008a2472084c0e3023e041c082817b0252299c0bf891d02f2127c2548aa1153a1924084812a8253015c08f80e3020a09bc0bf817b123a171c03f86ab066a153c3bf860502f205bc1f0814b094a127c54f8aa10cfa206c39d812884df05ec2cd8599103619f454f414b804609bc0a3c1490bf61e740414107828e05e40838ac900fe038c08f80570c0a0f840a587d30bd1052e355817902fe24c4011817b14ba167419a854f0efe) (q (ReplayFast.packedGroup 6 0x189c3e484c71c7a46ec37247c9898e38f45e486e5069a15cc2638de500322a7c380c45723051b962b986e502221f3c408885f052203343dd46e581922c5a341c0131e59131e00a84c70dca4974341870106ae496474c4701802248ba372c4c724ba1b949108247039a334471c81f48d0742140018aee898f46a492e84c714f24362263cae50dca497426391e907f6091c0e681f5069a1f2428f82f11d32360c26c85670e0211346ed86831d151f26372824703ea07ec92e87c9247e3f740008aee8f9347dc3cd87f71b6a3ce40008fdc898f497437291af150e131c3f587c92112472c8fd47c9a35e07341a68cb524161f2474c9083000e2b5a905c7eb15dd38e608082891c720dc40c88590996b450c65a8e98898f1b9492e8199098e36c4924920aa3971f245774a879eee3dbc3e48f74898f497437291af150e131c844d14f05e2472a543d143150e450265ac4df196a001c844525f8cb62a043c98c0ca4bb189c372525989c2495e0089253a4a63e740018ee6a4a7001c0008f02a45f3c640019062a3f746bc83e800323f548867ab801100063b5a572c01500223b5c0008ae51e8d1b9600c86e5235e42dc00a8f59244218a46f2848d069a113c2b38d828dcb1b9400c91bda0ba00440018f0e983300047874ae589c20aa491791b894f32b9453c865f087d2b9660c86e68dcb1b943118019216615d41ad8657237a2b92927c57522620d6c6c1524d842607da6d8c4df1b6146be31091aea39718948e551afa35e46a628f91a8a3770d5c70651af8c3e46ea71cc0bb235d1fae00180010fd63e72372c0bb0dca38e26d8c2ab1b6238d6432883d1c69492e32f81eca49313847ed80011cbd491e23d8fbca487003c78e52418cb638ba91fc865107a3ada91bc62521a948ce3109128a4631894840522f8ec61e0c3f39229902a36d28dbc861232e46b417191b7031148963aa9224a44f137c71a522583f61a2a54fd0b30cb242aa3f5d0850fd6420a407c29d153d1c0637786e9053a1c54146880f0e01472e86b91cb2295488684790b706ae265c6c180150f36159c2b98f59150242ac70c90b2a437136437752178476308290ac6212281482e85a914f1d3200541a681cd1ee9481e40c80e6a40b05cc0ba80a0a3ff138438351fb80223cc28f8c0111e5947be3288cd6a3d318943109143227e45861789160a3c7475c2b89078a3c318948b751db863a0efc03951d5891a3ef28e8c0111e31473e00c9010a38f15d48fc51c58c4e404a390c7210dd146fe00c8ffa8fcb19443f251bd89b246c46abd19503ce355c14751bb803242da8dbc1af0359355e6ab8750a36b189c84a4ecba32a3b2a8d9cf1d00223fea8d7d085101646a617886e69b070bc46c14e399c7240428d3c835201d467600a8ff0a31f003c773518d8cbe1944869518b802e423a8c3d16f2361460630f914ca2eb197c32e90cca2df197c32b90d4a2db197c7fb51678c4a413a8b2c0191f0d458e32b90b2a2c3147c753474d8ece1d328afc21506c607da0a1c1431bb9177e2ef850ea2b71d9c2e15157a3b6369a883c65d087d43861ca8686a1bf159c8f250dd89d620fa863c3c50cdd42468f9868a950f147c26f8a87108d2ab632b8aaca0ef1d7c3784c19818e3062753c6571d4d41b691291e49f7b1384225844f08a2159c7de43f58cb60fd272dce5b21b53ef68f48da69f6f0d644cb4fa58ae20b627bec2a91e9b36c421f4ccf8426333a7a5c65f0cae437a7a4c65722ad3bd63c2879b1d953b6e32b90dc9d9b197432b91529d970a4406381109b0b00546c24639853a18e43764ec98d2e1d4a763c7550d1535b61ac8d6c8dcb137c3724ec38cba15c48fc4ebf88d63af62bf844c8d970ab43654ebb967e1bb275cc4e118353ade2708e349b6347dc3cd8db0913b22746284eb38aea3abe1ae88349d5b04f405c4eab89ba136c240481796b21c5440b4ea7a3623a9616f87028f93137c3e44ea18eaa1bba74fc011002a3b5274ec00f1de93a6628f8a87132d206e40d8da29d2f15dc2214d9d802a367216ac6ed05aa1baa749c36903e13a3628b87029a130ab46844e8b8b7211e2743c6ef0dd23a161a18c5a9aaf1d546ab4e8385e22d8a73dc0171e8d39de00b8f629ce70ab48414e6d891a213a733c0171ed50af63bf82bc9ccb06cc6284adf88c2082456f4e5f80223cda72dc65b22a51fe63fc86789af713ac8dc485d8cb210fa418c6531af520360dc8c5089cb08cc8af441788fa44da202c41709ca1012263c4df055620c4406885d098d39663498ce70221131e26380cd0519395e64682909cab1964728c47d2311393e32c866121c1393632c861a9c9715d48eb4871841211840938871080d361e23082051b0d39267b986b31edd2bd657a84069c8f00547a54e4186b20a423e4c51f05e21f2420e48c5a3ba231271fc35722c135ee32a8d7a9c7b00648554257877a095a71dc019204138e600c90b49c6b101c32484c89c6708cc0f64e1780324172706c019211d37b62308d86963f193c2308209163d373e64480729b330bc43814d8189c6132253ec45b22f229f42214d7d877205a2635cc6b087d35ee32790dc9abb13845b2445589d611526adc20519053556275883090e321c40274d478bca05a266ec4610412013a66dc2b7220d33661049250934719544d14cd788c22222669c1371993) (ReplayFast.packedGroup 6 0x1438f4775873a0e4c49581e512611c7e0b88177127213a411185b7126e13446e1462f87fa3982251c1ff1c01108621d8e7e879b1a342628eb0865f38dc1168da083e3000409b41459992390c1978145079a18bc38f817302ea05dc66483cd11ea05141978e43000a000c25181f1097212cc4db844b0841128e0b9817502ee23d408c836318ae128c03381f4894705cc0ba844f094507c6047854704f207c238fc32f02e605d40bb8cc9079a23d40a283bf1c8618bc699816b1cd21c7c4e185e5137a09fc13c89b90d2226b435780031d820824709462f82e605d40bb88f500c6000c62c44a388e626dc210ce8f08b639fa1e6c32f077e390c1e68421000218bc09b8063072607e2210c32f079a05bc72183bf022607e40318279011e182462083e51cf10f361978e430842128c1e68e428d5304542d886648c5f05ac2fe86648947044c0fb4421865e33240ba8177073a37c44878001188204dc2de81130793244c3a18902828b0cbc1df8cc91c8605bc0a281f903ee09d410a8377067a0cdc19c842109460f240008df102ea05dc487891111fe13b42748907089a17f42db85bd02da1bc448580690daa242421d8ea8879333240ba8177065e0efc721814503f207dc10a827502de0ddc19c833d0842128c6f8833701aa00042748005079216f42f7c6f109a236dc48544a380c6151c3048c40884309d40ba817302ee23d403184a30bdd0516721832f199205d40b981770842051447a442182260f360008cd2828b0cbc1df8e43079a083c0b7821506ee0ce419e86ab042633240ba8173136226fc4d5817302ea17e42fb83d1003a000401789b50c6636ec2108e03056e1e7c0a245ef82e605d44df89ab136a18cc734864d1d110f367218663065e0efc66483d507a20f340ba817302de00740fa862f0d52018c2f789ad0e3e457c355837713620cf419c89bf1356060c1058807092e06fc319802f13691c7e1df816b0c02023a2f7c063077e17ba35cc5fd18811aa63318cc90be20f541e6817502e605bc0bb88f511f60e4c30c86ab067a0ce447f891111f2060c105877511ce1eb44e589128c5f05d40b9817704f208f447a85ef822605ac00085fd14bd0cbe6648e4302ea05dc0b888f7065e1aa475a866302ea33240b9817113520e4c0bb88f702de1864355833d067227244eb89c5119a271c317817502e2275c4e486630bee17c41e886b913b2445c3d685ef0e3d1ae6331817502e605c44d485f90bee0f541e885bd0cfe275435c8509115a1b3c46148cd82ea05c40bb88f707aa0f441e6801d0306082c40384970c5e06fa354c175199205cc0b889a9075605d4664817302e226a419783930d52273c2dd8c408d533324197817102ea05cc4d4839302ee23dc354921f138d1aa62288cc902e205d44ec817711ee390c0fd867303ea019c2258ea308ae0014737432fa4f623340bb8cc902e205d447b816f1c8605cc4d48cb303f2198c0fb8e79067a0cdc19c832f138918be319802f13990cbe0b881751392275c0b989a90bee17c41e889db13b2445c3d688e5165e1c7c197862f0de62754354851c93b70e744e5c5bd188123360bb8cc902e205d447b816f1c8605cc4d48cb3139617e42fb83d507a2276c93d866303ee39e41ce833d0672275c4e2927d0b7a19fc28489d50d9e18bc35c88cd0e3d49f60b881750e7a276293dc17502e233247218173135205dc47b81f7073a487e0018c56a1130a6403e4eb584fe318a73cc1f903ee09e41ce83769993390c000833b02de33241df858b019e17fc0b681691b8f371c0e6862706d60c726e3c31906d62d5414c803503ed33266e38cc89cd312fc8444dc7922e0f242db8c41072607da664c03d02ee05c4019802b127224cc0bb8171126e245c0028cc90b6213546e14cc9999231026e1c17702e216ec2d8893512760ff42628e689b6f36dc7348dc309d63ad26dbcdc71b6e138c73c4dc789be13846e3511782ea05c490f89c8816b0a4c26a80b5024140fe1cc84e89a030e6468049bb89f2135248bc17502e605dc0b889a90056245a39dc17502e626ec4e0873b13851aae19b86aa8d97138c36548a1825e1d9c45047f986020b0c14b46e58ff207a21c3c217070d093612686e4a07b40f42ba8577222d40f681f8571207949e6184830d02d149de17e81caa4eb202c842527386ca09140fc45158a2a1352937c309035936d62d98db4a4db16b4223858ea4d70c0414b52638b5a163a930c2cd032d4976296831101bd22863a981e7114148fe91f8146a4b30bf49278296a173188464c4e158536385414c50a7909a428e420812e9f5f049c04f4cc39986046a469c8d32146429c2718faa91a742e44698faea17313ac27090b8a49f0bfc924c34101ad48fe2c692218b5a112a905c11b23f70efc14d4d4780d6351c03751bb86f646ea8f4c4bf0d91127e24f85e7025605a28e5c5bd027946ee1958400a35f0c340d651a986d607c2844c287011d396e1b285789c9f083411d81f49c7b0ef413d83769c7303fc06b471b8e3611326dac551130d360e2d585510baa0fe265ac45708852f2619b833d0dd52c5e104818c95cb12343534a879a621bba2f6c5cb0bd917ae0bb85ea94f329e472d41858cbe061253cc6531c9d1fae2b3834d02451f261e0825c8dcb08fc1bb44c7898e0d6c37244c78f92131c92747c9802a)))) (q (q (ReplayFast.packedGroup 6 0x5f43cf80d88fa70a241f7817f02f20f840be8cb111611eb6154889c8f5305e40bd811c8f3f035c296831a881f103c26a4775869a1f923b1c22503e91c46309860502f205f406b80d90e2214ba3a0c52d1d351cee22d820516311be600a8d9a8dab11f411982368d7311f411988e08d5300446ea46918cc207a2336c0151b2919960088d688bb33a042ec8e948c6700446b74631803237522fcc0171c4d17de0bc817b07d20f8465545ef8cb621622ecc47d1b2916d66ca80151ba9162e30b860d08e1155e014890a89db20f441c82dd0f361da430d828f0e821b7a251c38d117620fa24fc5bd09d111260a0810a87770eec1b9443b85820a5a21ac609086906a60d4829688430a6c1ef83b7086646bc074923a87ab0b3437643d188ae45fa1e4c3b923f50e062ae80dc86ff176426b430589ae13542a885dd0a6d09d629b88ca84e7095c3e984ab059a337c26942578c2a316c2ad84d283e313fc69889bb0a15074e1a08296837f155c2ae84d282df0a0c049416d895e1f7a0b3c5510b6a0fe20a2c3bd076e0f741ed829b05b5033e1df80db02cd029e1cd850880fb173c3bd82730d2248aa031c0db02d100f61498ad8806300bc8238575224d00be2b885772091006e00d8031007a006c19d802f077e033c031802b063e05cc0bb8919000200cc1ff891f124a18cc30f8e8880c705dc0b9803d003600bc0678001006200cc01583ff1232247c49286330c423a22017c03d122d00b622b8c12803700f40a2801b02e605d40bb88f503c617e42fb801d000600b40178e69135626d44de8063135a08140ff81be80c739a44de8631043e198c1bf86f8803705cc0ba803d02ee23d40b889a9028a078c00e805100c626bc03e80bb0002000c01689ab1b76380c0ff89ad1be60cbc10f87a9073e0e5c3318763138226c4902819d0036237c0e9407d807a05cc0ba8171135205dc47a8063135e02141df814502de029c4d681e5136632240b68377072a0e3c03e8361093e1cea03ec17302ea00f40b889a9077e01f40b6c17302ea00f40bb88f502e226a403189af028a029c4d681e513660efc0f183e506de05cc0ba803d066e26c405389ad067226ac0c182fd0f59029e0a281e3014e0f942c540a7807a05cc0ba8171135205dc47a8085077e05bc1bb8391072e422201ec305007a0efc0f8839902de0cdc1bb8257050e0214336827f014e05140ba80030002310468185fd0b7a05b4346830d04e90c160f88399066e000c00082da84af029c01e83991be205d40bb890f077e05bc19b83770006000462080fd0b7a0f220f8c0a7007a05d40bb81f107260e8412b890312261aa43a1890e84af095c0f8839307ca00f41df908902b20f4212bc1f107420e4c1f384ed000600f4053814502ea05dc3548381100d07c612b803d077e07c465e8305188217bc2fe860702da0c5c3108b3e860b0efc18186b883e3029c0f8803d0daa37c42768257077e05140ba817702be0564844833d060a189486383d500c6240c487874912290f5636a8df102ea05dc21d879e84af00f41df84a304ae0f5436a81f102b210821eac2570946029c01e83bf07260e84210815907a21aa445a43d189da029c01e814500c601940028003005a199401785b70b760f44354844907a90f460ba83d1115a284a12bc4ed014e00f41df814503c605d40bb88c307ce0e4c1d082570f3e023c300816b022a000c1c0ce69011e0e0425c84490d1a1dd41ea48c3807a128c27680a7077e05140ba816f1be21b541bb80030002310468185bd116a19b4143868d04eb1dd44f989fd141609d450348b582ea05dc403c3c9121d17be01e80a70daa37c4276814502ea05bc0bb8005000600046208d030b6e16f426886f11b6e242c5008a370cda00bc45644a389da029c01e814502ea05dc1f683e5067a0ce46f884a3197a00140008c410c1216dc2de808f0bdd128e0f886d502b2128a36ac11303e1128e6f8880700c610ee0328175000a000c0008c41005e340c2db85bd08921bc421d84a3115a28cc51a83fd146d10ee50289f513fe28244fd89fd140210ec36a83fd223d22b60ba84a303ca285c50a83fd1435201e0ba817711fe23e447d81830f5b000c6fd80191b991ae635c816c8f3f23f447d81e5120513b60b7814503c600f41df839d0b160e741bb828100060004620821f09da16f4342458b87da480a053c03d014e1e7c08987ac814f029c3cb858a8f5b0efc19d80cf21111e7e01e83bf0676033c0b485fd0272029c09e839321111dd610281ff1c1d108614c831887ab05d450289ff084227f21e8c17503ca279438f8a20807b000c0b88175007a05140f183d50eea0f444e34775873a086a1e8c17102ea05dc47b802d138a001425183d10732272438fc1831c050f460ba817102ee23dc01789cd0002310468183d087ab05dc0b88175007a23dc0a283e704fe271c0028001005e31042518d03139a0f462db89cf07fa274201ec001007906fe1ea83d10c621be445a81be8cdb0ef457843cd897211c201ec02b00790cbe13f821a84eb19b4197403d807a0cec0a2817702e21c7c4968275073a0e4c1cc892b126224bc14c8003006224a40c183591bfd09d61de817102ee24e40b784e91a06088c71e83770b6e16f449a893b127a09d449b84cf127e19b41e6471f807a05140bb81710eea1c7c01989328e3f) (ReplayFast.packedGroup 6 0x99613289f501322eca132c09d012e280202ac05504ca020a492c5dd01bd17462e8842e923f183c3038deb08f2102434349198692158c90949178b521dc63b8840c922712e46f544838b92120a488c91103fe08248694911a0fe0814831490fa1a2434c35990d4900f0cb440345298a52135a484c38f076e0dda481d19523a6079c14784c90dae1d423a1ce4f06ee0da42d0459d840a16743a181ea91ef12cc0b7482b962a265a2a1c5710cc20d6443d84c910be45c44548ec903d903063bd854302ea0ecc060882a91eb157c25783e091cf1e4c54048e582b2035a470cc05036206e484c48df9f3206d47d048dd83663c3a467c1b31dc1233620d90e491873ff4805841b1ded22ee7e58fd31f0e3f042638f9491672e242cf8b76915b005c7bb40cf819e05aa44ece0920e2421c2758f9e91272004418c785021d201e04d80e68f8f1f1c1548cda8f8f3f1c1558fe6862f0c5c29687a7015a036a0bfc0d901be15740bf47ab82b203623d4d25d0a5a0db408c84d68f3f04741c9836e8bcf176c2f084d6878b179c1e28e2a8f1b0d8c66144458cae11f485384448e371acc6a48ce88df31d9c1ae822f0b851aae07480d88d530d742e1413b8b7a0e8409d466d8cda3c7c15b8ee48cdb0aac1548eee8ccb154429746338ae24622318c0171eb9185e0da8892803f007c6e3424d803e09320b3c01f02cd184e00f8db48c1b007c4c34605803e1c6a2fbc01f1b050e1e00f83868b6b007c3554507803e141a0a4c01f0291168600f8d2a842f007c10b458b803e37122a3c01f199910de00f8cbe885b007c68243f9803e32ea01ac01f00690fce00f85a087df007c21b43e9803e1eaa1f0c01f07f10dde00f8376857319742b882b886db0c4414d43198ef60eb4934425382be2c72124c08f0a8e318a110c159078e076606c817f867603fa061c38307ed007e00f8005018505ee4188a7882f308243fb412f8ae2110a00fc01f03b205e40bd8221023a111c0bf806d025d0886110889d000618ca110cde91c0a18c444e8221035e18cc310842c8443227400f84510c6208847228df503fe1fa43bc8011009e35bc00085f684430db40bf8179196216d20ecc58b003d05f616786ee803f007c097863102fe05e46588e44825f19b444e40c783fe1e3200fc89d002a365400f817f02f2197c467817f02f207b43fd88410c6201b4035825308f63a5409786271d35030e3548d6e817f115c349401f817e0d3414c829d02f205ec08d80c3000e007c063800102fa197c717417d8cca2272063cdfd06ba378200fc0bf0c0a183400f817902f6046c2c7844b0c6205e40fc822708f60a6c44e817f19620c3c12480151b5608dc6d240c38c0a18341a6801f02f205ec05f811b0b1e0db41f783f307c2030c22581f7018e38545c0861f03b210b400640c78c2e07e2061c34d02f205ec08d8de906ba391205fc17902f61e7c05f834d023502fe05f879f0632030c456889d02fe05e400c8e2d19621be2061c0bf0f3e08843d48567113a05fc0bc87c70186006400a8e1b19623632061c89d0032030c44e817f02f2004400a80011ace32c46af40c3913a006430983ef02fe05e41f4860d07e60f8428680c31b6632c46c240c3913a05e40be8da709c221943cd82910186031c4e847c7817e22740bf8179003238c46588d9c86331e7c05f82210f8e0b8c22b8319113a00540bf8179196205ec6c6865d052220548c284430ace04723e3c22108ae1f1a18cc36d07de0f8418c87c7913a05e40be87c70186031c4e747c7913a05e40be8aeb017a28aa110c89d04421f1a194c65d0651088644e817f017e05e465882208f3f0f841f48371017e1814306801f0b1e07e43cf844a8c2f18140bf81790c2e32c4403479f8c0a185c3cf86ad0929088600a8d90817f0fa41f0836f02f205ec08d83e907c20dbc7298e451bd20d6400f8567113a088432f88bb116602fc763875091770fa41f981fb0436061400388011b7222d63c291e484430d6444e801f0ace088445a81fb030a20043ff87851d9522d61ac801f0ace227434587550cbe1d44459c8db1dea2372110c3e907e608847488461040a2f0a05fc89d02f205f47388651040a124c56680bf13f122c60ff81e8915b05e40bd85870239228604b8a3e913b0db46ea47c7803238823cfc17f02f232c4318ce2706da18c23a0c2ab11651c4632987c68d531aa41b6c71102fa05e406c879f002e0db40bf87411b2a35e4035824f08f6089c11b8e9490b346b45ce483d8ef61202403c24909291f4e0ef81968bef049c6de45d980aa0164581436d8bee0db4608817f02f20fcc1f0806b0bb201b23cfc36d1822389a2fcc2e3069a0a6a2fbc36d1b2a30442fc45d98d5a09621b6c36d1ca5169653789ad013629da248c1ff23250db62488e4506da000c702817d02f2035c171857986b2197c0ff849289231e7c0be817901ae12440d581f889231c440be817901b214b43e98d950f3e0a241f483e1069a1244080837086db05e40be879f01ae0b8c2fb836c892337a40288e9b098618140bf81790c2e0f843d485671ae63a0424885790c4a197474a85d90ece169445045f7801e35ba1b6c28902fe05e41f483e11b2a32c472285f71bd20db41ab801f0522159c40a88110f0a45c44038e05107307fc0c24807a3ca001c6de479f8e220a241f7817907c2)) (q (ReplayFast.packedGroup 6 0x1b3c0cb83e704be0be4200832504da0c643bd83ad01962f345d7895b094e2e8c2a2817703364174096859717ba176c2eb80710bb23d62096c87d0902208c15282f681970eb43bd85bf0b3e04b44ac8bd3174205dc252853d248a21f434b8823179e24fc2f280cb159d04b62cf83250a8a12841fe876b126221f42408095025a208c1ff84e9017624fc536476b82ee387c0cd8952856712842a2859f056624c218cc32517e62ea45ea8be112c22edc29e83a9033612841fe859f02ee4174711923505670acc240426d84da1dac61a831918f91dae3b58183008a25ea3b5d05d033601144b7426d864a16fc3bd83ad04da1dac2cf87bf12ce25cc4c7819b0706060c29e905b1bf6117424047bf8b3e0c942a284a107fa1db44b1819b20ba387c10384808edb0e0c0c187fc8ed725d44b483198306066c82e426d875a1dec1928177008a0c64013876b17fa066c82e8207095215140bb85bf07b21204136859710de31ec2ed8ae08ed7009c2548177075a1dec192818313ae4174136801701050c661d6832518da308c1c1818303360c6424b876f0376004449f4401880225c45d5804518bd10062008bbf17762ee45e089570a7a009c3bd891688030cac1c181830eda1dec2008c09180e25942cf84a107fa15140bb84810ed641d23b6c983008a329a200c77b076210044be897f0a8a167c25083fd0ff910061d8877b02ee100491e88ed07461db4105822f20b90be617c8bbd194a01144c042f9832e0be45d98c79008a25da17cc2f9064a23745f68bf117b22e9c4ae853f094205dc01387bf12020e146208a7692030eb43bd85bf090217b42cc869717de175c5f148dd8706060c82e819b188a25ac1928177004e0c6424b81bb0336011461842f997a233b4022898c818b00fc17c80c50aae1efc5de8c61107b060c78147bf9e062374789819b174e060c60040c58f7e20f4062802312023c0c46e8f131e4e066c1fe8ba303062ff2480c0230a9224045fd8ba1185e026c1c1877b075a171a480c19b1e1d03161988175120225644b389731322263c1c183a9018a0c643b7893e920300a478188dd1e263c9c0cd83fd12d120f641e895712e225f40c180291e0520f62a48023107a31745dc8c071946026c1c183b10ef6171a41ecf0311ba3c9c1fe8c5f03062eea3dfc7bf1422287c515890113ee28bc5148a3107620cac2cf84a102ee0e0c29e883c8f7f1efc47d88ff11fa2414483818303360ff482d47bf864a05dc3df8a23142a290452189fb14760ea429e877b0706167c49ec4a509011efe0138f0311ba3c4c793819b07fa285a17cc03f17160be44ee89f113c627844f789e913ce23e41c1877b075a0c8c29e859f094205dc24042f9864e0be4591804516a10c9e2a48175128a25244a889470136167c25083fd0ef648d217cc3270a9205d43df84a905f203145c98b2b11662d2c3bd83ad103b0e0c24047bf864e15240ba8b25168a2d9c5b883830b3e12943bd8ce085f3009449e8f030f7e397440e82f9165a01145bd42f9864e15240ba877b075a0c642d482f9054a2d1a5c5cb2917122d4c5c689ed16d625345a480c502ea0c9c49e83831cba0c622abcb8b0aae26325c5c027004628fa5bccb8d033632b2535c94f008229aa08fc3e707da047a597c5710a652bee57d85990b3e2e2a57dcb790b2e2dd237dc5cb0ef60eb437d8e7d248922f61328b2e8a6318043078530907f0adc41f81b315f622f2614c46307c1015e14d87130c46015a609c5d70bb601ca608c75f0dd130162c086048a0f164c283848718a52f7e45f8b3f07a9045e266811701712f6e5e5883e9703138c15b8c3a81fb03f42da4b2f8dda313c2d24b159bc61bba03fc54900fd2c1625784bd00d92c0e243844a91af179403488d6881f13f4207841095e3149407780da81d303a406b4aeba4aa249c1c984e88c6719743194ad9859e04aa566c2cf052d2ace16587c094f317542c74a5f8cbe30a251bc3b5077e046a51ac4b90d1128861e380d70a4e03fa505c31f03820dda504c3df0612077a21dc2fd0875281e160803493cb176c4f2858d028e01a49104a058cb2332a4f2c5db1661276e17f82c3052927660a0851701bd275e134838307b127561c989d1822e472a2dac38f0b69273e2eb84ad07c1273612081ac8cf71184102867a93930a644de829a938f1354269857b0a460f824e1c4f50e612706091811d0726340a4dfc5870c09110623e865908ae11024dec33703f207dc6598034937311a469e49b780d623dc03949b3897e12e4346466b88c2082433546dd8dba101a4c9c1f703ea0da41b189929353100c4cbc41b1e5d264e11d8376930f1ea46a0925c8f5f0e544e5410386720dda02ac27b18660a1c4c9828117b60f9c12f83df0f5e020c02a804100a201645828ab31a1a17940b58df10226345466087490206345a49fc32503360bea437c4a900a9120e24d8482894f12a4253895b050e2f7a414c115022620a2290c7bf1cba21bc39984dd0a4124f601283270a9a039212dc3db07ce096a49dc37106ea0edc0fa44ff89fe0e7c68f44f789ee135249cc6851bbe1a2249ace3b1fd91ce639c84108a73154c1f043d7876a0dda1e9c39506ed0f3e1e783d307ae14e407349338a02134a498c54507fa48d237bc6450ded24be1ac90c2925b1c9c1f046c78cfa1b1a495c5db02d5) (q (ReplayFast.packedGroup 6 0x2abc04d89b480ab02744504043817227ec5d68bd5174222f4539877b07620e142e34027818a0f7c1f686150bfe047c30586cf0a76181c142826d05f20a1c01f83190502065c62d8025064a0264013804300aa02e4103867d0d7a0ac445e8ee6856301140c180411e123c1c3b38ab6840f02e435b8625027a20f445e413d9dda233c76f4055818a0fb430a860707ce01541588009093d01560218025018a0be418c8325050a0fb462d826d0502065c143803f0c2a181c2ff853b0c161b3c04c83df023e032c13d83e704be104402a813d095201142748a031402283404a83fd0b3e1dec2e59234827b0cac013804509d204f404a80e70f8a39743cc820707fa167c03f420797e22e9c152886f06f62b4c0898bc682530cac52589fd142e0ec44eb40558656009c1f6860b0d9e185429d860718b60a041f382f909d204f404a84d300aa2f6452383830306481a02ac281004e0c8419584a904f6097c02a8a4b149227f450b85cb0706060c1d88f011d563c1202ac281004e0c8419584a904f6097c0738e5d00aa081c09443218ef6358c0c18be0840f172c2e085cd040e3462094c0270656039c3e287991cba12a43998597025230d468c886f040f04545844129804e0cac07387c50f3212a40948183174620a44378ad082530cac07387c50fe606ec78080190a41010e01280c505f20c64192828507da316c1368281032e0a1c01f86150c0e17fc29d860b0d9e026401383df023e09ec1f3804305ee04a41588a2517fa31f45d783b10ef613a404a85c7040e080c0fa8efe85ef0abc2084129850204a4158c67d08f104a65d780411515010e1408287032e00fc0658451082204a4022804314dd04a6013828107ce13a404a84d3025201145d9412989520ff42cf8f2b1ad63c9491a80450a362ed204cc3df023e0a0414380cb04f60f9c12f812900520bdc060897b12ee25e42e582b1012a026424f891a85631dec15882af12e90bde4ae895512be258404d877b0b960ac4157895a856312842cf8930854b1dec1d8926881830cc41c18183025a25ac9038095012e248409d81f51dfe07944c28d1d0226267449b80c1133504b604d8819100d04a6143827b05020f9c12f83df121a23fc48588fb11fa0cac1c181290d7a142a094c6b70cde19f448a89070ef6172c1d884a10b3e1202065c17702ea23fc38f88fa804b0a1413680c5064a0c6417c8129025a0fb41438c5b0c2a182c30385ff004a05dc0ba88f8804b1b3c143828107ce0f7c152802508a2032c28586bd0cde0bdc158804516410ac602282b085ef23e419385cb12a10ac62cf84a1165a27743bd85cb013624c2065cb2b008a253a012c3e705020a1c0128b2b16ee19f45358d03001211e2012c28704f60a041f3825f07be0e2c285867d0d7a2d1c59a89e9164e2524337832d070612a40128b7b0082032c0608a6915f637c456542a5854a2dd4157c67d0a150a964a68045165104b606282f9064a09b4142812907160c6436686c91bae19f433f868f0d421a943128411032e0a9430385ff0aaa0bdc0968b75171a27b459b8b4916fa2ca45c484a10ef60ec42e58261065a0e0c1fb85ed0196216c5a98afb08fe0cf421c82570b1104b617c832505ee0e2c18c812d168e2cd44f48b73164e2dec5bb832d0136098424d83830ef60ec406585ed24d2168c5a88e5d14d20cf419983a115960efc1bb412d8942167c15782b117262cac59c8b4b16fe1dec1d885cf02590ac619083fd2142398c15843218b92172c5c342b18b3e0ff425087351282004c20f42af8b3e0ff425089e113d627744f889df0b9e09841c1877b07621ccc240906f0ee60abc15884ee85ef05d44f6862f13d10a9617c832507160c6430a8603167e0f9419086cf0eba0f8415284a106920bdc0b881750be227144f189ed13e217841fe86fb13dd0d263bd8b8d07fa398a17bc4a10b7e0e2c17b859f126202542748a65013602744d542f78b7e0bdc5c68b3716922ca41c18261069212021c5c5450a9a27b21a4c59f15f62d4c2ea85ed11650a962df82f716ea2d1c59a89e916e62c9c5a88b7b0a8a05d424d8261070617b43bd848116ee175457d42858abe1f7a136c2850d921894152412982522d9c33e88d507ce16e42854129818a0be44f3832516d615240ba83190b3e04a436686c91bae19fc35086a504d90c9637087a086330d0c371860a85f3158c1a48614854b0d1c1c5426d964a2da45b88b33168a279c2e784990ef60ec4096c261065a2072094c3df04be0fb4140827b050e0a1462d86150dee2ccc5928b6d0bfe14ec2b18b45128e279c196838302ee12940658b71023f1a8433740cb8ef60ec42e58480818b1bcc38287090c46189c38586c90d6e097c1f6828104f60a1c14286630cfa04a408f81970d9e1c8c370875d0fbe1ce41f085bf018a032c09682f704da2c945a28b6b16e22d3c5b6894706460e0c2cf877b0a7a05dc49e426d85ee04b42df84a104da2ca45c48b53171a2cdc4a68b490a7e1dec0bb8323070612042f68afb0d2e175c5be426d87fa0a94731826c85ef20141d683a916850a960b881771cea24a44a189510d2e17944a5426d8a8a167c25085bf12621cd404a894101fe0074206412d8b7e2d9c5ba8949168e2cd45bd8b5116ee2c9c2a2817709520c8c1c183a90ef612042f68afb0d2e175c5b940cb8b7e) (ReplayFast.packedGroup 6 0x405a012c0251f1213ac7ff402589c6137c7c240238bfe181c5ab401b818a0c64192826d050a009401386cd0d92375c331867d0cfe1a3c35086a50c4a10440cb8023003605d4198854d005201040228043175e2edc5d98bb10942167c06592710f62039c04c8a6e80870c64192804300521534198817500aa025c3bd83b100b22f645f184a10b9e01842408385105e29da030c3b10ef616542cc85a717de29dc530813b178e040408a91bb15a64564030815480b31dec2a6817500b2467c93883d9070a0dec03f8bd714ea2f0c24d80cb0b7a29842cb8bdc80ff026c1fe859f00fe0ad47cd409797c22fc41fe809b1f9e3eac0d98f9a80ab15340ba832506320be404a80b901ce1f1472e9271128201545f0840d17e10156152837b00aa025c5e18bc50942167c06540978ef6025c5eb84a10b3e1ccc2e289d517cd025e1d0849b0196167c2cb89d117b901561d08bd917c62f1c25080cb0b3227445f740458cc6010418c8325008600a42a6833102ea01540c1838320ba3c0c0cd804501820a9404b8e5d012a039a060c32516f20cf4305875f06ee0ed40f98cd503ca418a04bc38302ea1dec1d882a5020e39741d180e70416025c0f2882f15462a641ca833d07ad0156014854d066205d4192831905f2015463c8c8b18fe12843bd83b10b9e030c07180cb090249c41c4837d01ca2a3c63480bb0276030408988e91909038e2d3882f151d030e3bd8175012a02e407383a1233e39741ec873306fa166463489d1190d0156014854d066205d4192831905f2030c3e28e5d24e2250402a80b90742038c152837d023e31dc632849b0196165c4e88c7a823f1dec250859f01961ccc63385c513aa3202071c40d18f901560718c7d008e0152071c2a507120152061c0290a9a0cc40ba83190f62039c04a80548183155429b85350baa135202ac82f151a2a54545877b0b3e12842e787710e65010618c8325005215341988175008201546018c0117fa2ffc3bd84a10b3e173c3998e5d008e039c53f8099812a20ba02ac0290a9a0cc40ba832503063c0c0228c31188a30dc25085cf00aa039c04a8097105e2a0a02ac77b233e39744eb8733074e16642d38c171886275454140458306030436786030aaa0004269889c808315340ba8040808700a42a6817504d2098c020cba717462e945cf8ba900b212842cf92710195006e17c801b04d2098c4f9401b864a0c6417c801b1436283c50e8a1713e628642a2832b0ef612841fe859f0b9e1db41d683a7008e284450989af067a186200dc32506320be400d80431aca01140c189fd00822802022ca27008a2892021c0431e06106c83e404587fa010c02a80410306011404988fe8083167c250854513ea28344ff832b0ef60ec42e782b3056a120200dc32506320be400d89f513fa280450689ff065612842a283fd0b3e1dec1d885cf00aa12041c2837b135a1ebc4fc401b864a0c6417c801b0082289202ace011c3e06cc7354041808e02644d8401b85f20cac1c1818320ba066c061804114a228b4526877b07620cf400d83f7247a316c42d83a300aa293a061c19b03060e0c19582f914962914515877b07620cf400d8129247a316c3d183a314920156241822d041501061fe906e804709b40628319004e1b3433f8197050a0c9433e84110d92189435286a11bae009417c8023003a010419580c300aa28544fd8a3f148628f451d83830306167c2e78499023e37ec00d80e2823f0ec43bd82f9054a120424b853b03762cfc071c19b1451030e1348263174101560ba82f906320c9400e8041065601546768bcd19de308c02c83831cba0a9202ac17505f20c64192801d00820cac06180591cba01546128cf7179e0e0c152405580b249c42cf854902ea126402a80cb185d015602c87c50fe615240ba832b00aa032c5ea8183018206ec367819b0c160cf465140cb8ef6173c2fd40c397a2011c55780998742272a02ac17524e2015402c8cfd17a20ec406140598a92201a02ac77b0bea201c67e404198e2288c5fd8c75175a31bc636854902ea0cc413183b10ef612642e7859f0bf6120493883790712039c04c8a88804701046388a2317f631d46378c6d0a9205d43bd84990b9e167c2fd879d004610244b9402384c6008c4d240418082102402c826900a901665e8895917aa2e845e78bcd0a92026c01180590932173c2cf83ce80ab0e0c0c180431e0605d41958557004601542a4899112ce262c4c484e70ef60ec424c85cf0901010e7809073036a416a020c9fb147601142048904804f0094142826d018a0c9418c82f907be097c1f383ed050209ec1438c5b0c2a182c0cb803f0c0e17fc29d86cf0196047c013804100860cac0718a1513f6290c1c18183054a486404c82be81c7038c02a855681c7038c060812d12b1038e1958cfd184e2f4467c877b0762038c1c1818313ae3274152919f092e039455481ba825b201c72e80c117a62f542e5877b0b520abc5e640c186560e0c0c1812c8087047c6388a2318e625cc63a85cb0ef60bdc0218099812a127a021c0230662039c72e85a918da19f435b846f1a621a8c22740418d9e010c2ab804114ce288a020c05513f6241402089b480ab0cac011809b1322259c4ac877b07620e0c0c1922c80871b3c021890512e603044ac40438172010c02a8041151101560c18edf00aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19843df47fb83660242380c6212042411c416865d005e1c043fd903a906f3bec0008f94905b188481087fb208e19743df903a90530f2c1c5477d8a761df414c48258cb21efa2ecc4fd081e22bc44284250c7e176429c4823837231aa40ec47d0c650e36270838c8f0f15c45fb40418cba10fc3c98ce9108208cc2728e5508fa010203cc65d00f21e1a3f2cc83170a1f9240cc3591aad201e92782e0900b47dc42e44778c0e17fc2c784768ffb18242c747fb80261fc23f9cf95173a4142207c4fd081e221420885d524c51fc60028efa8fbf13f444288af0ba629e23ead1ed23991f1622b88888f5f159c3d747bf88ae1ec644591828f5f145c26b47ad8a2e38423d1c0d71a16036a3d0c43b042e498231cc43f10c22d948fb873709b218e40c5479f85320a5c1c3879d869a1d543a7477f81820a623bec03503f114ee0a483650a75097e133825e8ef70b3445f8299070e0ed4159875f074a0dca3b9c29d0f811dc61ac924a86f716bc2c74327859a22fc1c38327061a0dec1ca82988edb08cc8fa476b889a376c745474d899a2b02134c5d504d114e62ea85388e933ca422b8f3c8e831e7c0914733871e0dba17ac35905e9178e2f1850e8e47414c2ba913a85eb197c17a40cf819e036238fc71f06b20d6c815471fa1820d7481a471b920646c2382d20f1a0d03e60df80f88df7045c34543a18742472a258c4b108951b961f3825c8dc7271c2c084d48dc30edc0ba8372883f121420f426f872a09ba369c5671aad1b362588c5287df13f444283ef08211b1e1ad828e8d4347246f386a10d111af62128410892f121c24b46a38d121a14350c39f021119ee6e98c530d89058e295816302fd19be2ac855309a513de2bd84f68c5f112c2268485071107660ec80de8c330f9c64c43438bde18541f283431a5917be37685ef0dd118361e481688c07322422745fb89e20e222fbcf9506b63f022facfd70eae3f6a2f8c5f1217a0d6c81345f186ba0d6481945ef8736142a2f6c12700c112f621b81f519a208961ef822487f30fe44e4442d87c216cc4e343f9897a0d7c1b283f9085917a693983768bb316bc37445d39d0e16bc45745cf8ef245da2e5c02901262c3c1ef896c8b8f119c61443fd83660ff22e2c46b08ca041c30641d38ece43a207dc91d03a603ea2e1c411095e112a04ec4d9012a0a7404e809b0dda1bbc627882f135517062bf844e8b7f0d342e145bd85360e3c14b43898b020e222dcc46b08ca0f822d4c5a906ba0d6481845a9a17640922d3c00f1ed107060e081c306ed169680884df2011061e2038187106e0a748b8882d053116661678298870315441c04597867e0d1405c459586ca0dda2abcd3d1c3212342d6884500e6058c2c6454d8ca23b3201ac23d049600d448481f68a8b035c67580da810b0ddc2c580851a8d08ee11d835f06ed10063b384008a7f137c36987d480db177403640658966019229dc35f0a6330841bb452188f6148220ec7d5118a1072290c2271089139e0e489cc816b135414d8299024202d468044cf8efa1dfc36c4139827216c44dd43d3876e0f4a01bc03701ad12fe1a080ab01fd12f619c84bb867e0a5a255c6ef0d1613648f944a9801e3cba094c129052d129e23e8233240112961b287f906ed0df6102837c89431c5c5ae449f85fe0a5a24dcddb089a11ac1f0449789160f82241c0191fe111fe70b8ff088ef13cc29184ce88df0d7404b44218caa10fa20fc48907c1103620680191d3d10362068f5100263b42206c017002a3a72200c64f0e350ffe38b85f287fb0bbc3d643d99e26003c7ad43d785de1d021e7c5731ca90f0e0088ffc877f00647fe43b38fe236021d8c5731b010eb61e185e8874f113c3ca8c8903990e8e1f683e5044a0e2e49d81f6871315ec1f043878dd61bbc2ad8b3e870b06e40c5437d8caa1b920bbc30b084101f60bb807c86f70ce4505426584ca16921a4c65d17c90cce4668f1c84a718041294331817649d2196c65d10f50cae32b874c864f0f7450443258caa19ea190c367241509ce21d827286330edc1c341f3876607ca17bc4b70d8d04a619f81288047008c158403d876a00f215fc5d724d90ad61af847685670e5469842b18b5a273a157c5af14b90a1654087930bdd09b629885f684d315541f042638e520dda12fc20910c5047e002811e845b0f041de80d6841707fc5a042078a8e12ec34441f38ba6055a0f2c4bf146906f62a984bd07c106ee1028b40833709640374183827a43e40de9068811f0a1c8f4406580ca023a0bac3e704b105ae79a8f330d663cc20aacff3216e147c856413d827a0aa41558fda827b39cc7ce413b80263fca096c5db077204640b5412984fa48e2013c13d004e237a08fc6070c1e11c208bc2810d91045649686c8820f16b42ea83e081cf158c1ff80df0bb60f82072c0192011038e412828e8197193c6894057862214b414b84d709a6015c30f84aa818b175429b86070b1d030e186815924b2030c14d836706ee2734120828300d5030e09883610235030616282c906ed02661678299126614040a980b9022e16c459e40978cae38cc11990a30ff501fe2ba906d1a7d01860c2835d112501665c09225185a494202ac2c524d501161b589c88087093c0fa891300dd01063a4869e805301b4564806e804f06c40dc8fb0804b00947c6900509c2) (ReplayFast.packedGroup 6 0x41bc50b907b1f3a39b47de4a17937e2724302857b20360d341b2835f0ace160429889fd09ea3e74500908309d6479c14e8019052e0bfc7f84a1588d234f44274a0189e60b1439586ec89eb06fc27a82c31d5914c6126853093fb16e431747f788d2379c2c9858d0c0e18242d987388db3197c32b90648c971a843668c3c88cf27f483c862320ba41a43fb907b08ce28022b1d1b123a613843258da688cf119c0048f9c88cf41f483d861b23ba421436c9083002e3d5c70c8d3d0ace119c23491d70996136428b880b068617bc2ff85630f56163236cc8610e8a1c5c56a84e30db2159c3ab8de720fd1fde311905d137e406c50a8a171f3a286428087f7037e026250cd05d137e406c5098a15142e3e74842907d21061c5c837800120fa417478181b508362d3250bd1b10eca005c7ab90df1c3128561a6835d1392418a509c86b20b92846157868a941f13d43714a0987de314a4fed07920ba28244fe4a0d82560c440ac924f059e2882505c451163128264358a01a0de186c8ee82dd00263adc92949ff961e0faa4fed07913fa26fc83d49fda0f24174834907b203642044fe908500ae120a4fed16b22e21ee4287906293f713f423186e293f3125c2dc844a93ef07fc448476f86c613a408e43ab87561bba17dc76f05f527d60ac89b693e711f4588480d900a20324f4c4e313d100be017883c93e3116c1a449ef88ae0d224f6c359106927ae0ff828493d30ab45ed47ad85c61eb24f3c4e106b601fa4f1c4e100fd209e413828e86fb1acc1be41a1934e06845b149e188fa382a4efc7ab078e0cec659831a93bb13ac1e849d988760c2445549d78aee0d748c841358afa0d8409a812093ab45ac21f917123ee1ef464149d19d4e2e649204029810e00a24e7cdaf0f21271e4e38ff493971d9c65b49c780223c524e2c4570fb126d687f90fd163e41aa3dac2cd0f6920ae3b3882a93630d748ae46e583ea07dc1db86e5127526be3448685043204224c2c7551309177e28c868489cb0d74272450f939226bc302437f8bbe0dfc28749af869a26b62b388348cd70aac3ab866a933b195c4ce49ab85521b1a4d2c2a906b646624cec35917e9266e32f8eda93330a5c2de899185c20f741b9498f86b245724c6c21303e9262e1a6915c93130a743cf49858ace0caa3b1ccd10ec522ae72782b506ed205e1b589990a820ad46a547f7959a0b3c75d47db83fe1fda31cc1b9083618e22e8c6530cb23dfa222c2f1102e1f6a04bc0970466145c4558444864f115c2e841c7838e0c9a2e9c4fd0ba51a8623486a0894b0d7c25245c3856e35520bbcab302ed059e2fe816688c7118c2e1423b848a08ea0b6c55302d91d362d5874c930711a4345426d899a09b22e8c65d1d2d016627180588b3b19742ce417182e21742217c171085d039e13480e692ab0d344aa81f493030adc27580a28cc32aec17045f9a30a2e4204bc47d0cc217e404b46b98aee3aba0b3c5af02ce1352330c6610e06331c35c497f88fa025a4bec57d1375243600992528b6f004c04a890c816702cc2db497b800a43924b7c96f1f7525e6004897780260014773497580023f424b9c7850fd125c68b5886122e246b43fa496f802625b60008f1892d7004c79d40b3816649522dbd2550b6e2baa075c0eb0f5525a60098ee290a70d34429496797363cda4aac1fb23490f8e8fb879307c5061e0c38a5312a90a3615487e3051a07ec40a81f70f061e141a691b914a647924a7d1ad129d25960098f2292c7000479049618026257e0008f2c92bb1a0c00291089287004c4a1495b80263ba24acc0131dcd255e30f8fdc92ab198465a884b10aa46b43c987f492a724c487248fba186004c47d49518c3e3ce2348c43f12a22d620cfc2a918d6067c5ac419d83fe198421f80910f2606743484951a3ee253e0cf818a929b00047a3494b9a96048a4a4c61d1ef50b5e16b8376928f3ddc3118f72928b05fc269494380323be2434c8692221250617189d8927f004c78b441380023b5a201c403080e104c26c8564927b07fc0098b411e6924de00288dc926b003c78c4931800a2362021c48d008634f2496c4df17b524a635f8494924313844018e34923b089c03740cf81d6033a48bc0ef019d24562288d3c922700047dd490d9e62242e0008fd4920f000479b49058fd248a2481c0011f95240600c900c91ff193c66b48fda3ee38d247dc0051e3123e60098f1891db005c7b848e980263cca46fc0131e41237600b878091ab000446448cf80023f4a466d10b117b004c0028f2e9127224c7e948b3802e3db235ac0170d69228600b8f648f67005c3d947d58cb607fc3ea818c913b261c86c489380023cba447c0171ee5222e00b8f6e90b707ec380c24f03e900be3f990470cb21a3c3f887011116216c379802f0c521e1c41a8e551fda0d347aa81cd0fba17c2445d0470fe200bc32c8e4d230a004c77d8005196a40ea42dc85b20a521be81b8625203920f68b39020906f0a7492047f3a0921fc63f8862720421fcc823865d10de406c43091ad036620dc81947f3907a1fc6823865d20361c048238861235a1efc81d80090fbe1fcc80d886f03721fc23fac1ff0fe921f611391ae90f7089c407c7c1101e46ba41bcc51002620da437c7012095217622b888e90b7189c81041878cc207fc22b8186907b189c02b8934905b)) (q (ReplayFast.packedGroup 6 0x1f32118cf031446129a059c4e11b961bd48eb407980d2270201bc0b320d20a8401b8f570e323d5c313901b06b642144f08a2d20f100de05990690542406c03c86570462418c01b905d000a41bc1ad8f9d00323fc41fa907910bb15dc4c743f59f3a470484287a710fa13642b391e719ae04f4532907e806f41a41ad8657048e465c17181ad0396189c21b81cd210a0ee41788cb1006e3fc2118c35b1f3a08c482e801907ea38fc7f89085100221f43c290de846301441188f9c8e33005c82e45f98bf21102150c0b300f2001483786570c360b748c289bf10ba41e2118c359003a195c7038e0303322a043c9879b22e6465c0f5828f046208ac31382030542421439782f10e3101e678185211e06220c03c800c931f32d467391e480f301e40599069131e285c80d90790aee0d6c7ce91e50f9e2044363862714c204f250bc64b0449263e78180cd14d6129a03cc0b320d2418c03c901b0c4e42144f685670aee181483c4079816641a478190631106263c83c80111fe2189c51590850ace01e24c7c9bf01651f368f2920d155902ce0598f9d20d241ec80d835b0f9a00144f1906e8f9b3c0c4418f030a4241a47ce80b32036285c3e6898f1e051f3683d80b32036195c781801320ba3e742ba87cd22ae41ba3e6d0691f3a02cc80d87cd142f41e483d85750cae0d6c8f2878511b6189c4e590848f9b41a47ce907b0166406c2ba865706b629ec8f28c530f9a1e14313847b1082236c50b908494ff22a45564a7ba0c624442f640b3816641ec7ce8a7b20f200148ff906e94f741ec7ce800520de158e32b8562816729ec059485fa0de369c42f91fd196929ee78185211e06003c7ab84a714f3056453449ff8bae16223b7c76f0245263e0f084a68a43004c82e40cd848e0734040848703ba32c40ac8c891bce1d8a059c0b3019a3e74834907b20c6150c270800520dd01e61ac8078819b02cc834906309263c0c06684a780223fc2066c35920f615c42538f570c4e421403cc0790a42456a059c0b320d2418c4ce8f56816702cc066422d908a0fac13c802b045a0962066d06920c6263c82e40b381661b647ce906920f6418c83784e1001a20ec5b182e3019a189c5138ff0816702cc509489193fe2112249c84920b902ce05990788757189c84240b38db202cc7ce906920f6418c841818306b2138c44891df143e2442059c0050166379c62984690a0e3c0c2bf8487092e104400885390ac21eac7f840b3800a1b64059858520d2418c781891106b200442498ff105c6189c46340b3800a41a48318f0312220d6400888911fe20a7492a80b3075502c61b5851302b2249c08d80b10afa40fa53bc3dd149d29d630285810af627e4500877c94e746bc92c823a8cc30dac2898dbf0cc10596004830d053608a40b287ef24b2035c292800501fd29be2b3834d0a6529ae0ac8a6b14d129b62b3860494d700e40ac8a2b0bae32c4043848e8ec7091c00f876288c727ec2314a618c421f7a231ca0908c62982534c795196209f625981dc803f07341b4824703ea0fb413e801f0359299e5048a4494cb18142bd85810e6227e2325ca091bce164c234864b0af627e42788427082121b62c3840b1bb621b424a4a6189fa22bc44284f70b0214dc52ec5550bdd118e27e88af110a13dc23185810a4a0f82112c1cd048e07d466889bf044a0dc2528ce1d16a9293e1f682ff1451286e1448a1a949b49cc25e8247074e07d45aa8cd11a8e121c13f809324ee0dda525c4df19ad28f6226844f1bb6348c24a44af895e00fa0f0c24719a207d40e681e119660c0c1b8837702b209fc65841e18c42091c66881f5039a189c51e81ad06e209f41ee83b900da0782524c47b1a8a0f143ca49db86d605645aa878d1a9a276c2c544bda4e6091c18681f5235e0fa414b41a9897a0734123853b235e0cfc0d444bd848e46bc0d4833f0979291e2ff80fe8a4f03bc29387aa948b314c2c98a438d421b3424a4a4187b60f9c12e8cd0947f175c54b858c8bb7113c55c923f0bfe176c0ec4a3d8072122c4634a3b8baa1624303852e81a72b3449980d30131159633784f301de14943938564945f28bc0bb473189e61cc24ccc587145505de511830d0f8205dc310829b0b7a2664162837307be0edc0f0926e946b0564493925507260dbc00683b5014a035a518c4d519e2135a2eec58709aa135c2a885370bba102a1ccd15b069a353414c8399023528be0008a2f061a1f04302829b15e2139c4cc82c5018215ec24b8909079201ca517c58702b227045f540b1853202c408d42c3861a26fc6a087ef24b2035c29280ff02ef0c343e0829b0b7a0b0c0bb8372945b26b43024a2b816613524a0c941022128a60608296944f0564036c0d701be03bc015806d0a5d231e0ac88c7078d1836609860d00e5289625c82b107d521f629684d68bc321f48b9426d84da14dc2f0811c9447030c1868159078e496453d407986b21d9c03c4a219bce1a842bf86cd0cf6045c1f385091305287e2b38de6943b138c6844a1b8c3e119a50cc35d00fd285e3b3869906561ac43aa91c8942b19ec14083e70212260a504c46909ee28224ccc9990535119e233907920d24174328865f0cae41fc8319081142a41bc50b907b1432286c3119084943741f450d9083159a16641da835f0a620bfc2414a1b812a137c30b92529433) (q (ReplayFast.packedGroup 6 0x43ec2b891ff21ca2fdc00280ef1ff50476312823081ef0564493811d07260dbc1da8a2681df056400d8037806e05dc575401b8c4e006a012c1ff0bd9006e00d86250c4208c401290cf209244dc540879310710096312916f01de43547ec904f0aea00948eb84e1222103be312916f01de409c86c87670aea14cc5fb834d0be21f747fb40ef8c4a45bc07787231fba00948eb84e1222903be312916f004a21848d8917b23a63acc059cf9500c33adc81d40258c4a45bc3fb81ff004a45ac8b881eb13aa17c2012cfd721a641340938024809715d41ae915a804b15d4030401b8c4a006c31380ef22de08c43108025009602cc7ec9137229a3ae488840b38c4a45bc31380b3219e442c89d91331fa61d9c8d8886103ce170c89c8989248102ce312916f0c4e03dc86c8fdd0166445207bc62522de147c60d80f713a23eea07bc4e113a2430a025d16f201e3e1c8048ffd20262e4402584e10de900963108625046245bc00d862701de14d4002835115ee2bbc0128de70ace2fda012c51f043e24444308c1b235a00940c6829d0136280c14b82fd01ed0d468b78ff720163bdc18ec1b9012108c6118908085f308044ea40ef8c4e01b6186815900da288a00dc6250036420487b90d51fb20d64032c2a9192d012e8d891d317ee369c7c340259dce3f547dd881f1fad006e313804b0d1e45bc21f879b003643c4867913b1f6e402200dc0650096188407780050d1e45bc18e83510ace475c26c8025000a0d442bf8497088e121c1fa801b05b60cdc1ee84830395006e37786ed00360be42af868903930cbc10d81c9007d0fd61f3875f066b1b24342431d8d1e45bc430917b236214d4227844b0ac2159c22891d709b20c74012cad7004a2fdc88a431d958e1a3c8b7831d066a03d4395840321ca20648614335866a0e762738376866b06ac8ed431d87ce0f943af8b1519c90196310802d01de0014025868f22de24442d9843f23ee06240c681af053a060c19a848b090e0c741f08479089a159c8eb84d90bde1bbc17c855f105e142c159803f07ce019408d43358b82112c2818335010e12d401f82f90bdd03be00683f50bfe181c02586210d1e03bc2348c531442141c20888f50dda304416d83dd066e0cfc27281ec81df1a3c8b7802d1222163421f91f7031203bc0dc8f191dce210c78e40efa1a23f5442190f280971884016815904d6159c2c2857f0b76189c0368303062607b42e3849701de012c3d585170cca316c2ee907703060e722eec68f22de295c2d945c782b216ec313806d035621121cec39d2482132c86745bb82b209ac2c286210d1e45bc016800d0c4e0fd4463860f062622440f6847b088e0f9c33d809300d6089c49c891119d210fc42091f70d3a1a7c0c4816b0ece06e48a145b3a1e2433c7e9807b22691636799801120190d46243826b089a05741a8812106de0e541c88618863b15fc2d9826b089a1dac0ae80690b7604841b7838f0dde0f9418e81ad035e062c6c587c68ac31704290c44f0b0a27e2281c5c108f2112a272c0690359124e2818410890701a40f643f587ea122c24b85c71d790fd612985c708950e768e98d7e87332d648cb835919210d46681882f0b760e741f38c9908f10af603588f7012621dc0d6426b938211320f6c36f129507662c681a98c02122c58e4177947616242ff822080971e5c399811a806f17f4303852f03b100b60168f570e32012c0f6868f005a3d5c01b81771a8227241fc8a73233905de025868f07e9012e0168f570e3207b4347802d1eae418c7ce80370c4e421404b9079137e406c1ae84e5024e11bc400805d0f0a042a016c1ed0d1e195c7ce803702ee06a400e800520de00b482e83992036049c241857708ae32d44c7884d10960d341a883551d8a1e943db801905360a6402591771fe20b8c188829d04d6421404f8767057a1bfa241d079143627243029085069a159c3e643998162120a016c00520de195c526804520f200b43f841a99e0614843478f0302ee00dc0d484a682ef07b432b8f9d20c605dc80d835d073241743dc88010f0a21248f280190ace15dc7f884d709aa41e4292852b09b2001424d906f19ae41fa1ccc1ed0d1e418c0bb901b06ba3e7401b8627210a1f342b3857709ae135483c8551145e301429b4177a0c605dc82e822f0d1e07b401b80191fe228ac0ac87a90ace0e6484241778d1e07b432b8037092641e40bb87bf20dd05de0028f0302ee129a249c1ed0c4e0bce4cc85dc83db1a3c0f6422d85e6147c1168d4e87eb011401b4331a48e08da019c561006603fa194c35d10ad08b6462870283db41ec11881ed20ba3e742b8865700263c0c002885e83db08c482e884f20f6195c7ce833120de13840f68e4b203507b6118905d006e0ca41988037051208c4233861f04624174831822f1f3a41ec8378657210a1d9c00c8ff102b20fd4116847b0d3e229445391dd0f26369c3f581ec87eb08c424943318462284a194c9db090508c683d86571f3a08c483784e123c641ec118906f0ac63e72118c03707ea278483d90790ae208c48318627210a1d9c0228147142e02ec198853514920ca250bc1a91fe108c600285711f3a08c480d835d0c4e1f3484243f5806e0fd40028037149a220a1fac3f513c30014441c8831e050fd6831800520f63e7431390850462406c1ae82a18aea) (ReplayFast.packedGroup 6 0xae401c82570a9a43bc16980c32199095e310801b044a2b8c302857b04ae13642798497157e112a169c01f225500e615c801b0072153431082bd22364474873912122321d9c20086b322d6089c09f869908f6007c86281f519a2315c03742bd89fa134c27e85d314ba0d0a01cc01b044a26fc31082d30b5200e48648a2d219500e64df85a918720af48b588a914da1d4c55680392246311c82242d389fa13dc12bc5ef06861cac12b42bda1da007c89242b98036420483c9069210a00b4112815320c6159c4f64253a4ca33ca118c65b12e1087e2b38058843b10fc8fb87dd0f820d3414e818b035e17820f9c65505f1074e01692308353057c24741578b4a3ff208bc6212265044e4c181172391032615484e111fa0632061c247039a07d41a681fb236d00f6313913a803f0d6400f403983a643b200fc20110e9006e00d801f20f600e4077803a8073189401e80390186433c1ae80c9226d030e05490288073433c82490f1035244da00dc0c3003e006c31280390c4e03bc08981570aea02a48b790d921aa20d48fc834d0b32435a0abc0a9204d044e36c908520364204831857506523fc48fc830d159a420a01cc625003e00ec01c8627022645bc2ba81570be2078686c883521a9055e2ba835d02ae43ec8a681a983fe497a0abc83505b243da089c1130cae197c8164113a04e17c482780c991ce265201cd0692036420483185750071030e06480ef0c4e007c00d80090c4a030c81d90c30aea197c1ae9111222a26545c28aac8193006c00f80c3012a00ec00490c30b5240ec2ba865f00a2439430d878523ba04440878d4f1a7e46ac06485a30a7a1734277886722b2055c0f983af0d51030e00d800920dd00f63128f4a803f006c00f80c30002011401e811301524742089c0a91fed03ce78c8cf321a102a632f8970807b006c00f80c3026d007e0d482470c4a00f483d801f015207340fa834d03f646c44309195235a06240d781ad05c60a4487840a98cba195c8a8401f807a06a4312907b0036000453c824703f20e9c0fa8627003e1d8c668834d06d2122c24381fb02ee3afc1bb811307c203cc05490f1236e46947a441cb86b212420d4c03d21e200f4312907b1e9645ac867917102bb0d644ca403d8036000401e41318cba04c2048c457057100f601e809114f246ca098c65f217d024601e862521ee00f432b90bd20d23c7404881b9014b1884879403d8c4e04c400d800114f2091c31280a502ee05740e6801f19a20d340898377007a13648a68e99201d04c600d80010c4e04c405280f70c4a4354840914d0af20bc417188c7201d04c6313801b001228d4052862521aa403c741914c817319744cd40a5803602940008a790c4e029412381cd03ea0d340fd81310cae46da01ec597035a00f419d80b882ef091c3ca8cb109660af2098d0851fe2202c415411d95f227fa07bc5d704a503ce1a3833d03590296313801b0002029408e86210d1e45bc1a891b115de147c1788ea4815302a416982d68153141405c907701e60dda052c627014a056400d80a901ee28ec35540a9814a1a3c00d8009146a28ec1e381ab108a304c57c8588814b1a3c313916f003600040048a350ace05640d488c705c60c4c098836f0236029405487aa826305640988ab0823b006c08e81379fe204a604a9256823b418c0048001146a159c01cc9ed0755006e00d803901df091c02284bd0c4207340fa8cd106ca351c13f837705fa072c09481ac8073006c01c803a819b17dc41a40398c4a00e489b80391fa6006c31282310072195c12381f503f6087487840398c4a03bc7ec862700361894118803901de033412381f503f6047432e8f7d21ed04768809155113e4052066c2470c4a07e40fa80cd19a2007c1b481fb001a0ddc0e582e30fc643da077c627003604740778571039a0d3457440ef803600e408e8fd10cae091c0fc80cd19a2007c1a68369001a0ddc0e582e3232e03bc7e440398036078401c411d8cae006c08e803b848e07e4668862106e20f741ef8591077200ea08ec627023a15c400d802d039a0d347be883521f5047600d811d005a3df48774039848e189401c815915f201ac259848f0bae1dba08ec02d0036091c0fc81e1019a189c668801f06d200341bb81cb05c646c44308f7d01de474c8bd8eb721d903be753851f1ff5033600280cc8037189c00d406d85520d641f88770803718940368fd320f6433c07790f1226e006c41b8296803701b489b806d003645d483d90cf22763f4c07790f105c61d9c0ff862122661e4425091b1053a44e40f3879e81df0aa41ac828f0f362a0444b406d803645d40cc811d219a03bc036802f028e18942b890d91f7643543b38ad521ae049c3e6834d05320a6c1648309026e1474561406da1b201b47fb851f16c24774726923681df047400d90cd0ae23eec8318199217a03bc01785f1135622d440a40ef823a006c8668fbb23fe430c0028f1901de00447fb411d8c4a006c08e819902ee00bc018835d004a2bb20bbc177003645d408e806d043e3f747e887871f0d087e8ba821f0ae20e4c5fb91ff002244540028f3887270e4c8ff862b1ffa00141a843938c42402a10fd12d2262401c28f89d082ef006c8ba81771fb23f747e08fd10ece0d645974177803604740cc8177005e00c40124177803645d408e8d6d21de)))) (q (q (ReplayFast.packedGroup 6 0x3d92138cf471ed63b5c32e8823063904c60368f6d01663d1c09883251b26365c0048f650c4e3ddc3b3886122d646c48d6813f05be0ee47a982f9069a0d3c1a981f903ee089c0fd82370d3606340c4847b093a09c414f828b0d4e3a9c28d8eaa85f31a3c09e91970ace0b8c2278ddb092a1794492413d906a0eba098c657064902ce312813d1ee501b605982f90262105c1d58001082e45d4254806d019248da254c0c91f7501b603689f30907001486143ab8756433220bc001082e197400287bf0c4a3f2c09e9110882f105c7e8431789063c82098c00f01660be4254813102ee3c641fa86d5002a0c5c79c4131a31e12d43128130896b01b449a44a9898a12a4007865d0012189479089f31e690c5e18b8ef68953003c7738625027a3cd217cc2f90952433c4ce88968953032425443ab86b218941d544a985f202cc866881d246d12461ac89f680db08cc03642f9816612d425489750cba12447e9862505f22c44004910a8923189405984b5095225d440e84908953189426284a905a715c416944c5816605da25ac0b3098a1894154841709ca12d220bc6250552105c89644e58c4a15c4482918523ba28146d38812898b02cc2548905230a003c7968571140a0fd225ec9f11e6508061008f18896b105c89b448b8c4a21b20e5c7670cae1a6a0adcd7f222102ce31080b30193197c0e540b3819202cc867800f1e3218948b78913236246544d589bf204d04f61548416819302cc09e86250192233c0008fd910da17dc3138605135a3f72064c0c9226644fc4368657134a412a064c2a902b6485c20b913710da413c1ad8d7103f6032220bc6571e99056e00282a915ce056c436841715be26948264417983e443a0add137226a2c7c885413d827a056c312800f1e5e3cd4773865722d646c44549195139e189c14e82ab1e723cdc2808153130a1bba0adc095001904f609e82a9001e120a09ec625001e3cbc20b8a67183e3cca064c1f719320e5449d40b3891612d431280b322de430c43087b700023eec15480c909c2028c0238888816702cc8868921121502ce25e8657098621848b591b11efa46b48bd87cf115246548e98015139e0a744818b1f00023f5c09e8f87242e189c1488fdd01661d9c8af84c503f606240d7859106ee03b4181834b01ae036c395815b0a5d13160fb879d193112f68888921092112d60078f190c4a3c846d88f371e6a195c21f916b0c4e1e6c4548f39139e0a7433884d90dda1bbc38a87550be61314195448b800a003c245449180023f62245cf19082e3df4241c0091dcd105e32b83f58c4a3cd21f8d1d305230d6c2ba8d4f12820a421e7c5170dcd0ee628f8d9886fb11841be43af8c4e3dda1d5c76d22590df6119837c8733115c88742019e6a3ccc1008284872700047e04351801e3d8a1a3cf350c9e3cca19dc00f0653005477b402d805a3e8a192c6251ee50c763108f6e85f3105c7b640cb88c2082466e8cf501950b661e7900e85af3cb40078f6a85a7003c72a8f3482ef003c7964137801e3c82098c00f1e69030e00a8b5e8077189c01c40258aee009201cc0c3003604c401c865d00760b4c00d8625007210e453581cd02ee057c08c8a30826300e421c80c30262006c31090bd21e604dc78e82d3800a1efc8724137863a41a2061c2d3026e00e432e80c285a7189401c865d026e006c31082d721aa434416987bf21850b4e004800505a63eea16bc0390cba072c09b42d3901a3c6209bc0390872006c1698625210200ec0168a6b026d0b4e31280392102418c016809505a6494c837862108ae41f462a8cf285a7189412bc00902f700b48404039807205ec8778625007205ec83c82570186195c8964257807205ec866803902f602e40e59078844b056408d417b82f6189400d8225137e095c8b7843f0f2640cc41c90bc8573049c4c042578036089412b817b057226fc31286050ace0b4c16b86570cbe438a16bc2ab087e1e6c363902f06b246aa169c2d3232a461a169c2ab108e1b1c7f789ed1fd50ae60bd8257044a006c31286050af616044fc81bf1386149406d82e322de1b3c1cc42578036089412b90f90c4a26fc0cc86210c0a159c2bd858113f213cc2698e870eaa45bc87d90bd22d622a4195875106ba21ba12bc22504ae006a112c2250035095e12b914f0c4a188430285670af616044fc84f309a63a1c3aa916f21b20d64615425784ae435c31286050ace0d6441a914a84af189431086050ace15ec2c089f90c1e13cc26985171d0e09a429287550dda0a748b7916b087e1114454879b051e0d641958ff882f7189400d9069210242140bd9063044b26fc01d417b86b228b201cc6250072089483c817b21fe440c8808da3235a1cdc15c90bf0c42095c87e82b70e2e1acc7e186350002002419942b9a1fe08049288fc30c4200244da90e682f70ae421f817b039a091c4aa42b9855647dc12b82b922a6490486d42b985562c5a12bc247183a0632112c25721ea006c12b8225217a006c312825720d20894571843f23ee45ac8b8820124a20ae40c2903911521d8481b8f930eae1d9c004874f064a16a215cc9bf0035095e312801b044a095c3128ae30572189457189bf0e3e46aa15cc2ab183d095e571908120fe4214831876706b21d5c05b81e70e9d00e601c912f0036420c11290d7228e007c87c40398c4a) (ReplayFast.packedGroup 6 0x8ee30289c90ace1dd2020c0411ead0876271870680b70a2402d417792222d020b5c62304ad0596244844e82b71aec35040b3855a1b1a02dc61d08cd010638c803d8c4a00bc0598883005f189c017805b008200f47b28f6b0c4a20947b9405b82b602a402d415b8c4a016c01e815b005d010602d80a9008200f47ae803d00b600bc0b28f52808300f40bb816b1eba016c017862514ce02ec01e80450c421fc41a8804122d622a47bb8f731ede3dd44e58767069a2e5c250416b80b600bc312803d02d505de312803d00b605dc0228f5c82ef05dc05d8439005e1fc401e85d11eee3dc47b980410aee3dd48b5875711520caa0bbc03d005e016c0b5cf6b02b73ddc7ae850f1ee5055e307866f08ea124a070c60108f1010645780c5110900f6312805b005e055c0ad801501c201040c3803c82b700f402d802f02ae197400a815b201e087486a415b88fa05dc0ad8e1d101d056e8fb910682af00f402d801502b6403c18687c1008a19741334041807a00bc02d801502ae05ac11d80e10082403c4c3914c8477016c0b291c482af005402d802f02ae4444807816506a5055e00a803d00b600bc0ad815702ee188400287c1053a025c8688f19100a0e120bbc0971fed056e02d8045007a196421c802f0fe215dc7284157812e430a01ec05b005e005401e912d200e195c18687c107e210fc14d90cd23ee011411d403d807a189c0ad80e1229a0fc480940e1913a3fda01ec9bf02ae45bc070803d061a0a6c2de834d06e60edc93781af018d03866a081571fee4354813830d05861f0406b8b9101d20a7407087831f5e3eea0b5d115130e3ff20adc331238900f680786f306fe35047f6835d08de017401e41578c0a27241988567069a469a01ec2330ece2b74580825b242100be0178f6d005e00f4017815700b6449c44b865d0daa39440b590ce805f00bc02d86271eee056c0ab8f6b0ae219743128f73106a47fc8fc834d1e8e16647ba402f8c4a056c0ab805b005e00540bb83f113de44b2017c157005e433440e90d4805f055c02d8199008a00bc00a82d9063a0c341dc417782ee403a0abc62507d2055c7b64331808a0cc21f4c05b02ae00541f4913720120fc618683f087d3055c02d913707d2011421b43e980b6055c00a865707d210de0ab90ce87d310fc8fb900913921f0411dc23b101d055e312815686630c341f442d396aa150446b844e82af189c02d80a9086e016c0ad8f771ee63d74169833102ad10de0ad805b002a1244809914d061a10dc1f8c3f1053510de18690d924e60114829848b05361f0452784368923016c00a849103c645bc4f5821d201d124602d815b002a1244198900f21aa1f044e482c5086d0cc624e830d0f822b3414d82c5086e45bc7dd843f066247dc43d4437808a0c34939823b086e06b224ecff7008a27247f68495869a2952248c05b02b600540ab900f21aa0114245904e82af056c02d8157061a122c3108297053a1244022916f21ae24b48684491a0a2412c32b892c89170c34080848b07d349cc4e48297047607d41f481ac891745bc8e390d682af0fec0ab8ff71722195c44491dd08a234fc2258fed08f6294220bc045209d0fc61a6876c87731f04133c29b0476099c407423b861a08ec1a087a28287147c0a143ab86ba04420adc15b1eca1894313805b075602a47ae43ab9ee6195c7bb8f6d00b60eac7b5857117ee20d43f08f5287573dcc7bb876700b649cc28e83ab1ea601143108009000a3d543fb8f6f1e8e334c2ed8f711a6e049c3598ac487573ddc7b6805b05a7195c5fb8575008a3d520adc6250c42189c0ad4177903a401a0adc15b02ee4444884881d221505de0ad805b02ee0b4c89b91270082433a169c2d306a702a486a42d3903a27ac866417782b6016c0bb9137224e44ec23e8e55046e00c41138b5482ef00140ad82d302ed0c7632b82018cba44b20b5c0450061056e02d816b2222442c0ad89eb2185056e888815b23a644543b392730a3a003c7909273002a3ff44818045000240ec6698575024e353c561851712561fba0b5c16b000a003c79c416b800a05ac8b7843f22d647dc454820102260c7489f8f350fb6435218ec755143e0caa100c00f040105ae002831d15ce10fc67491f7108205ac89f8f3502f245120b5c00f0ece2b9c7998f3102d6100402f8698863b016c939831d0fee485c1b5877e85b30b648034113a3921b3408943518cba195c7bd434f8ca23b72196c65f09210c763128a44853f1a24477892882bb197c0ae427185561b1a0e9c1fb069a35c209ec57723c902ce000817a80b7016c0e9800100b6220a036d0e521f2170c879405b80da3d8c02d862521de43dc92180050bf2439202dc06d1ec6016c000924280b702cc245806d1ec640cc7e080b3024e189431390f721f62e443c286050ace043402e805b046d02ce09e8001016504f60368fc121e23d8c09e90ef001e3c743128d35065a13844bd413d80da3f0487880b30c4a43dc002856321c904c68ee8eb6816701b478e835100db01b4138806d026202cc09e8f6b0cba00243df8f64816701b40598f46827b04c44df806d02623d541ad86251ee618142b3813c8187030c7a9413180da04c414f827085f31d948ca83f0853f18947b986571efa2532098c06d026209c60648f5c826301b409882711eda01b47b5800913de)) (q (ReplayFast.packedGroup 6 0x1ca413783d4841b025c04082cd0a2606641d2800305320d941af827b025601541bb820d24c209dc141858c84f70b3414c88bf070e09bc285860717bd07c6160827b1951025e00188dd0102025c109924d0a760b040cb8339052d025e00185d1012e001c0f883b90f66122400b8013069d1226430861b22f6477475b848885a70ad440b8dd116aa08341e08377140e496c17f88210b0a0b4a1dcc08103e2001c2e8809711921394430861b22f6477475b895883e307c42ed83b883e302042e880970bb617740f882b50a9a093c6f281f506ca08341bb849f8582127a0f8c1f1002645ac8fe85630bc23cf45258f3e8bc30fec404870f0e91158e82384570ac517762e885db002600644a189c51de5176e02280808b1b351c20645638692411a090c36b024107c60098f3b1e860cc477e4081810207c22a7c48d11b90fa6311861d0c2904e6003895881030fa41668139000622fc14c834d0102158a248caeb0c0e0882040c299076a188c30e8387072a0dcc46e854f1c3234f42468081056632242328b1a87d3000c1f44489802e004c76743e987d21244586858d0026237479a8f37091226c477d458d8016237a2b1c0130ac50fa609c8097161a23740ecc54f1c3234f42ab85ad13ca07620c9cda71b02444a09cc193219a064c003800312d20fa48ff819302710fa60c9800b000624fa0c9c0070bb6064c001895a8327002c2c685db0bba0b342f084e1117e0a64001834d076a1794930833907d2250c03f81928bcb163400585db0bba22fc1668299076a000c009894314ee47bc10b8f3c8327064c82345e1812e000c4b545dd800625922edc1810bb624320c9c9f50326350a2edc5d10ac212422ebc0031191174600585cd8006237a2c6c491001616342e1c01300063cb22c6c0070b1a15847618fda8b7f13843e2458d800e3f2c10e91128923000c04b88c8879313ac5b28997226504e686780978272073c04b836b102e36fc1e48377000608348d4858b11b9025e09c89bf012d02fe0c99260812f002c8ba80bf012e07c600188f8812f04e404b82cd05320d9c00181cf029a29dc10b837724c209dc4fa88dc829b000c5864097800604e40e7800711be2c343d4814d225e3cdc8a7845704a6450430e914b045e025c3b385bf1ee905363d480170c360b748c284911fa23cb48988f6b09d62ad46a68a2b22520d342b3861d106a44b205fc0030272073c0f891750016001c2e184d51b92159c05f90c3219a3eec4ee90d6817f04e42e184d50ace073c0f88dc922ea002c0038b0d0ba202fc897814d228d02fe2e8858d0c3645ac275918522e217346a6834d017e356c89545d1a212443c39d91128b8713648ba800b0272001c58685c30b9b005c24e8f648b8728ac0ac874d1289167622d886122d6460c44a91710b3916fe5158d4d0ace16fa0e7c2c71bf1064e0c981cf1bf20dda09cc00b0271150643087b72371147618580de827304e4131c01300063bea0dac20d039e498209cc003000e04e40da88df04c6256428e86830c0a004c58685411e6d14760098f370cba1472131c0070b863f6c1668299056a0d941fc82628b8f2ab44ab45c38c3a171c341861d00263cdc18e851d8f6a21720dac0070d9e147421888df0b863b9c7ea841b036a17347e889c90c0a0fe41578b6f0bea084c1d2898d0d0e0b0413dc27b1211173632e857722f9170e27589c50d062724302834d0ace47948f388dd0f9e0a7402183a515ce45aa28ec0070c3a237c2e18fd90cae45ac00c91fd1f0e015c7ee87670a3a3f444e48a6f0c09170e30e84eb0b86171e4e48605069a159c8f280130f9e3cd432b916a8b871a0c22b865d0aee45fa131d261041a084c13182d48b831a9461e4139800604e22a0c0570ef504e647c88c10a82170400c822f000e0664009868f1e6e3b9c77b8127059a04e402b82991e720dfc3708767150917060cc80131e6e3cd445f82cd05320ed41b983e707ca0e440a5861d03bd150646f89b10026001c7738f3511ba150422884571a7a3cb22ddc4d5124628c228ac51509ad16ce1b3829a8b53335c529814c8983000c26045a5a2d6186c8fe82dd0921168e0058f208b2f14b44a2458d9fae1cec7e845798ca22f2c50e454f891a34f470c82bd112101d62b88d80809b153c22d8711044e01d402644c18026130478e456188ae15822b1d15d1e691586270870506a5150655584eb17d114762bb8cb48a0b1414225451b912212e41f5450588ca2242281c4e123dd13d643f8881089513be00c865d200d139621b804315cd13163288657203113060d088f8829f1b140a784c0896b194432b912288fb11f488843b980260ee400b8ed306623b72053cca90d92324c30480a71a1d09f6039827d00d50b662c581f905b207d2099c92702b2089409985890baa1aac07b44a985ba4614248449d99ae3dc2248c457111a02fa245c01300063c72244c65b23f2214c8ae44759ee20cc47aa44378cba10da12fc65104bd11be607884a886f194489543f18226338c1f38508865b0aac19643e980260ee600b8ed886a715c4349435186b2356a198c45b0fb10cae12686ae85b308341b483768587189485c41c787ca13d20e2c1c5038d0af63078a2484cf10ec45541678c12059a12dc003007900ee01d803c807300e401e402f830200ba00dc01b0079095e30e86230579) (q (ReplayFast.packedGroup 6 0x47742618663067214d40aa883b0996136c26e85670ad6113c2268ddb08f6178c22881dd24ce271c3b385f30d32267c31685ea867333a442091b105f2408485b850502b211ec6c4827c859f000413cc8b91eb109de00a8ff280b33eb402c90b4845f060401c9162841b2b6480341b58dc613cc216417f94ee14ea08ec11d087e07fc1f14139891a01ca08ec0630102047483d80630272052c0b1c0011091053626f8ae4829701040bd91d51f3904e603190790ac2243208ec0630102066408e843908ce004c78180010295047603187bf20f1037640087e90fe9020604088a1010224da055c46d0d7902064a980810272058c06e80ab222a04748858e190ace05342ab822722d222c20a6cbf71ff902ae05580dd84164442055c11d03c6018c1df812b06220db42ab85bd029a02ac12182550182037208ed10b03c606648848571036a44543c38ffd02fe444411786f922b640ec1a68159124e089408e85b107d621142c482790baa147412c41d78b7a0a6c06f83c702c20dca0dac17f222206d41df417f8ff61874886416380c604e4837414d886623941b94139810204e40b1817f000a24f4002814c82ff0014004895900262c343418037004a3bea01bc159006d05360ec8b0c8273001409c81e3161a04ac188836d029a0b241dd83730866312425f4139800a018c00481e3161a0376095836d01ba04e20b7cde70d42187c3118a1482af0014586414d800a283209cc38f13210376095836d02b20e3c40340818272020487284630012018c06e87f1029a43bc0128fc081bb002407b91be810304e406e81570101034e4fc857b0935026628082cf0132034c00089190dd9055e23181e302ae187400480050fbe03dc5864157910a22bc2ea84fd000a066431481570b1e103c2d7863f0dd1055e2ea84fd0012018c0cc897d02fe183c33785250aaa055c500848f09261ba433e882f0c9a0c840eb816f04ee38546ec807082ff17541f08537057a1af20b1c0050263004c09841398272058c875843f23ee018c83381ff1736218c7df80011e35058e09c8005029a002421f91f703fe218c336818c829b018c8344139827202060548080827300140098009026210fc8fb896712b103de0028a2b02b203dc2be8945099a14941f082bd160a1042098c0631e050376098813921ca04c409c80dc829718740bd413988c6001400480630272188c0bd90f703061f5209cc057161904c609880dd21c904c60048005161a1e9c296887d02c605fc0ac8b3a81bb015c1df4081a0de018e00188dd027208340cc8081026205340ef80070672187c10981f503ee07441db831b0006002c11e858b006a0f4c0a583631a1e1a1c323846b20ee32bc5608d750bfe018c06e8b0c8673000c46e814d041a084c0988003033202040fa81f7076e102c11e915f06ee0b440cb83450672239458641df8426000c0fb89bf12760f9c1f28a910ebe052c375864103bd098e1c091be829b000c0038959074a05341cc801308aa0bbc1ea8c4b04c511560018f388733174409c89bf0026000c46485031e650b660ac878d04fa252c16c81ef03a1053600586230c3e0e64886913f227a23fc0a684e122650e6609c820d0262002c31183a508aa158c1cc858d221e44d44f3904c8b1b163457384610c36335c16e84e1000626a22c6d1112076442c468857986b6049c2ba88308ac723b44508ae719ae005c2708f6c88ab174422a814da3de13643d3814c87330e640fa81f7049608f41b1837705a21c943758d310ed50e66108839905b11506225844d0af6125a205c1f5071608f420544c1800e3f5a097c65d025d04e6260813883a30b440e8819689db0bbc74644c18b86002c2e68457098219742df85d6898319743d8440b87ca077c0a5439985a21c9416a4139800e04e21a7c5170ace124209cc00312b104c60018139041a04c400188f1042607dc1a6800b0102158a098c081069e08341cc800b026213048a3413189c6150409886cb0b1a40ea098c2ad09c6102c2bc910f15ce13b4098861a8a83150487244c1a22613847de88ff002e452c2468f74881732e42bc88ec87730d140cb423f842607dc0fa823f00f213041c58d2921c101e603c886c847f084c0b289fd047e181c205915f0a1234a4343439987320ee22b1c8df01c6236203cc58717d601e42054541a3de43d2071c4eb055a038a1ccc20d01020e642a085db09d643c415688ff0ac644d22edc4e50a830e64347834f041a174427583a5055a158c27589bf0b1a2b9c2a0458da3de4132260c44f042607d40fb86e5055e08f4672439989820e64009854d80063cd21ccc4eb069e08342458399055a15342b1c2131b52038a2a6c4eb23de23b211fc21303ea0e2c001823f07ca2a443e944e58016442a260c34f041a002c88888a10917000c02141658b020592071c0e3051e1d5440a88a31a1d12260018f2e88ab004c1eac0031e650d3e2e1834f0773004c0018f36869f0e9410682ad069e084c0fb834d051e465432e91b0869f002c21b801300060d3a1d2c08109150e660408e76869f3c8479984551e6d0b0622d8398841b020426041039966040a0dac98b06d9025e16082cd117e0a6413d870b07aa09bc3754081812e0b34040820d036a0d3c10992611bee0a640e88594869f025c1068081058306d416688bf05320d941af83771792) (ReplayFast.packedGroup 6 0x1482244a780060d1a0e4c04303910ff603190aa870b3cd432c8f2c83a70aac0e941c9870a3b520a1c2a903a5016e8ba916f0c3a016c311916e80b745bc8c6865f1e32197c082805b00c6418c86890d9217a0ff4489405b8872050c32f810500c6066402d8001003245b47dd90d121b230144fe852509a61364279883f21ad050e0e483fb028645ba0e4c65f11f604168f08178811f006c01e86050af616044fc81bf0cde189422386210392023c082803e83931a14344839f03910eee189821683b70ab47d641b19e1e068600290a082f3197c847409d807603bc01e4081828605e44bc8143000a189430e817900c6076c0d08081036205341dd8f2d0ae2197456a91070e0e3cdc8fb809d03150eee0098178829b06cc0a641b1826205e2040c17900c602040208f0303b2129a040c081028605e4474854f18a502060bc814307f606c41dd865500f602021ddc25f1e3106c60bc82bb11b905e630e862503620eec0bc90af2162147478781b9001e30547ac82bb211d1476002814282f30eec312861d0362050c85790b121562bf48fb800502f23c3a0e9cde503a61c0227dc65314f90eee1dd862520b90e1631288b883630eec0d081430c3a1894857905d09f642ac88391f70e0e00247d681b1000a3c3c0ed81b9013a0e1227dc625028613762348d3d083b0b3c7ac43bb8016050a10ec00f1eb106c67d6821d2169068631290ad117a050a0a6c1b11e61052e1af83650a61050e0a18063029a004c0d0906f20f63c0c000814a8343050c0a6801703423d941eb82bb218506860d080170c3a0f5c1dd82bb0c86068400980170576104c73d84e11f7a38d435691f7171e07d21ddc01711f23d7424680011f7a3eea0d0c8b305760f5c867414d8286018c30e81a1226622cc83d912703660f5c883814d219d06860a183bb03c645d40d0811c8777188c1dd84dd0c3a10744f7912889bb27bc898441d8776050c00b806313de41e48668f6b0d0637941a680011fa213841fe807f21de011482343bb8286005c031861d20de44347b2910903660f5c88390c3029b47dc5c787008287050c471814d0c4a4284312861d215e197c1dd85670ae242ac226845104a63c3c0008c0b1f590eee85791b123a6369c7d68007077641720a1c8e30c46189434790a1216e423c0a18f591bca0aec1a690ab138a107432e8fa48287238c31290a1029a050c4f790aa8287189431190b72142423c30e90af09f6137484a89c906ca0d341af81431fe629dc29890b104f6194456f905c89bb137485045019f5a000445c44fb8c4a423c850868f083a137645c800100063eb4490905c883b20f484a8045211d0aee1278de5091a38642ab8dce829b05344718625029a428485a82bb083a10f6003905c883b137c3128623216e18748578a391831053615d814d0767000446f414d829a0aec00088f0829b0aec1d9841d1d86188c347843d2262005c0a68946887b137c30b895f002e0534209441d91aa0aea1ebc1a10a090ece30e85b68577189415d80631f5a189415d8063216a189415d8063215a189430e862305760ecc03188d30a2242bc85b871707ae055420e9095055a27a4413874b19fd107603190af216e1c5c24f860b000642bc2188f0f083633ea1ebc717083a14fc171829d055a0a5c84a43b380c6428215dc61d087a0aec837910b221a3f2c26e9112857710f41eb84fb09d6140428e8707056e13ac3118529036620fc1d982bb0c9244c2294c61d22520534445451d80820534275870720f1140627d907b0c46187428091328a0b197c08e450189d620fc89d44fba272420c30e914109c2188c8a783fd21f202a486b8045139241441a6807e87af3f6c7e98f9d0c3a3f543118fdd03660f5c7e080a91f7601147ca8017138a3d1c0a68fd089bb0adc27181b3173a0ecc3f391ad0ed2218439f86de887b188c30e862511a642b482e90a1215e42dc85a8fad056e1c5c67f8bdb0dba159c21e8451089a42aa26dc15320b913367f984bf80223c3a24dc2771eb110b63718a0f09f610b41f04445889a34e4225442d871214a21eacaa10899054e0a9862707a9102e72f901087ab42541d2c15322c60e947a682a905563eb485a800921420eee31c8c18874b187c85743999fe600440028f0e845f27bc8564153830200e484a8153030200e48558181007208bc32c90b2851713f426988af0a4a0a2c236810685171044212863b0a721d74342422f830200e4145822e870300247d642cf800a22e2117c153045e060401c90ab21421efc856422f830200e40a990ab13de42820a9c181007242540c08039216608bc0c0803902a60a2e004834482a7060401c90b7030200e41178345045e060401c82cf070208bc0c08039087e47dc1d28f4d215a42d449981530a2e159c753828b10690e0685890a10cce42d47a6829d214223fc230820909b23a84443433998a6164c504864b14850b3e1678181007208bc1c0818100720b3c19c822f087e1e6c1cc8fad215a21b44d59020873308bc0c08039087e47dc1d282cf06723eb485690b50552299452d8ff2859f0ce40c08039045e42dc0c08039087e47dc1d282cf215a0e6485a43a5855619a48d54399926614045328517088a3fca1c0cf7d1f710ce60c08039067208bc1a2cf7d1f590ce60c08039045e42cc00490a1059e000467488410c36))))) (q (q (q (ReplayFast.packedGroup 6 0x18847ac916b11520a2408e83af083e12d411d84a2896b18747b044a3883e0ebc19282cb04e6128c0788f7e883f0ebc4a48272875f0ebc20f8f6b006a09cc19282cb0c423d64144811d1eba128e4e4860504920abc35f84650d09107e01a828904e618847ac811d1f023de42878f5e875f00d4192916b11520a2413986211eb204747ba8f6b047618c2192c325083e3d6413984b50c3a2724302834d0ace0eba250c377179228a21d7c8ad106a223a192c4b5008a0b2c00187f1059600147b289c51ed50b2e16588dd1eb10c3e504840e85971884139c2cb1eb223740028272859700f40058273806a09cc7ac841f1eea3d947b782cb05c60c3c7bb84a10ece0c92165c41f1eea00f414b8003053a0b2c76b8f4709d6128c1d7441f807a12d44ec88be84e709cc7b280351ede018c02081990f021ad44c387bf15be3dac7b8841f0c5109ce01a828904e5132e44284fd00123a1c3ef882f04520dac55e44b5806a0a241378f5904e704747ae426f807a188413d88bf059a09cc18482990dd61bb41b9875f04dd0d2e1ba8a32863b3d8c7aa80631eb2188401a800b06b646c4001810509b21b4c26a427b917e0b346fc8621061e0c2413d81c50f410b9618688be840300d43c84179806a0d3414c829b053a0b8c36d873d0941052e01a8f650b4a3daa082c0351dae3d9455a8f6e817300d4359820508c22bd201ac035002602e418e82e4817304140bc814b0172080401a801d0e02084c0064105806a004c082431d8c4a05e215ac24703e905e60bc831c82c334ec1a5414b829619740bc90ab23c2001c04e40b982f2052c0b080b9056a2a7a0b0c14b02f218940b042b580160272067c525019d05e625a8625056a00d40098178896b0ad48b743f1884e0fc215ac2b5096913160fc8c210b2912d625a814b22c512d6100826701390ee6009821c856b189415a40df81ae037c53183410771129e005801a8917350c4db43bb86060eea1b4c5b906d112162ac850c886f0dc413f883287e700ec511803c870b0e6c34586870c4a324a1bcc33724910dc64228d2f10650d1e23c84448657118489a42e5843a00d215ac0350296007413ec04304f108060a5820115cd093672782b5087617a20a5c013006b197401a405b87ba016a0a1c14b0499016e17f80ed0a8900d601a805b028642aa126c1f703f2085412640358286018c01a8e6682c31974855405b8286016c04e80030c4a0e120a1c14304fa0b947874143800605840a1808084fb050c02d801b04ce000c312834684cf393c667821303ea07dc31081c907a6070c0cb82d1014d07261098c951a1d050e0a1862502860b9402d81c9000600d413382e5028605944fe8f5905ca09f413b426785ca050c100c6250ca242c20a1c2e50286129c17281430402016c109800703ea07dc03c83b706e22a441ca81971a1e1a1c232863d18790806172805b13920fe41b282010286099c6c7898d042607c60cb926103e1080602d82e50c4a08040788f0e8403016c245820081e318142c089c906be0fe4124860f090a18bc1f984b9096e00fc1bc80fb0c4603c4195437986be261c076832b9cb60caa124c60504920de41c442e580c600d432882e511d9107e0b289fd0c1e09241bc42e580c6058417280350d6a02040b289fd04fb26fc13e441388263d1a1dac017082639ea1d2c1f519361a1a1bcc3f90cde06fc01f4369883e112a174c46909e21042172c063006a2372146ca9105b509f6292891682c300d40a18657111d050e02d809d22c5021e14483a4806b00d418e8087006a13bc32e805b006a0274855408780b61c040fd824f19a2379401a8201010e0da4419815904fe0ddc13e80ed11ca0b8c000828d0cba41e43f18fd0810f016c1278cd11bca08041b8816104fa016c6f28201049e33441b88161076a00d4074808705ca19740a1907885cb00d4100828d8cba43ba043c437006b080402d803500fb32e46f2824f091a334409c837102c2180a01ac6570aae3f6432b84b52102155c29f85310402016c15481530032132c262899919a60e8c28e81270c0a0a342c0857b05c60bbc17482e5075a2bc41c48541092e021c25b806f0b1600d41bc8a95151a246c03e8a928a3b194482a44cb8032001488884cb0a3a2664827451d937e3fba265c0190996299480744cb855226ac40a87831af6452a25ac6572102195c2ab8fd900b6027429886570a7e155c100854f226e00644908803120a21942bc851d000a12d48018ebf15d6159c2c284cb13f2145c29389de8aaf0004298454f82a6417a29fc657040243da298c6570a7e016a100c05b0cae0804298853f80863cd2298c2010cae016c04e85350a7e30148598ae70efa034c00c8531201d14fe02d82010a6a000432b90811fb2016c1008535000a195c89b911100b6080429a86570a9e14fc0fc454f8402016c2708e3523ee14d432b823d049614fc0fb877f03f649448a5453f89c2016c1a6836b00fe413a29accb90576093c70c848d02ca18340378c590efa14c44fe420180b60274100865d0a6908061008001086f19747e842018cae080402d865d013a42ac32e805b1bca0dac823853f0e0207ec1a68127003210dc83c90070a760bfc0768a7701ae44bc0a0925112e6042a29fc65d00b6027429ac6831e2114c617f8af0843f379c234821e8a5307d40a481f68a3b) (ReplayFast.packedGroup 6 0x14944578c3f0562163c28d88b91eb9019607e803308c62214032852b0a4a22bc61f82b10b1e146c46e827880cb03f41fd800906b2019423f40fd815600ea032c0fd00ca0c5a07ec065160d00ce055800b007600ca06bc5cd0ffd00ce44284fd0822154c45785d50ace0014005846301aa02ac00480fd0a6e046c21285390b5e25f46e086e90dde1fc401986f7053a0b6c6f183db0d1a0c6c06b8141025a059c855909b13ae422a096c6c706b6323208dc885115e175427e84110aa603f429b84630ba605b43ef81bd07d624dc27e88af01fa118c3ef8885082205b42ea85530a6e174c0de83eb083903f644284fd082222bc2ea8567000a035405587a701fa25f41f781bd02322c3484783590b9a1ffc13b80c3123a1dc208ccb0d212903f644284fd0822154c45785d508c6163c07e85af0e4103de28290be81ab03dc06a81190156002c01c84da81ef035408c80ab09fa0024312861d04ae22142e9811b001622bc2ea812d0822154c29c8537040e03dc0fd804102af18ec100412d910a046430e84fd1d0e22bc2ea800504ae174c312846d07960f8438085250819035644280d504ae187408c84fd1d0e174c45785d5126e3794380824f1a3a0f2c33f83ef0d5d046e231861d02321f7a06ac0d50332055c08d812d09fa134c292852b00c602ac004897d07c217bc21287290822348411140d582ae118c27e84d30a56002403180ab01aa3704111c28d0ddd04b608c828b0c51046e314811989fa0024311800b02f600143d380ab161a054a07ec4fd115e1ff439c40d586f622ba060c75f105102ae06a80ab13f6011407e40ab81aa030405582c5059213f42698e870ba6142c504877d0995035606084fd09aa02ac164856709a61754005800501aa189c74385d30a16282407e83f30a6e19bc208845102321f5c8f841198fae401a06ac46301aa03f606084fd09aa134c2ea80050fbe103c2c784770869035614480ef09fa001406a87a7051203f428284cc81fb38347fb40d589fa135400480ab0592088c19084d301fa0a6c70a80d5023503f606084fd09a63a1c3aa80ab058a13542b385d500160014004834d01fa046407f866f0822114428488db230a110a07fce390a6d030627e84d5001202ac164829d0ace134c00582890c420304303866f0aaa104437484510a16118c30e830f0cfa05ec022864d035e03bc237844281df42ac28290cc8183188430f80ef01560b1427e84d50ace134c2ea800b000a002429b80ff08c610cc06082690536035c1a68141023204b46ec87f10c3a14ec0bd84fb02221f2c3d280130d0645e47994269815613f4269861f09aa175429b800908c60b24111800b01fa035408d85d882cf141447c40ef81de18f2055c4fd09aa134c37786ed05320a5c0b3855504d20acc19e870d0156185231ec0050012002c76f863d013a02a4771463d801200144ac8ee081df002c0048f9d00263eb401e80ef01523eea31dcfad0552425227dd0ab21623eb427d905c8c7307ec6e846378a0a425231ac28f21c918b626f85a48c57002c850453fa11e3c3c29f8d3d08a2187412990ae8a7f18142b385870a7e0d74810453fa16620d485b8057116d057e22b853e8247160c0af81228c3707fc3054035806a3d321a2c0350689037601a80dc8c3300d43354617806a27a2305c0352325180e01a885c84a700d412943c9806a0f222d4c0350b5117e601a8af28b3b00d42ce45f5806a2ad22f6c0350c710f4601a83d08bd700d44e543e3806a0f8a2f4c0350d21179601a8b648bc700d43df45e1806a1c6a2eec03517b5176e01a8cb48a6700d429940c7806a031a2ebc0351705174601a871c8b9b00d46ab45c3806a47e22dfc03515bd16e601a8c0c8b6f00d46a945b3806a2b522d8c035110d169601a88888b2b00d45ac458d806a475a2c4c0351075161601a91b08ad700d48b54563806a466a2acc0350cf1110e01a84428aaf00d433a454f806a19da284c0350ea113de01a874e89d300d434f44dd806a1a620f5c03503d507a601a81e887e300d48cb43d9806a47621cfc035238104be2b88879025d056e01a8f7c822713dc2348a0902b618ac26e81130a120f9c1cf867b0d11056e0ad82e994ce282423484f71606164c35083e107e20ba20adc469000a28240ad8d3d07b112760ff8c8e847708ec84a43cf806a3572074c49d028203a435582e3079d12766ee87ad1cad10fe1558200875f00d421f436f89d60eba0bac3b702ea0dba1dec30106ed0c760fd820084e70ef42d9425b806a3db40a5825b04e63d9418e8f7509be127218ec03d05ca030a139c00b0079052e2a782731eea00f408e831d001626fc0a585568783086410b84e9146e06b41e083191295155e1398f75007a153c08e831d1eba084c0fa8993034e0b440cb454f84b600f40058007020b188408245278c4e071645f81c506121e82139c03d04e6001c7a342738c42189c7bb8095007a149c7b182730006002c0824527806a46c43b48f6f055a43742934545806a1d1c31b41059eda3d1c7b284e1020914fe01a92668a6300d4674452780163d9228ed1ad0a1f00d443044ef89c2107a25ad1dd05ba489a251c0350c35107e01a8670833f00d40cf43af855a2a9a165c11d137e0c7208ec11d130e189c35a8f58823b04741658325800a3d9208ec0350f7e00d41928f7504e6)) (q (ReplayFast.packedGroup 6 0x188c30384f302ca18742698e850bdd021e043806900a2038430280978b0e4082043c07900d201440708027010e42d40198605001a159c04b8fad024e42541ad88310945025e4e4835f012d021e03c806900a203840138585232a079c7d680b3047642c203cc079000201a4028827c80f301a4028802701c201e430289c90132159c1a690b5015e42c203cc06900a24254043843c804f01a402890ad00d201444df902100d2014403c909500d2014403c80270c0a159c4df89c914ea0d347ac8d41002a038c13b88b924ba42dc07887cd2165038e03c8027137e29d46a089c9069a01a402880990c0a159c7c18a7724ba050c0d3407981c60a2425182dd00f207ec08381f7137e0e2c1ca8a91095501e603c806900a2080421f829d216a18142c0816513fa021a0b2c4f30dda1554269407980f201a4028905c804f041c034805100f24174100829d004e188c30f823f041e08540a9813993920d941de8296804f041c0348051216a01e482e8201053a0ebc8fb92510312063c0e5816513fa077c4df89c902860a5c0e382ff047e009c6be81ef027203c20efc3af23ee06240f888e100023c2a0e5c06900a218a20c7c10700d2014485a80e300f24174100858503ce18740c7844b089e11442b385a50dae14241a681de831f063c083806900a242d41d791f700f2417430e92510a62210413386b1055e2fac226856703960d3415a81a7088a15040e3877c856b427c41a909c839701a402889c903f2089c0e5426784ce0abe223860484cf1a8c226418f88ca1afc3518dda820f01a402890b501c614c4420858503ce0ebc3cd81fb03ea07dc113834d076e084422884650b4a17e426c82670dc6187426984d5137e145c0838567055e142434386d10dae1ac4360825d051e072c3be81c7031d072e84f81cb2139099e0fd823e84230844226423f83ee07d43028211055e11942e08686842328440fb41f1875e47dc100925105563ea20efc9c902a5069e7dc88351f69063e7dc85f31f69038e03480510226428203cc06900a2084c00581f503ee001c07080e303be42d411f861d00f20e2c1ca8d0f08a242840bec5f91f59038e10981f703ea0fe40f840e180d242b4028c09d04ce1894310809d0006393c071805102fa26fc070417d89ea023416584ff1eea143c44a8f711c921d5c2a789a10aad014604e805110da063a071d133013a000c005910b09460b7419589a881c302740018e4f02f901a603484c30036393c1338625034e038c19d80e1056a07360c882110b220dda071c1a70986006c0718343049a070c7b28247039a06b41a682e307e243921a1c1a70986006c00180e3026d069e26184a681c7038c261801b000e0fec13381a70c4a28f42bf83470c1e14342b386270c420d0c56b858c834f130c00d80e30676070c1268247039a06b4003834d05c6128c1f882dd23ba3adc7e040e38986006c727800301c605f615a8247032208442c881ad06ee0c0c1d38d47090e024a071c6250986006c0c781a707f60382034c3450a1e45ec03484a323ba3adc2c281e701c60dac1a6841f09b2137c85a90210aea14243aa817d1f59038e07189c9212901a603490a100123eb402289c920420d34169c575044101a6034905d01c6130c84981530576107203fc04508d2379c1ea86090b561d742228dc10ef901a600590a1068a001c7d68fbd00fe40845aa82d300d2205a03fc0071f5a13842ba807f23d60d3492682d8868b038c84a42d988c242c2071c345001642841a280031e1e00447f980071f5a138445c8f5923de17d485890af249a0d3407190b505b2279c81043458512130c82e815305763d6445c800106890fbe043905c87d71ad424d42f585ea14120e3c607038d0f6e2d0809c84ef005c13b425b823a096a1e5c2890a090f06003809900350ec601c89de846f08dc37e88348733003c0a5437b8036417219dc74306c61682199c35724950c8600191d0861f41ec03190ac85c3216428742db981e143a164c06913ca113a15ec04102f60aec831422184424792158c3b122250a2e0c0803a82d705ac01c426985521652061c33b0185095e77585f91e89088e30f90b684431f3c2b541a784260ad40a5418f80160144310862504ce08840e185a1044628f4159857b068e183c12b86270c2a069c375818f03e9095e11081c30b420d34001824d0302003c9298f1d0ac63cda111c2670c4a002c02880e08443093411181fb04ce189400582210c42000c0078f311e6637b479a424f8b6a26f2111c38b1522065a070ca3d147e112c91f85ad01c108860018136843b07ec30542078aee1f32084c519021213520e8c1d10f4e0e620e8c00909e2001478788b70a5a3c3c110821c837b187c842415fa1e64394877833302bd05b681f83c1032d059e0078f3508823c82096d113221a3f2c88586172229046e8568119a3fe01da07ec82d211d03de17188e481ab020431440bf8d161a1c25b8cc4815700241704077800e3eb2032c1d106ce02fa019c00b00ca118c06a80ab01fa00cc07b9096806700cc231888509fa01dc207854709a901de07e80650066114444280d50156001445785670886212c3d281190a4a041c23682bd0082046c7858f59093a01da08dc06501aa02ac28290bc80cb001400580d501fa019408d8b0d211d046e03280fd0066118c44280d50a56) (q (ReplayFast.packedGroup 6 0x27e2c291d30a1e45ec7908eb704ad0276396864c811b06fc17f852501b5022630786050af60224078408b82b600b60458fd1005a027c0468fd9004e15ac2c287cf232a474c00980c5013a03347cb82911f910336062856b11523e542ba85f7155903167ee8027076a009c062815922c903163c6894b069a20d42b3826a813f02340168fd9008a3e547ee857501c102767ca8f87045a3f72046c0151fa5022e00a8fd3004e27bc0098fcb000a0c5a042c5710bb500b604e861f1fa9005604f8fcb011a031401680ed019a181405180150c3e3fa200ac57b0c3e3f2477889c906ca0d7c04283ed14ee12847c7850b002a29d47a7408593920d7c1b285870c3e15ec0138377010a3e3c2b28389011602f4078c23d092e01ba042c0bb002a02147a740ed805a03343028587014602747f18eed1f8a3f9402a89c900ae0d941af8f8b010a391a062c6050ace02747ec80c501c320d4068c34d1391033604e8289018b3f547ec86050c3e159c2c380cd1fb900b604f8027013a018c0168585232a3f547ec8fcb0bc63f440628fc105da09c47c380871f2903162b588a90c0a27242b3834d0b8d02f600b811c814f143c8d6820908c247bc0c686d70b6100a624b80288147004c013409f92ee009a04ec02700c600b40d980190a1e46b40c58189053a07ec04e809f1f0e04ac7e98fd91fba37440fb84951f29027e01380191f0e009c031802d0366143c8d6818b031207ec04e85310fda16148e991950ad61f3c7e98e7b12b23f647e08291000a3e547e58b1f1fae457c0fa858b044e03b407b81a2813b0a7401385310fda143c8d680190366018c73d89591f0e00146c58fcb1fae07d411381a305c60a5c0c18a65011b178c7e8405989a6031426a402780b20274013808d013e028c0cb838f07b5028e02c802707b6016405381a5048e027404f808d004e000c05183630186037c3d18a471661029e668809f811a009c02c809d1c9e0ddc12281f4811b009c02c809d1c9e0732013c0a7013e0164312809d0006002c0518e4f004e0f9431080e1032a02f40b280d1048e06ac04680c301e20f8416a852b189e036a078c9bb09f22a1a068c09d01c2065405e8059014e070c0d6833d05a902f604e800b00b2189431381c307ba027c00180a3004e02f40d68303018603440ee8cb100de06a46a340d18c02183c13a40bd814e027400580590c4a18840708195013e0f9431381c30006028c013824703de030c18180f1017a03444a582d7094646140b3847481e3058406d40e180b2027431081c301c2000c0058027032e0a740fb834d075e1e6c147815e814f0164312809d1c9e029a04fc0e100b2189404e8e4f013e029e3108213039207d40fb83d30386065c168809d042601643108e4f014d038602c824d0139027e086810701e20274005809f0b4e003c4f88f66813f043408380f1013a002c008809f1ffe27c4800409f80b2091c086809d1c9e189407086c501e2027c001800b004e29a43138371078a43940979043224a448c1ad8206825f40f40a3813d025e444209ec331208104be35982351aa21a5c626410d81e2027400580272211041e078809d0006002c0138f231e4a27c479440f1813e0274001800b004e03c407081071e7a140c79d410789460b740838f41132e3442083c4e10fa21d242d240f180b203c4310809f004e041c25182dd224e44d43e19132820f0164310862509c20044083900b201a206c807410780b2027412380031c9e009c1b880310b1903c602c809d0006002c051800f0209027e02c8621013a002c0518fcb0146009c04e800b0006027c0c08fd509460b7422b8cf324a5027e7ef8fcd1fc2027c77440e18c42016205ec1bf1195028e003809c811b11cc0468431029d027604e8058813f118412940698efa0f741f683e51b7e0b1451484a1069a0cf43aa86ed09b216da02ec47b0469016602e8027013e01a485080590146408202cc0692142002c01390ab00ba42b42b88059013e13ea02cc0692142002c82e805d004e02f40a3809f1f5a408409390ab215a15cc02c8cd3000a3c3c1dc80111fe6038409e8aa50f9e20446b0817f2129038603490a1000a3c3c0088ff3077202f48108059069a0d6c0fb81f9212a085453b858a817b027c03490a1004e0174051c00b008a41740a98623000a3c3c1dc8011006e3fca04fc009214201a602e8027045e42aa02cc05d215a009c85590b51d864284034845108b642c4005905d0ae2002402c407980164172034c0272156017485690b51d86428403484e3070101a601390ab00ba04bc856405d80d2002c0348033216a417403c8027215638a400480451f5a408409382b70fb215dc1d7845308b208d43c5878f013e028c087810d017a15241aa805d02e101e684a8069006642d403c8f59001641740e983ee80f30b3c034d0a1004e178c85540518a3a4942021c5350085009e034805101c226fc810806900a201e47d680e1004e038e30289c90ace0d3411040b3a3463372013c06900a2038c01384da810f2664436402781c6021c0708027015f14d40784027820e0384043800501c601e40348051004e02cc057862f0746348414683e90dd502ce85a8585232a1da40a18fb3204602cc84d414382863e447d48b131f31050e0a1836f1aee41620a1d01f0166424a083c9bf01c1038e0018086815f) (ReplayFast.packedGroup 6 0x27241a686050ace009c000808900263cd441a8f388113272425280890859018603689c9069a18142b380270512018c0cc804108ce01848408835037901b603680a31e5a43bc013806320f20004043c15b1fa101b6043800d00da00040518f1c80db0034004806d0146022c5f5858708a2128c16e8963080e136426885c51b3e000404e408b801a01b404580a3012a009c1d780190f36000477d8ef7002e09c42098a651e6d022e013800d00c6058a036c027001a018c0b1806d001a0004045409d9616009a045c02701463cd42988ec51e660024790808b163e24cc27680f080db0034000806c81173c8430c8f36810f009c03e8087002e016a043c02700c601f4020807f80fe00040ad8e7a80ff2374013406d804e43d412f8f1c80c3009c0319069008641e202dc11d1ec501561a68dbe807f0064013402980520034016803f00aa056c872405582b647fc877403f801a00fc02a90ef0bc643c202ad0e5007f00b40ad8029804e018c0bd400d804e018c0bd8029005a022c01f800d00aa01b403f40558052016c0308067004e01540cc807f08d2124c213862880ff00b4045803f001a02da033cebf092e1482030c029005a016c045803f001a019c03f806123921a14235849721ca3ef4878407f8eba03041ea40618052009c0068061187a1b04033803f00b6022c02a8063010e164c23485070a5e104432286f1051a093c1a0807e810f00fc0068029005a022c02a80c5010e1a04225844d08f6159c11b90f6810f009c014800d00c2019c01f819900b6022c02a81f50d160e2c125846b0b8a0f9454884970a1a0c6c227907701ce01fe06d91be80cf009c014800d00c200b402d808b00aa00fc0cc86070bfe0f54060806703ea0e2c343823d04960b241f28a91022a0c6c13186f080cf181c1ea845103f6128c2e79032801b00fc013802900b601540318199001a18144df86290b02034c39384f302ca1ba42698a91051a0cfc2a9838b0cfe1932006c03f004e022c0068087237d003601f80290672022c013802d00b601540cc807f03f607d4108838b049611441f2831b00ce11ac2278497001a46fa033c0270b02034c033800d804e018c578800c80ff014487c403f805200b402d80550efa01fc01f8a750c0a27244df8c050ace034c046809f03f607bc04e847b0c19027e013821108a2019a04ec051229e08dc8a54067877e169427591ce807f01fc014805b0efa0f941f683dd004e01540cc803f008a0b1451484a100ce18a419e875d0dda0f54286848505ee0272033c3e507da040c25d403f80fe00a402d877d07ca009c01680b3089a113c228846b1942340c24b809f01ea032c0fd81f5074a019c21581d5007d032e02880f50a220ebc8fb818d03120a740d781b304ca1a048a0842b0139027e0138013013d02ce2b389c900fe0d340168055016616cc2b5913b14fe44da059c02d094647740c9913880ff00a40168339000a11a403f821103f60144478802680ab00a402d80550b260eb4059816e80db43e410f90f080ab022c016802900b601b402a80b70c0a1604069860f0369015602a877c816f439427790f080db022c016802900b6187c05b83af0a1e47dc036877d008a0c040308297187a0a740c681fb195102de01386050b020eb4069860f0a461b8c2ad823f0e26083c10a8cb3049e0ddc09c8307237d02ce629848708d2187c2838d2708221ce434485530abe083c376824f0e25016e02d8027005a056c73b405b819a00a402d807f004e00b400b88b309de3d92030c60908ca0f5202dc029016e009c0cc8a4100c600cc60280e10c5200341248061004e0664520802908ca032c225829f00b602cc26240e1939201540da84c508ca07bc34440cd819a0346076811c819b009c0148a45002e22cc7b28695083d032e307846508960fe407d84b3095d02de05b8465096102de0138199088a30f434086c103ea07dc1b2825c816700a4107802700c606640f7825d1966051414a4061804e066452080291ba20dac5aa820f0f92252a014c0cd005200b403080b301c644da059c0270aea163400984e110d100a601680cd004e018c0bd8061016e00a405989c9069a034409382d32216187c065913281a3009c002861f029a14746c540b3804e004c05980051e5e3ce42ba80d10f9902ce09380b30aea442c5c8877919b902ce06888352276278c88a4029805a0334013806302f6038403080b70c0a27242b3834d005203dc41a914f0066049c8f280b3222900a602b80f70c0a16042bd8101004e041c30780291619041e30285810dc606d426c85fb10e2444a05bc027228a02dc30289c90ace0d3441a914900ae240205bc027226a128c00982dd23ba3ccc75b8005221d01860668061008a4132030c0e1004e018c0bd80cd005a03dc20b810720a227241a6836506be018482486050ace160441a905300aa06d4044837680c3009c2878013016e45ec77d91d3000a0182083c045019903de1d791f719b103c64a88f3081c3009c01680cd002e009c28780130b0a474c8bd811d1dae3db475b8324819b033407080cd1cee009a076c017004d0386016802700c6056c02040cd804e00b4031817b02b6028c87a8f1d000a082487288f308c243e428782010b4a45ec14e84e121e205942a084511a42486c20340c582b644142c291d30a1e45ec75b815b21d9)))) (q (q (ReplayFast.packedGroup 6 0x548478e2501760d6452f8b63134e182c299832304c20ea41c182fb054901e601d80b300f20054064908f20c6430c07180610c3e4362030c01500c225ba071c01521a206cc16d82ab0552435c7dd85ed12d9032601d80c907ae4172064c03b019202ca046c1ff07c60eba01dc03b00f2005407190c3217a026c07390270c4243440018f19138a003c2fa90cd02961364083808c81cf005407190bd000604ac1cc8f1881c701e407190e501ce26fc2f190ee814b17d405240e781ce038c31390fb206600542f880070c4a3f0487b810d94da1f32073c0e321de40cc00a85f100f243943018ada81c704bc086800300f21884071903b2096411c77d845704a5038e086812f002a17c4003800300f21884218837501ce44247e891291e5a17d42c281270836297c26c9195153a0a7407183a10ddd039e09780150be215dc07381310282396408884510eca1e143ff88db03d648942844131800e000c04d821d01bd04be001810d0c4e0d64095814b001e3ce4796897f07e904ae003809b002a05643108115023a0eec1818313032e1d04399857d02da089208ec159000e06b406f8251043207b208ac0070322122c06f410d800604340a5800f133a0fd2086c09b14ca023600a809b133217c4046844d089e11ac24b852509a2157407380da820f1cc406784d48207033c07dc731011901e60198079030203e40598009030617a40198015216a0cb484740f9851601e603c800b02d503de00a893480f30014098807881eb180453840e3802a44bc86689d301b3001c7e8408d88722664067852501c6023406c8d3d0c4a26e430e845108ce02cc00a84d309b203d41e585a5218503d62b585a522e2407c41c908c81b302342b380cf01c614944cc801501ea03dc0eb82e9138606fc186817b01b2050407c84a30f0a032c1d5902081f300541e59027002a0f2c2518783017a435c15c8fba81ef00e405940f5819e038c02b86270165023606780e300c6023402b91b4811b159c2c080cf01c6018c29280f7011a188484a408d8ace26642bd80cf01c6018c0058003000e03d429280150a9602340eb86210616085c3458687088e247c360819a81ef2664031800b000e03d400a862901ee1fbc93c81d681ef005487d85f1106a43da07acd3d0c4a18743118451216a128c2c2817d0f0a1da4849901f214a42a47d5817923c9039e17183f081c7266400a82890be214941f882e3037e036a015c09b0c4e14b43d38289002a05641e387ab02a2165c18a802b00d605d412c83e71a9903468959129017244b2066c24104a20dda04dc0d1002a03348318321013503860018f18819b033404d80e30c4e2d8c00882f108a9034e005911481a30334144828a819f160406940cd8136033c8de80cd019e026c25f81ff051200040ab40cf8032026a066c09b002a383204dc28901c23fcc07180d11dee033c80880331ffa033480380151fee001c1ac8f8701f2188480588c3086217d452f809b137e0d2a071c289007503860688b0c819f034477b813b051200ec00a8ff714be0ab40038f86819b178c7fe80cd0de60a240678ff3001600e2068c0cd0512033c7f986f3000600e2067c01507ae3fda066c0151fee47141eb8ff28197005484740c58c4a018c01990a10c4a178c1fe40c18bce14ac4a240b78066189405b80bd802a430c1e590a0816f189400a82890bc603ba059c0150c6e42f2058d05b07964182053c01521a5027e2f381688087005482e908f030e428200ac015008601b61fd800501460c5a021c015008601b42f18fca8113000479c406d816e01561d98026807f3e1c0048ffc802b01b40ad8014805306cc16d4015804e01b40218029002a43cc0d9803f1f820b8405390f8807f00a400a80430012027a00ac03f004e01b4021801500ae402c0d98089007e01b400480331f0e0b8480840158986009c0318043087201543f980b10026005405980051e6102ce03680270366143c8d6806d004e005c0c4885b023902c603680430986009c031843900aa1fcc058829d05320d3405b8027221a06cc2bb87d9220e1e3c8fb810f008e0622058c06d004e143c8d680b72386443202ac06d0a1e46b40138513053a00fc05891c3201500a601380430872018c261861f0052015400480330c3a004c00a86610fe5005603680330b0a079c00480150086001479c8f351e6e17ac6d6805080ab130c0138063008610e405987f30026128c8c280430aee1f6454d80b7222a0b0430e886908fa20d402a811c816f178c02140b3804e01b40cc851304520a7419b80b3063e09cc18e8e928167009c058c0b10179015602a877c815f253c28740a78066027e2f190e4805318740518f1d000a0004014408b8012060a044c5e31ff901b601380630086178c435906e80c30bbc13440438116010c261802700c601b402287f300c23f4483c82890032005c803805b000a44241d780890f1644ac15c877d14ee44ba045c0430d06009a044c02700c6010c83c820900c23f4403684c3075e01443c491f7225e0634019829d2212144c23091770fe501860218961004d010e0368061013201b4013806300850186013806d00c601840448043801a010c0684089804e018c00480890086047404580a3015e3c840538329004e018c02186050b0215ec0228001019e0da4799408b8146241a044c027017a) (q (ReplayFast.packedGroup 6 0x4422038c039004a0f44068406189aa135c05a8a310aa209b41b085fd1729017e02c8627007201842b384d509b2017c88a903b0d72442202fc02500be15dc0684061804a018402f835d106a45248c8913080bf009402f405d8c4e0bcc302856700ba018688a8eaf20750176012805d106a0d7402fd04b1b0e413202ec0252286361c8a44059805600e42828025002a02cc05e90af216642c435982d9040a02e42ac84d91132226c26a84a90f2603bc0c280968073009400a90d32186118486a90d1163e094c917402b804a0054144802b0c4e00e425182dd00b2434c8618461000603ca02cc0250056128c01e910f228a0094313914906b220d42b384a909ae1354309912a807b15ac8b883508057009400a850f112a00ac85790b32162428484786b305b208142ac402b80c600f401583d700a7018c00a90d900c2418a015c3af0f36026c1448025002a14b43d3802b0be20fc414782e301b602b40bd89110552182c7dd403d802a014c86a8f7300b200f4007854c80b30bd48594053804a00542b5813f00a6243c8688f5d231600547ae802521a6189c86c87670802017c26e4053804a15ac4ce917106a23dc2024c205050900ee00a800500123364771402987ba0f941b98dbe804b00ec029829b069a0a5c14e80250796018c00a90630052434430e861f015e0122014c03b00a60a5c14e80250796018c00a802920c5014e01281990076018c00a83cb20c6014c86881b300b202f414485e3003203bc3188ff70206181202cc03b004a0f2c031801520c600cc00490d705c23eea029c2e3007600941e5801500a60c447fb80190049014e01d80250796005430e90d500c6418c86c80491d4e2e441a6850f0026145c16e8299235a3c64269829d031a136428c81fb2122120a024c03b004a0f2c00a90d521b200bc3d78ea6805f00540f04025804a00bc024803b052e0a6400a830906e60e441ca83e7058500be0128621004a00bc1f38397070900be14e8025009200bc21c803b0c4e014c0e283c1016e05ec02c81af05b5016602e803b002a09bc16280cd0c4e00cc8d7926f00b20ddc27c85190d161a1c361847080bb00ec00a826f058a033431381c5243a0cbc10d91af24de0a0402c809f0a3201c2029c0490076189c00a810900a6487402e803d065e086c12083df050246bc04f80718d0a01c415f830480bb005490e803b0876085c91183b724dd014e084802f0872014c003868b187e002c05f851480a718940848c9919521a2c1f686c3187e02ac2384049805e10e401d801500a6012402e83ed07ca0bf4514821b0c4a0a5c08490b880bb00ec0178439009200f403983e71bf216f409a8361072e0e6c05a81230ace01740d5806f1366024c1f08621023e189419a40738076012401e805700a6189c1bb80cd00f20a64041807300d60c1413f85830c4a079424740838bce322451840798076012401e80790c42015c3138293016a048c2be8625010601bc13f82870d1232a401983cc8107327c24780f5095a177c269407980ae189c14d84e7139a0a0c4db806f19120c1202bc0530f820c34511815906f216f41ce40498076014c21d81cf04f6085c0e083770092065c8d781091a49014e1b39222809300ec13d81cf000e10ec31382170382065c0058109017e16ea017c03b005e26fc024907904f644bc01d8625225a188431391292262161438b876903ce17cc0bc87af15590126024803a805f00ec00a802f204e411c02980a92035014e01d80070c4a189c0e280030c423e5417490511df6412c81d84eb0be900be0178015219a0d7401d862722621894896804920f2001c0e28fd1225e1f342b384d70a2e18841ff91288093005405490cc805f005401d8053005e189c312807921b2181486a82e90ace033c3b390c3037e01247fb88350b0a143c1a682df22f6004414d8f1905c6023c75386ff0896145c38a8451080500be01d825b005e010400180f680a700ec02980570082350421d80070c4e000c041830d01821fbc29280fe8107010400180c280af014c31386250c0a159c067804900ae01e4094817a80f300ec30280cf0092183c2bd85810c4a189c31081c50006152c2e584470df626ba02bd0131d5e403a029c0a90075012607d8604804b00ec1448015211e01e405d905d004a3eb40048057017a061c077842d0c12180430789f907d5009605d905d00f200548478e291c4a00ec14481ff004a02f40c380dd01de1de43c282dd137e187c81090af06ba049c8bb91e5080a031c085804908ba117c2b78735036e06e402987990105009605d905d00f20054847803b0512044c0e880ef004a408205dc079002a423c05d83fd0076015c7f98011105a06c205dc03b00f2015c08980bd002a126c001853e80f3005484790b700f2187485980bb000e3eb406483fd137e40841ae810c819300ec06480bd002a03f2064c00b0177417401d80150152423a03cc015211e00ec03c80a920b901e631490af0076000c0058f0f017a178c1dc8253122a0ff201dc663002a00ec059807900c63894714908f06b202ec85b80c90d1e297c5b189a70c160b9c175838304c21cbc3bb8003117208e2064c063216e0d647148e252166161452f8b63134e182c3b3883503ce0b9c175822b070613dc1fb859b11d6001c0ed875a817700ec03c80630166026c43e85670de6) (ReplayFast.packedGroup 6 0xcc00b83af0f36128c8ee856b0f9e1bcc144803501460a741558f2d1e6e01f420f809d01e23cd426c8b1f05223ccc77d80670dda1c240754033802a009c03181e313de00dc83c40178ad647f404280150066009c031913120f20bbc134839f1fa2005c1a6835b1ed63794823912d026645848034033802a009c03181e3006600de0b182bc8067009c03182890146056c0768413005601f400080891e6a0274177839f1d4e0d6c28b83b11df5009602a8027002e3d940159109004a00cc81d804521c900ce013806320de067c7e54025804e009401c8036804b0054885802700c641bc2b887d90e0e167c3198499006e025473084a323ba1eec2e48e630a7a48d401e834d0146439401983bf06da009201ec3af23ee15ac45487cf021e142402383d9031900e600a8095221615c41ad80131e4203a42e8803e806f00547e5910b004e018c8378037135615e440a4037802a442c01385711f9616cc88990e5006601a401b40338ad647f400b83271ec900be001801a804b00542828025219e0054012802f21e2005446680150066018c22b89c50fae1fcc2b3836b124e0392019c015224d0096017802d12ba00b40178025006600148728571006e00047e585b300d2444a01bc2c10fad00ce00a802f004a00b479083171e3a00242b885b300323cdc77b8069006e3ccc1988efa805b00bc01689ef0d0500b60178033004a27bc87784a323ba00e4016836b09c2369c52c8567124e401a01cc015094647740188da712e900b61b58de5000200b2012c03907f6141401240398a0a23e42828482806700bc79c80050002445489891ff1fb900be01780391e720664000802b006500e622a8015003642da017c039005e00f400a804d00a31884856404d809218847874049802a0004001801b09de3eb201ec0390a0a00ec01e8f19008700042778fba807b0054282803b057600ac0008f1d1e6a1d9c2b5813f115200f423d823709d215d41138b551df500f6227844b0ace1144556862d069a166479b403b802a433c01e8f2e807300ec2828043000a00e2021c03b0a0a3c84861803d800200aa01dc01500760014001801b214100ee017803b0c423c3201dc01f1e1d00e67908f19001200aa017c015005e0352019d0b70a0a4362015c015005500be00a801b0016000c79780150036000c0c0925309de3c82015c2bb001900968618025219900a600a8013161a23740ec8f34804b27bc00a90ce803f129c00ac025005200bc01580150066007c7ae4033802e00ba012c029005e0094476402f806600ac012802f002a423c858807b03e618da019c02f005214047ac402b805e00a402080631eb2000c45c4029802a00a4031803b20c6009400a802900c6244401d802b218600cc00490d700a23eea015c03b002a00e4015861d0b7e434200fc01f0a0900ee0148505007a00e60148063004a41fc01280a7011a00a60178025216200a4017802b004a005401c8033216a00ec82b849d00860054017803b08b600940149057093a00e401990b5234201442b392091f4d00ee01c803b005e081401c8033216a00ac021d0ab141634f201dc02f00661cec85a4039805e005402680390052010c05881f30075010e01d8205009a00e4014802f00560054230804320ba03bc06e8e19137e1de42b3804922ee0d747d687e5013242d2014c02f004a42c4014804d809a268c01d404d86b200ea024c02f204100a6001800b005600bc02490ab1a7a009470c857b08f212e42c3848d007200ac00a806f005209541218377058e16f430e82991a860c640cb4049805e0094858802f005610e406290b5002a16a439d908c807700bc0654039816600be312802b8056188401280150076434c86a908f00c6418c01c90d91b46014c8d680b300920b8c753851709ae159c48887bd005d012601c803b002a423c031906321b2014c05990d50ad622a401290d31b4646b43b3829b052e0d3414e802f09ee159c3ab84d521ae136401980bd031a19cc2d2403b805600ec859850506b20e7c8c0403b8072009401d804900c606ec105907e80930094858820508420a143c98f5905e60614810403b8076009485890ab040a116c251850f0ad6461444a91710c2207a201dc063004a00540bb40398c3e00ae015800b0056012401d804d001200e2026c049007600948a2823120fd00ee012802b0066005448790d321aa434486b803b211e018c0048da320c63eec8d68bf8807700cc00a90d7004a434c31390d91b4615148d6800b20c606e401d40498056005402490bd21a2143c8d6804d01f2423a026c01500c600248318e651f750126015800b0056012405980330116297a024c0f9005500e60f9817a8057016401c802b004a013402d8627009244348879111222a08cc200404980b2015c01c804d004a00540249145040a11841378b192295012602c8057009a00ac02d8039004a012489e80250c4e452400a826f228e143c3b6874502f1015e015804d00b600e401290f521ca43dc1be90f2809b00e40158025009a43d487290f71b0e43ca026c039004a0134888913f228a11840f982530a9a4202026c0590c4e00e4012837f00ba11cc02f805700c2159c02684d909a603d435b8071004a20b4895912922621acc23087671a3501c6012910f0b3a4422026c039004a2e445408779230a1e4c038910f009a))) (q (ReplayFast.packedGroup 6 0x79c01084290a11001e015800b0046198c00f8001000e3984731892f0ae20d4c6ac885110aa07f4101919523a6079c3c98e410042132428484230ee1001e014801f04a6001c31085611fa900ae00a800b003e003c87890ef21ca158456d40298b46003c796801508ae0d2479740238046003c895802900160b02014c0230052002c88740298046169400a913509c21302011c0230b3a007a011c0150016003c893910923de138406c4021800243944978634803f000400f800b2185007e00a8001219e007c27080071f75007e000801f21a217d4070401f8002018c310908e801f018c0008439000a00bc007908f1e32002c01b90c2801f008c00f80210056018c007802921c9003e011801f004200ac21c80051e3a003c01784e10149008601080632042008c31b801f059a0a641b3802f001e002c85084e10872001478785f523de42bc8588065042e004424f8ff28047002c011800f005e0ebc3c984ef0002443c4978d5a8047003c0178063004613bc8504023802a00bc0078095087200142778f21026e04140088022801f0084019800f000e007c0318fad00563f02007c439000a018c0c0800105120ebc3c9800724a63eb4008800f1f0e3d1c0ac835116c618840168fd6805f005400f8063215a00ac8788439000a3cbc01090490002433c1d7879315fe003c7b6815906a22d8c3109135005b0b8c08a811c804f00540318050803f005400f91390016442c0138063215a10e4002802c804f0054017801f803e0004005802709de439488982ad14be430a013c4a30016001c7ed84b51f95007e031801f004e18841114027803e009c313914f0062001c7ee40318c4e450c21c80051e72034c27185f4804f018c0038fad215e10e40028f0f09460b741c6862a803f009c031801f216a01dc00a858523a6018c21c80050de6025401a85b310e6159c28b849102a9007e01c80270872001400f803d001600ec2c484a30b1a147c16e8567007e00c4790403f807e288c7fe838d201500fe007825a807b002c01c801f0b0a00f48e98fcb14b22acc7fe403d887200142f2858523a629644618ab31dce17d47ea403b9e6e444c2fa9140803f007c01d80071fb500ee00f800b09be001c7e5401f89c6138400f403980c6188401c8ff300c610e400284be8073018c31090b5087200147878027000e3eb400590a10bae0ee41a785b2806b018c21c800504f1009e0108063204241440038f9509c618840108439000a3bec82585f5004d00ce0038f94804f002c81d4021802a009c21c800500c6000401090ad219e00ac8788357075e182c1f880070f1e07ec1718fd300722bfa010c00b087200140198035000200848618f2121ca0d5c3058007001e00441028f650046443a010c001006610e4002818100423c7478c8357098e0ebc30583f1000e494c77b878f03f60b8c01cc1270892037a01bc4a305ba001c3108fbb071a4342010c007075e0054019810100423f0445d82f90b0900d60318f0f000e002c1d78fad214200863c584e1079e049c01080a08067009c03180010016001c015908f21423eb42708a1880570b3414c88bf0016189c2938621070e0acc3b5402788720014013802b0066005489c8063216a3cdc25182dd08162acc7ed8621071a4502019c02b004e10e40028033002a018c8568f2f002240245598fd3005b18841e4402b802a009c000802b005a00cc867402d8056009c00a802d21e200ce2e18567006337bc316402d802a0ebc3cd89d3005a00be0038fd2805b0ebc3cd8357051e0a8c153879306660fc41d485b904c2274c0c084c724a6143c3a284df099e170c2b4856d09460b741d7878f001e2d6c20c8415085e12040b9810a805700540138439000a018c85a91391e6e128c16e8621000e45041c68fda804f009c00fd11300c6007c85a4027802a10e40028063000e002c8508fcb004e442a014c01f2129009e790862709c600447fe8621002a4454096910d21ca1dcc2ee40238c4e18947e58ffd2222445400a910b051200044978027054240ec1b883df002a20cc4228159086e10243a080230d11009e00a910b0002089c128804b22b640ec2b381590e81009600a837a802f0f5c006c005000223e2002c0150002003400b83d7219e001402190c2802f003400083d72199003600a800d005e42aa006c015005e068400a8049215900060008027001a24c400b815b00da000200bc02700c621ac000400d804e0004004897700020014012800d002e009c00984bd0d05009600a800d002e009402280310052009c03488dc805300140004025800200140068017004e128c00991dd1e5a01d479b400d804e0004004800d0d1e00140144017802a009c45e8001804a00cc00b80010056011405184a31e3a0b748ee8eb7072500ae00b856b23fa00ac04290ee80570114000c015002e009c00080310ad6128c8fe91dd0bb6369c8778fd10026170c7338019005a08348974001802e009c25180a305ba477475b83b5005a00ac0008f1d13920d342b587cf005600043fc84a51df614a40a4857504fe04440a0806a806700cc00a9127004e078c009803b116500ce00a8025002e43c422b8439004e018c4e2856b0fae1fcc3ac85670242049431c804e802f005c00a802703320c3c0ad80a31125005e013803300fe27bc01980170056021a00bc00113de) (q (ReplayFast.packedGroup 4 0x1c1a680250002423c0ff856b040245c414e8009053218da004c0150006006c0008005211e05740124007802a000c00d8001000a423c30d8024800b005400b800300020014831850520f601041ac85710032004c7f88f03000e41bc04885610a2e3e7435580e902b2406a003c015000a000c004808102f5001600b819d002a0004867800d13de23ea001c015001e002c0088005224e115c0018f2f04a6045a002c011000e003c00e801f000a3cb401190ee803f27bc005401d8016007c2b0800b09c2004400780051e5a17d49194011802a002c0078063023642aa005c0630c56001c0158021001618840018f2100222acc1e14011802a442c7e584a323ba0b7400e8011007e3ff481d82e5056100860078020804700447e88ab3200d001e0078023000e00860059108800f008401180270512000c003402780c618aa011c0630046003c85581190041008e31080210512003c0018029000e44a420d83cf01b1008600a800f224e0054272801508ae009c89982530911001e015800b0052001c010845704a618b490a4021800224bc88985710bc1001e00a802b0016007c00384570ae200842a1808122210086015801f134e002c22b8001005624bc1f884d90016115c000802b125e007c01080d703d500860058001005624bc2c28e61232a) (ReplayFast.packedGroup 0 0x5400280030036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37179 : (runProg 6 (evenMask 217) (s37179,get4 s37179 0) p37179).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 17] [63] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  intro h3 h6 h9 h35 h50 h51 h57 h61 h66 h70 h99 h115
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u125 := (R u61 Z3105 61)
  have good : Claims4 f s37179 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3524,Z7357,(R u66 (R u65 Z63 65) 66)⟩,⟨Z1102,Z4959,Z1102,Z1102⟩,⟨(R (R Z1734 u2 2) u33 33),Z5514,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2474 112),Z6361,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z372,Z3764,(R (R Z7535 u35 35) u99 99),Z372⟩,⟨(R u96 Z1242 96),Z5104,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2001,Z5627,Z2001,Z2001⟩,⟨Z2776,(R (R Z6570 u35 35) u99 99),Z2776,Z2776⟩⟩,⟨⟨Z618,Z4739,Z7708,Z618⟩,⟨Z1390,Z5267,Z1390,Z1390⟩,⟨Z2172,Z5776,Z2172,Z2172⟩,⟨(R (R Z3023 u51 51) u57 57),Z6796,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z883,Z4842,Z883,Z883⟩,⟨(R u32 Z1523 32),Z5393,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2332,Z6022,Z2332,Z2332⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7165,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u3 Z150 3),Z3577,(R (R Z7414 u35 35) u99 99),(R u3 Z150 3)⟩,⟨(R Z1145 u70 70),Z4980,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨(R Z1843 u35 35),Z5541,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u115 (R u113 Z2605 113) 115),Z6410,(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3822,(R (R Z7588 u35 35) u99 99),(R (R Z481 u2 2) u9 9)⟩,⟨Z1310,Z5140,Z1310,Z1310⟩,⟨(R u48 Z2041 48),Z5669,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u115 Z2818 115),Z6608,(R u115 Z2818 115),(R u115 Z2818 115)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4761,Z7746,(R (R Z669 u69 69) u73 73)⟩,⟨Z1413,Z5314,Z1413,Z1413⟩,⟨(R Z2211 u35 35),Z5823,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z3080,(R (R Z6839 u35 35) u99 99),Z3080,Z3080⟩⟩,⟨⟨(R u3 Z953 3),Z4899,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R u96 Z1561 96),Z5421,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2360 48),Z6149,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3341,Z7209,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3653,Z7447,(R u6 Z261 6)⟩,⟨Z1180,Z5015,Z1180,Z1180⟩,⟨(R (R Z1894 u5 5) u33 33),Z5565,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u115 Z2663 115),Z6452,(R u115 Z2663 115),(R u115 Z2663 115)⟩⟩,⟨⟨Z519,Z3854,Z7638,Z519⟩,⟨Z1335,Z5185,Z1335,Z1335⟩,⟨Z2079,Z5719,Z2079,Z2079⟩,⟨Z2879,Z6673,Z2879,Z2879⟩⟩,⟨⟨Z724,Z4783,(R (R Z7784 u35 35) u99 99),Z724⟩,⟨(R u96 Z1451 96),Z5338,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2248 48),Z5851,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u61 Z3114 61),Z6863,(R u61 Z3114 61),(R u61 Z3114 61)⟩⟩,⟨⟨Z1016,Z4919,Z1016,Z1016⟩,⟨(R u96 Z1606 96),Z5453,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2402 48),Z6204,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3433,(R (R Z7239 u35 35) u99 99),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z320,Z3703,Z7502,Z320⟩,⟨(R u32 Z1203 32),Z5070,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u6 Z1943 6),Z5591,(R u6 Z1943 6),(R u6 Z1943 6)⟩,⟨(R u49 Z2700 49),(R (R Z6533 u35 35) u99 99),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z565,Z3874,Z7678,Z565⟩,⟨Z1359,Z5238,Z1359,Z1359⟩,⟨Z2145,Z5747,Z2145,Z2145⟩,⟨Z2984,Z6751,Z2984,Z2984⟩⟩,⟨⟨Z767,Z4812,Z767,Z767⟩,⟨Z1498,Z5369,Z1498,Z1498⟩,⟨(R u112 Z2286 112),Z5964,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3206 u125 125),Z7114,(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨Z1041,Z4939,Z1041,Z1041⟩,⟨(R u96 Z1646 96),Z5480,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2434 112),Z6294,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3462,Z7267,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z3531,(R (R Z7363 u35 35) u99 99),(R u66 (R u65 Z70 65) 66)⟩,⟨(R u6 Z1114 6),Z4963,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨Z1749,Z5523,Z1749,Z1749⟩,⟨(R u112 Z2478 112),(R (R Z6368 u35 35) u99 99),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z389,Z3771,Z7554,Z389⟩,⟨Z1254,Z5117,Z1254,Z1254⟩,⟨Z2017,Z5635,Z2017,Z2017⟩,⟨(R (R Z2783 u114 114) u117 117),(R (R Z6577 u35 35) u99 99),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z634,Z4743,(R (R Z7733 u35 35) u99 99),Z634⟩,⟨Z1397,Z5284,Z1397,Z1397⟩,⟨Z2182,Z5787,Z2182,Z2182⟩,⟨(R u115 Z3033 115),Z6804,(R u115 Z3033 115),(R u115 Z3033 115)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4859,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1533 32),Z5397,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2342 u125 125),Z6116,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7181,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z161,Z3615,Z7427,Z161⟩,⟨Z1149,Z4992,Z1149,Z1149⟩,⟨Z1860,Z5545,Z1860,Z1860⟩,⟨(R u115 (R Z2626 u99 99) 115),(R (R Z6415 u35 35) u99 99),(R u115 (R Z2626 u99 99) 115),(R u115 (R Z2626 u99 99) 115)⟩⟩,⟨⟨Z498,Z3826,Z7595,Z498⟩,⟨Z1315,Z5145,Z1315,Z1315⟩,⟨(R u48 Z2048 48),Z5681,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2822,Z6617,Z2822,Z2822⟩⟩,⟨⟨(R u6 Z679 6),Z4768,(R (R Z7770 u35 35) u99 99),(R u6 Z679 6)⟩,⟨(R u32 Z1420 32),Z5320,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2227,Z5827,Z2227,Z2227⟩,⟨Z3093,Z6843,Z3093,Z3093⟩⟩,⟨⟨(R u115 Z971 115),Z4904,(R u115 Z971 115),(R u115 Z971 115)⟩,⟨(R u32 Z1577 32),Z5430,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2364 48),Z6160,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3376,Z7216,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u6 (R (R Z268 u2 2) u5 5) 6),Z3660,(R (R Z7454 u35 35) u99 99),(R u6 (R (R Z268 u2 2) u5 5) 6)⟩,⟨Z1187,Z5023,Z1187,Z1187⟩,⟨(R (R Z1919 u69 69) u97 97),Z5574,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2673,Z6464,Z2673,Z2673⟩⟩,⟨⟨(R u3 Z530 3),Z3860,Z7648,(R u3 Z530 3)⟩,⟨Z1340,Z5197,Z1340,Z1340⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5727,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2890,Z6692,Z2890,Z2890⟩⟩,⟨⟨Z739,Z4790,(R (R Z7789 u35 35) u99 99),Z739⟩,⟨(R u96 Z1458 96),Z5345,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2255 48),Z5859,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u61 Z3121 61),Z7046,(R u61 Z3121 61),(R u61 Z3121 61)⟩⟩,⟨⟨Z1021,Z4924,Z1021,Z1021⟩,⟨(R u32 Z1629 32),Z5459,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2406 48),Z6224,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3439,Z7246,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z346,Z3708,(R (R Z7513 u35 35) u99 99),Z346⟩,⟨(R u32 Z1212 32),Z5079,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1956,Z5601,Z1956,Z1956⟩,⟨Z2743,Z6541,Z2743,Z2743⟩⟩,⟨⟨Z593,Z3878,Z7693,Z593⟩,⟨Z1371,Z5247,Z1371,Z1371⟩,⟨Z2155,Z5752,Z2155,Z2155⟩,⟨(R (R Z2993 u114 114) u121 121),Z6756,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z773,Z4817,Z773,Z773⟩,⟨Z1506,Z5374,Z1506,Z1506⟩,⟨Z2302,Z5982,Z2302,Z2302⟩,⟨(R u61 Z3223 61),Z7132,(R u61 Z3223 61),(R u61 Z3223 61)⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z4943,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u96 Z1650 96),Z5484,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2457 48),(R (R Z6314 u35 35) u99 99),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3495,Z7290,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3557,(R (R Z7367 u35 35) u99 99),(R u3 (R u1 Z90 1) 3)⟩,⟨Z1126,Z4967,Z1126,Z1126⟩,⟨(R (R Z1759 u97 97) u114 114),Z5531,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2482 112),Z6384,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z404,Z3794,Z7573,Z404⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5122,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R Z2025 u99 99),Z5651,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z2795,(R (R Z6582 u35 35) u99 99),Z2795,Z2795⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4748,(R (R Z7737 u35 35) u99 99),(R (R Z644 u5 5) u9 9)⟩,⟨Z1402,Z5297,Z1402,Z1402⟩,⟨Z2186,Z5794,Z2186,Z2186⟩,⟨(R u115 Z3045 115),Z6810,(R u115 Z3045 115),(R u115 Z3045 115)⟩⟩,⟨⟨(R u66 Z921 66),Z4867,(R u66 Z921 66),(R u66 Z921 66)⟩,⟨(R u96 Z1547 96),Z5405,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2346 u125 125),Z6130,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3326,Z7189,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u66 Z181 66),Z3619,Z7434,(R u66 Z181 66)⟩,⟨Z1163,Z5001,Z1163,Z1163⟩,⟨(R Z1867 u99 99),Z5552,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2647,Z6422,Z2647,Z2647⟩⟩,⟨⟨(R u66 Z502 66),Z3830,(R (R Z7600 u35 35) u99 99),(R u66 Z502 66)⟩,⟨Z1322,Z5156,Z1322,Z1322⟩,⟨(R u112 Z2064 112),Z5702,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2840,Z6633,Z2840,Z2840⟩⟩,⟨⟨Z703,Z4773,(R (R Z7774 u35 35) u99 99),Z703⟩,⟨(R u32 Z1430 32),Z5329,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2237 u99 99),Z5831,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3100,(R (R Z6850 u35 35) u99 99),Z3100,Z3100⟩⟩,⟨⟨Z992,Z4908,Z992,Z992⟩,⟨(R u32 Z1581 32),Z5435,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2378 112),Z6176,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3395,Z7221,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z300,Z3666,(R (R Z7458 u35 35) u99 99),Z300⟩,⟨Z1191,Z5041,Z1191,Z1191⟩,⟨Z1924,Z5580,Z1924,Z1924⟩,⟨(R u61 (R u49 Z2686 49) 61),Z6488,(R u61 (R u49 Z2686 49) 61),(R u61 (R u49 Z2686 49) 61)⟩⟩,⟨⟨Z545,Z3864,(R (R Z7654 u35 35) u99 99),Z545⟩,⟨Z1348,Z5213,Z1348,Z1348⟩,⟨(R (R Z2131 u73 73) u97 97),Z5731,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2958,Z6732,Z2958,Z2958⟩⟩,⟨⟨Z746,Z4798,Z7799,Z746⟩,⟨(R u61 Z1476 61),Z5354,(R u61 Z1476 61),(R u61 Z1476 61)⟩,⟨(R u112 Z2269 112),Z5865,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u61 (R Z3130 u57 57) 61),Z7055,(R u61 (R Z3130 u57 57) 61),(R u61 (R Z3130 u57 57) 61)⟩⟩,⟨⟨Z1030,Z4930,Z1030,Z1030⟩,⟨(R u32 Z1637 32),Z5466,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2410 48),Z6244,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3446,(R (R Z7257 u35 35) u99 99),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z351 u67 67),Z3733,Z7524,(R Z351 u67 67)⟩,⟨(R u32 Z1219 32),Z5091,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z1972 u70 70),Z5610,(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨Z2750,Z6550,Z2750,Z2750⟩⟩,⟨⟨Z605,Z3885,(R (R Z7698 u35 35) u99 99),Z605⟩,⟨Z1376,Z5259,Z1376,Z1376⟩,⟨Z2164,Z5763,Z2164,Z2164⟩,⟨(R Z2998 u114 114),Z6762,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4826,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1515 u125 125),Z5381,(R Z1515 u125 125),(R Z1515 u125 125)⟩,⟨(R u61 Z2312 61),(R (R Z5996 u35 35) u99 99),(R u61 Z2312 61),(R u61 Z2312 61)⟩,⟨(R Z3259 u125 125),(R (R Z7140 u35 35) u99 99),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z4951,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R u96 Z1654 96),Z5493,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2464 48),Z6328,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3510,(R (R Z7311 u35 35) u99 99),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3564,Z7388,(R u3 (R u1 Z102 1) 3)⟩,⟨Z1139,Z4971,Z1139,Z1139⟩,⟨Z1833,Z5537,Z1833,Z1833⟩,⟨(R u112 Z2487 112),Z6396,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z472,Z3816,Z7582,Z472⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5131,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨(R u48 Z2032 48),Z5659,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2808 u51 51),(R (R Z6592 u35 35) u99 99),(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨Z660,Z4752,Z7742,Z660⟩,⟨Z1407,Z5306,Z1407,Z1407⟩,⟨Z2193,Z5810,Z2193,Z2193⟩,⟨Z3073,(R (R Z6820 u35 35) u99 99),Z3073,Z3073⟩⟩,⟨⟨Z936,Z4882,Z936,Z936⟩,⟨(R u96 Z1557 96),Z5414,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2350 48),(R (R Z6136 u35 35) u99 99),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3335,Z7202,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z185,Z3637,Z7442,Z185⟩,⟨Z1173,Z5007,Z1173,Z1173⟩,⟨Z1871,Z5560,Z1871,Z1871⟩,⟨(R (R Z2652 u50 50) u51 51),Z6432,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R Z508 u73 73),Z3847,Z7615,(R Z508 u73 73)⟩,⟨Z1328,Z5167,Z1328,Z1328⟩,⟨(R u112 Z2071 112),Z5712,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2866,Z6656,Z2866,Z2866⟩⟩,⟨⟨(R Z719 u70 70),Z4778,(R (R Z7779 u35 35) u99 99),(R Z719 u70 70)⟩,⟨(R u96 Z1444 96),Z5334,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2241 u99 99),Z5836,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u61 Z3107 61),(R (R Z6854 u35 35) u99 99),(R u61 Z3107 61),(R u61 Z3107 61)⟩⟩,⟨⟨Z1005,Z4913,Z1005,Z1005⟩,⟨(R u96 Z1601 96),Z5444,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2388 112),Z6194,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3417,Z7225,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z310,Z3686,Z7490,Z310⟩,⟨Z1196,Z5056,Z1196,Z1196⟩,⟨(R u6 Z1933 6),Z5585,(R u6 Z1933 6),(R u6 Z1933 6)⟩,⟨(R u49 Z2693 49),Z6516,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3870,(R (R Z7658 u35 35) u99 99),(R (R Z560 u67 67) u73 73)⟩,⟨Z1353,Z5227,Z1353,Z1353⟩,⟨Z2136,Z5743,Z2136,Z2136⟩,⟨(R (R Z2967 u50 50) u57 57),Z6740,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z761,Z4803,Z761,Z761⟩,⟨(R u61 Z1484 61),Z5362,(R u61 Z1484 61),(R u61 Z1484 61)⟩,⟨(R u112 Z2279 112),Z5871,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u61 Z3165 61),(R (R Z7098 u35 35) u99 99),(R u61 Z3165 61),(R u61 Z3165 61)⟩⟩,⟨⟨Z1037,Z4935,Z1037,Z1037⟩,⟨(R u32 Z1642 32),Z5474,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2430 112),Z6272,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3452,(R (R Z7261 u35 35) u99 99),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u6 Z356 6),Z3760,(R (R Z7531 u35 35) u99 99),(R u6 Z356 6)⟩,⟨(R u96 Z1235 96),Z5097,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z1976 u70 70),Z5618,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨(R Z2757 u50 50),Z6557,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z613,Z4735,(R (R Z7702 u35 35) u99 99),Z613⟩,⟨Z1383,Z5263,Z1383,Z1383⟩,⟨Z2168,Z5768,Z2168,Z2168⟩,⟨Z3009,Z6771,Z3009,Z3009⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4832,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1519,Z5385,Z1519,Z1519⟩,⟨Z2317,Z6012,Z2317,Z2317⟩,⟨Z3264,Z7147,Z3264,Z3264⟩⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z4955,(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨(R u96 Z1658 96),Z5508,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2469 48),Z6344,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3517,Z7339,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3525,Z7358,(R u66 (R u65 Z64 65) 66)⟩,⟨(R u6 Z1103 6),Z4960,(R u6 Z1103 6),(R u6 Z1103 6)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5520,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2475 112),(R (R Z6365 u35 35) u99 99),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z378,Z3765,(R (R Z7536 u35 35) u99 99),Z378⟩,⟨(R u96 Z1244 96),Z5108,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2002 u35 35),Z5628,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨Z2780,(R (R Z6572 u35 35) u99 99),Z2780,Z2780⟩⟩,⟨⟨Z621,Z4740,Z7710,Z621⟩,⟨Z1394,Z5277,Z1394,Z1394⟩,⟨Z2176,Z5779,Z2176,Z2176⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z6797 u35 35) u99 99),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z894,Z4848,Z894,Z894⟩,⟨(R u32 Z1530 32),Z5394,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2334,Z6024,Z2334,Z2334⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7175,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z158,Z3578,Z7418,Z158⟩,⟨(R Z1146 u70 70),Z4981,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1844,Z5542,Z1844,Z1844⟩,⟨(R u115 (R u113 Z2612 113) 115),Z6411,(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3823,Z7590,(R (R Z484 u2 2) u9 9)⟩,⟨Z1311,Z5141,Z1311,Z1311⟩,⟨(R u48 Z2044 48),Z5671,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u115 Z2819 115),Z6609,(R u115 Z2819 115),(R u115 Z2819 115)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4763,Z7759,(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1414 32),Z5315,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2218,Z5824,Z2218,Z2218⟩,⟨Z3081,Z6840,Z3081,Z3081⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4900,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u32 Z1573 32),Z5422,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2361 48),Z6152,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3345,Z7211,Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3654,Z7448,(R u6 Z262 6)⟩,⟨Z1184,Z5020,Z1184,Z1184⟩,⟨(R (R Z1896 u5 5) u33 33),Z5567,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u115 Z2664 115),(R (R Z6457 u35 35) u99 99),(R u115 Z2664 115),(R u115 Z2664 115)⟩⟩,⟨⟨(R u3 Z520 3),Z3855,(R (R Z7643 u35 35) u99 99),(R u3 Z520 3)⟩,⟨Z1336,Z5186,Z1336,Z1336⟩,⟨Z2083,Z5720,Z2083,Z2083⟩,⟨Z2882,Z6676,Z2882,Z2882⟩⟩,⟨⟨Z735,Z4785,(R (R Z7785 u35 35) u99 99),Z735⟩,⟨(R u96 Z1452 96),Z5339,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2249 48),Z5852,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u61 Z3115 61),Z6864,(R u61 Z3115 61),(R u61 Z3115 61)⟩⟩,⟨⟨Z1017,Z4920,Z1017,Z1017⟩,⟨(R u96 Z1607 96),Z5455,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2403 48),Z6205,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3434,Z7240,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z334,Z3704,(R (R Z7503 u35 35) u99 99),Z334⟩,⟨(R u32 Z1206 32),Z5072,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1951,Z5597,Z1951,Z1951⟩,⟨Z2734,(R (R Z6535 u35 35) u99 99),Z2734,Z2734⟩⟩,⟨⟨Z588,Z3875,Z7683,Z588⟩,⟨Z1360,Z5240,Z1360,Z1360⟩,⟨Z2146,Z5748,Z2146,Z2146⟩,⟨Z2985,Z6752,Z2985,Z2985⟩⟩,⟨⟨Z768,Z4813,Z768,Z768⟩,⟨Z1500,Z5370,Z1500,Z1500⟩,⟨(R u112 Z2287 112),Z5975,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3207 u125 125),(R (R Z7119 u35 35) u99 99),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z1042,Z4940,Z1042,Z1042⟩,⟨(R u96 Z1647 96),Z5481,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2435 112),Z6300,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3488,Z7280,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z3540,(R (R Z7364 u35 35) u99 99),(R u66 (R u65 Z71 65) 66)⟩,⟨Z1117,Z4964,Z1117,Z1117⟩,⟨(R u66 Z1751 66),Z5524,(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨(R u112 Z2479 112),Z6372,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z398,Z3773,Z7567,Z398⟩,⟨Z1255,Z5118,Z1255,Z1255⟩,⟨Z2018,Z5637,Z2018,Z2018⟩,⟨(R (R Z2785 u114 114) u117 117),(R (R Z6578 u35 35) u99 99),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4744,(R (R Z7734 u35 35) u99 99),(R (R Z639 u5 5) u9 9)⟩,⟨Z1398,Z5286,Z1398,Z1398⟩,⟨Z2183,Z5788,Z2183,Z2183⟩,⟨(R u115 Z3034 115),Z6807,(R u115 Z3034 115),(R u115 Z3034 115)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4860,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1534 32),Z5398,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2343,Z6120,Z2343,Z2343⟩,⟨Z3318,Z7182,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u66 Z178 66),Z3616,Z7429,(R u66 Z178 66)⟩,⟨Z1152,Z4993,Z1152,Z1152⟩,⟨Z1864,Z5547,Z1864,Z1864⟩,⟨Z2628,(R (R Z6416 u35 35) u99 99),Z2628,Z2628⟩⟩,⟨⟨(R u66 Z499 66),Z3827,(R (R Z7597 u35 35) u99 99),(R u66 Z499 66)⟩,⟨Z1316,Z5146,Z1316,Z1316⟩,⟨(R u48 Z2050 48),Z5684,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2823,Z6620,Z2823,Z2823⟩⟩,⟨⟨(R u6 Z680 6),Z4769,(R (R Z7771 u35 35) u99 99),(R u6 Z680 6)⟩,⟨(R u32 Z1424 32),Z5321,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2228,Z5828,Z2228,Z2228⟩,⟨Z3094,Z6846,Z3094,Z3094⟩⟩,⟨⟨(R u115 Z980 115),Z4905,(R u115 Z980 115),(R u115 Z980 115)⟩,⟨(R u32 Z1578 32),Z5431,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2375 112),Z6162,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3378,Z7217,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u6 (R (R Z269 u2 2) u5 5) 6),Z3661,(R (R Z7455 u35 35) u99 99),(R u6 (R (R Z269 u2 2) u5 5) 6)⟩,⟨Z1188,Z5028,Z1188,Z1188⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5576,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2674,Z6472,Z2674,Z2674⟩⟩,⟨⟨Z531,Z3861,Z7650,Z531⟩,⟨Z1341,Z5199,Z1341,Z1341⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5728,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2891,Z6696,Z2891,Z2891⟩⟩,⟨⟨Z740,Z4791,(R (R Z7791 u35 35) u99 99),Z740⟩,⟨Z1463,Z5346,Z1463,Z1463⟩,⟨(R u48 Z2259 48),Z5861,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u61 Z3125 61),Z7047,(R u61 Z3125 61),(R u61 Z3125 61)⟩⟩,⟨⟨Z1023,Z4926,Z1023,Z1023⟩,⟨(R u32 Z1633 32),Z5462,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2407 48),Z6228,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3441,(R (R Z7248 u35 35) u99 99),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z3710,Z7514,(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1215 32),Z5082,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1958,Z5603,Z1958,Z1958⟩,⟨Z2744,Z6545,Z2744,Z2744⟩⟩,⟨⟨Z595,Z3879,Z7694,Z595⟩,⟨Z1373,Z5249,Z1373,Z1373⟩,⟨Z2156,Z5753,Z2156,Z2156⟩,⟨(R (R Z2994 u114 114) u121 121),Z6757,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z774,Z4819,Z774,Z774⟩,⟨Z1509,Z5375,Z1509,Z1509⟩,⟨(R u61 Z2307 61),Z5991,(R u61 Z2307 61),(R u61 Z2307 61)⟩,⟨(R u61 Z3226 61),(R (R Z7137 u35 35) u99 99),(R u61 Z3226 61),(R u61 Z3226 61)⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z4944,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u96 Z1651 96),Z5487,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2458 48),(R (R Z6316 u35 35) u99 99),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3496,Z7295,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3559,(R (R Z7368 u35 35) u99 99),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1128,Z4968,Z1128,Z1128⟩,⟨Z1818,Z5533,Z1818,Z1818⟩,⟨(R u112 Z2483 112),Z6385,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z405 u70 70),Z3799,Z7578,(R Z405 u70 70)⟩,⟨Z1281,Z5123,Z1281,Z1281⟩,⟨(R Z2026 u99 99),Z5652,(R Z2026 u99 99),(R Z2026 u99 99)⟩,⟨Z2796,(R (R Z6584 u35 35) u99 99),Z2796,Z2796⟩⟩,⟨⟨Z647,Z4749,(R (R Z7738 u35 35) u99 99),Z647⟩,⟨Z1403,Z5303,Z1403,Z1403⟩,⟨Z2187,Z5801,Z2187,Z2187⟩,⟨(R Z3048 u121 121),Z6812,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R u66 Z923 66),Z4870,(R u66 Z923 66),(R u66 Z923 66)⟩,⟨(R u96 Z1548 96),Z5407,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2347 u125 125),(R (R Z6133 u35 35) u99 99),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3328,Z7191,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u66 Z182 66),Z3620,(R (R Z7435 u35 35) u99 99),(R u66 Z182 66)⟩,⟨Z1164,Z5002,Z1164,Z1164⟩,⟨(R Z1868 u99 99),Z5553,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2648,Z6425,Z2648,Z2648⟩⟩,⟨⟨(R u66 Z503 66),Z3831,(R (R Z7601 u35 35) u99 99),(R u66 Z503 66)⟩,⟨Z1324,Z5159,Z1324,Z1324⟩,⟨(R u112 Z2065 112),Z5704,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2841,Z6640,Z2841,Z2841⟩⟩,⟨⟨Z704,Z4774,(R (R Z7776 u35 35) u99 99),Z704⟩,⟨(R u32 Z1431 32),Z5330,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2238,Z5832,Z2238,Z2238⟩,⟨Z3101,(R (R Z6851 u35 35) u99 99),Z3101,Z3101⟩⟩,⟨⟨Z993,Z4910,Z993,Z993⟩,⟨(R u32 Z1582 32),Z5436,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2385 112),Z6182,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3397,Z7222,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z3668,(R (R Z7459 u35 35) u99 99),(R u3 Z305 3)⟩,⟨Z1193,Z5046,Z1193,Z1193⟩,⟨(R u6 Z1928 6),Z5581,(R u6 Z1928 6),(R u6 Z1928 6)⟩,⟨(R u49 Z2687 49),(R (R Z6498 u35 35) u99 99),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z548,Z3866,(R (R Z7655 u35 35) u99 99),Z548⟩,⟨Z1349,Z5215,Z1349,Z1349⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z5733,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z2959,Z6733,Z2959,Z2959⟩⟩,⟨⟨Z747,Z4799,Z7808,Z747⟩,⟨(R u61 Z1479 61),Z5356,(R u61 Z1479 61),(R u61 Z1479 61)⟩,⟨(R u112 Z2273 112),Z5868,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u61 (R Z3131 u57 57) 61),(R (R Z7059 u35 35) u99 99),(R u61 (R Z3131 u57 57) 61),(R u61 (R Z3131 u57 57) 61)⟩⟩,⟨⟨Z1031,Z4932,Z1031,Z1031⟩,⟨(R u32 Z1638 32),Z5467,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2411 48),Z6252,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3447,(R (R Z7258 u35 35) u99 99),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z3756,Z7525,(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1221 32),Z5092,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z1973 u70 70),Z5611,(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨Z2754,Z6552,Z2754,Z2754⟩⟩,⟨⟨Z607,Z3886,(R (R Z7699 u35 35) u99 99),Z607⟩,⟨Z1380,Z5260,Z1380,Z1380⟩,⟨Z2165,Z5764,Z2165,Z2165⟩,⟨Z2999,Z6764,Z2999,Z2999⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4828,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1516 u125 125),Z5382,(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨Z2313,Z6004,Z2313,Z2313⟩,⟨(R Z3260 u125 125),(R (R Z7141 u35 35) u99 99),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z4952,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R u96 Z1655 96),Z5498,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2465 48),Z6332,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3512,(R (R Z7323 u35 35) u99 99),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u3 Z113 3) u35 35),Z3566,(R (R Z7402 u35 35) u99 99),(R (R u3 Z113 3) u35 35)⟩,⟨(R Z1142 u70 70),Z4972,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1834,Z5538,Z1834,Z1834⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z6406,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨Z475,Z3817,Z7583,Z475⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5137,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨(R u48 Z2035 48),Z5660,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2809 u51 51),(R (R Z6594 u35 35) u99 99),(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4755,Z7743,(R (R Z665 u69 69) u73 73)⟩,⟨Z1408,Z5309,Z1408,Z1408⟩,⟨Z2201,Z5813,Z2201,Z2201⟩,⟨Z3075,Z6829,Z3075,Z3075⟩⟩,⟨⟨Z941,Z4883,Z941,Z941⟩,⟨(R u96 Z1558 96),Z5416,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2351 48),Z6138,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3337,Z7205,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z186,Z3639,(R (R Z7444 u35 35) u99 99),Z186⟩,⟨Z1175,Z5012,Z1175,Z1175⟩,⟨Z1873,Z5561,Z1873,Z1873⟩,⟨(R u115 Z2660 115),Z6436,(R u115 Z2660 115),(R u115 Z2660 115)⟩⟩,⟨⟨Z512,Z3848,Z7633,Z512⟩,⟨Z1329,Z5173,Z1329,Z1329⟩,⟨(R u112 Z2073 112),Z5713,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2867,Z6660,Z2867,Z2867⟩⟩,⟨⟨Z720,Z4779,(R (R Z7780 u35 35) u99 99),Z720⟩,⟨(R u96 Z1445 96),Z5335,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2242,Z5837,Z2242,Z2242⟩,⟨(R u61 Z3108 61),Z6856,(R u61 Z3108 61),(R u61 Z3108 61)⟩⟩,⟨⟨Z1010,Z4916,Z1010,Z1010⟩,⟨(R u96 Z1602 96),Z5445,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2389 112),(R (R Z6197 u35 35) u99 99),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3418,(R (R Z7229 u35 35) u99 99),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u3 Z317 3),Z3688,Z7491,(R u3 Z317 3)⟩,⟨Z1198,Z5058,Z1198,Z1198⟩,⟨(R u6 Z1934 6),Z5586,(R u6 Z1934 6),(R u6 Z1934 6)⟩,⟨(R u49 Z2694 49),Z6520,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3871,Z7662,(R (R Z562 u67 67) u73 73)⟩,⟨Z1354,Z5229,Z1354,Z1354⟩,⟨Z2138,Z5744,Z2138,Z2138⟩,⟨(R (R Z2968 u50 50) u57 57),Z6741,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z763,Z4804,Z763,Z763⟩,⟨(R u61 Z1485 61),Z5363,(R u61 Z1485 61),(R u61 Z1485 61)⟩,⟨(R u112 Z2280 112),Z5872,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3184,Z7101,Z3184,Z3184⟩⟩,⟨⟨Z1038,Z4936,Z1038,Z1038⟩,⟨(R u96 Z1643 96),Z5475,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2431 112),Z6276,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3454,(R (R Z7262 u35 35) u99 99),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u6 Z357 6),Z3761,(R (R Z7532 u35 35) u99 99),(R u6 Z357 6)⟩,⟨(R u96 Z1236 96),Z5100,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1977,Z5620,Z1977,Z1977⟩,⟨(R Z2759 u50 50),Z6560,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z614,Z4736,(R (R Z7703 u35 35) u99 99),Z614⟩,⟨Z1385,Z5264,Z1385,Z1385⟩,⟨Z2169,Z5771,Z2169,Z2169⟩,⟨Z3018,(R (R Z6784 u35 35) u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4837,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1520 32),Z5389,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2326,Z6014,Z2326,Z2326⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7148,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1095,Z4956,Z1095,Z1095⟩,⟨Z1712,Z5511,Z1712,Z1712⟩,⟨(R u48 Z2471 48),Z6349,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3519,(R (R Z7344 u35 35) u99 99),Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3528,Z7359,(R u66 (R u65 Z65 65) 66)⟩,⟨(R u6 Z1105 6),Z4961,(R u6 Z1105 6),(R u6 Z1105 6)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5521,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2476 112),(R (R Z6366 u35 35) u99 99),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z385,Z3767,(R (R Z7537 u35 35) u99 99),Z385⟩,⟨(R u96 Z1245 96),Z5114,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2006,Z5632,Z2006,Z2006⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R Z6574 u35 35) u99 99),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z622,Z4741,Z7716,Z622⟩,⟨Z1395,Z5279,Z1395,Z1395⟩,⟨Z2178,Z5784,Z2178,Z2178⟩,⟨(R u115 Z3030 115),Z6799,(R u115 Z3030 115),(R u115 Z3030 115)⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4852,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u32 Z1531 32),Z5395,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2336,Z6102,Z2336,Z2336⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7178,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z159,Z3613,Z7424,Z159⟩,⟨(R Z1147 u70 70),Z4982,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1856,Z5543,Z1856,Z1856⟩,⟨(R u115 (R u113 Z2614 113) 115),(R (R Z6413 u35 35) u99 99),(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩⟩,⟨⟨(R u66 Z496 66),Z3824,Z7591,(R u66 Z496 66)⟩,⟨Z1312,Z5143,Z1312,Z1312⟩,⟨(R u48 Z2045 48),Z5673,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u115 Z2820 115),Z6612,(R u115 Z2820 115),(R u115 Z2820 115)⟩⟩,⟨⟨Z671,Z4765,Z7761,Z671⟩,⟨(R u32 Z1418 32),Z5317,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2219,Z5825,Z2219,Z2219⟩,⟨Z3082,Z6841,Z3082,Z3082⟩⟩,⟨⟨Z967,Z4902,Z967,Z967⟩,⟨(R u32 Z1575 32),Z5423,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2362 48),Z6154,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3372,Z7212,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3656,Z7449,(R u6 Z263 6)⟩,⟨Z1185,Z5021,Z1185,Z1185⟩,⟨(R (R Z1897 u5 5) u33 33),Z5571,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2671,(R (R Z6458 u35 35) u99 99),Z2671,Z2671⟩⟩,⟨⟨Z522,Z3856,Z7644,Z522⟩,⟨Z1337,Z5189,Z1337,Z1337⟩,⟨Z2084,Z5723,Z2084,Z2084⟩,⟨Z2887,Z6680,Z2887,Z2887⟩⟩,⟨⟨Z736,Z4786,(R (R Z7787 u35 35) u99 99),Z736⟩,⟨(R u96 Z1456 96),Z5342,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2253 48),Z5856,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u61 Z3119 61),Z6866,(R u61 Z3119 61),(R u61 Z3119 61)⟩⟩,⟨⟨Z1018,Z4921,Z1018,Z1018⟩,⟨(R u96 Z1608 96),Z5456,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2404 48),Z6212,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3436,Z7242,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z335,Z3706,Z7508,Z335⟩,⟨(R u32 Z1209 32),Z5075,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1953,Z5599,Z1953,Z1953⟩,⟨Z2736,(R (R Z6536 u35 35) u99 99),Z2736,Z2736⟩⟩,⟨⟨Z590,Z3876,(R (R Z7688 u35 35) u99 99),Z590⟩,⟨Z1362,Z5242,Z1362,Z1362⟩,⟨Z2151,Z5749,Z2151,Z2151⟩,⟨Z2988,Z6753,Z2988,Z2988⟩⟩,⟨⟨Z771,Z4814,Z771,Z771⟩,⟨Z1503,Z5372,Z1503,Z1503⟩,⟨Z2292,Z5977,Z2292,Z2292⟩,⟨(R Z3208 u125 125),(R (R Z7128 u35 35) u99 99),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨Z1044,Z4941,Z1044,Z1044⟩,⟨(R u96 Z1648 96),Z5482,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2436 112),Z6304,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3491,Z7281,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u66 Z87 66) u70 70),Z3553,(R (R Z7365 u35 35) u99 99),(R (R u66 Z87 66) u70 70)⟩,⟨Z1122,Z4965,Z1122,Z1122⟩,⟨(R u66 Z1753 66),Z5526,(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨(R u112 Z2480 112),Z6380,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R Z400 u70 70),Z3774,Z7568,(R Z400 u70 70)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5119,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2019,Z5642,Z2019,Z2019⟩,⟨(R Z2786 u114 114),(R (R Z6580 u35 35) u99 99),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4745,(R (R Z7735 u35 35) u99 99),(R (R Z640 u5 5) u9 9)⟩,⟨Z1400,Z5288,Z1400,Z1400⟩,⟨Z2184,Z5790,Z2184,Z2184⟩,⟨Z3035,Z6808,Z3035,Z3035⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4861,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1535 32),Z5402,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2344 u125 125),Z6126,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3322,Z7185,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u66 Z179 66),Z3617,Z7430,(R u66 Z179 66)⟩,⟨Z1160,Z4995,Z1160,Z1160⟩,⟨(R Z1865 u99 99),Z5548,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨Z2645,Z6418,Z2645,Z2645⟩⟩,⟨⟨(R u66 Z500 66),Z3828,(R (R Z7598 u35 35) u99 99),(R u66 Z500 66)⟩,⟨Z1317,Z5147,Z1317,Z1317⟩,⟨(R u112 Z2058 112),Z5692,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u115 Z2832 115),Z6624,(R u115 Z2832 115),(R u115 Z2832 115)⟩⟩,⟨⟨(R u6 Z688 6),Z4770,(R (R Z7772 u35 35) u99 99),(R u6 Z688 6)⟩,⟨(R u32 Z1425 32),Z5326,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2231,Z5829,Z2231,Z2231⟩,⟨Z3098,(R (R Z6848 u35 35) u99 99),Z3098,Z3098⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4906,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u32 Z1579 32),Z5433,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2376 112),Z6164,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3380,(R (R Z7218 u35 35) u99 99),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u6 (R (R Z270 u2 2) u5 5) 6),Z3663,(R (R Z7456 u35 35) u99 99),(R u6 (R (R Z270 u2 2) u5 5) 6)⟩,⟨Z1189,Z5029,Z1189,Z1189⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5577,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R Z2680 u114 114),Z6476,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨(R u3 Z532 3),Z3862,(R (R Z7652 u35 35) u99 99),(R u3 Z532 3)⟩,⟨Z1342,Z5211,Z1342,Z1342⟩,⟨Z2110,Z5729,Z2110,Z2110⟩,⟨Z2892,Z6704,Z2892,Z2892⟩⟩,⟨⟨Z742,Z4792,(R (R Z7792 u35 35) u99 99),Z742⟩,⟨Z1466,Z5352,Z1466,Z1466⟩,⟨(R u48 Z2260 48),Z5862,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u61 (R Z3126 u57 57) 61),Z7050,(R u61 (R Z3126 u57 57) 61),(R u61 (R Z3126 u57 57) 61)⟩⟩,⟨⟨Z1025,Z4927,Z1025,Z1025⟩,⟨(R u32 Z1634 32),Z5464,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2408 48),Z6237,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3443,Z7249,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z3715,Z7516,(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1216 32),Z5088,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1962,Z5608,Z1962,Z1962⟩,⟨Z2748,Z6548,Z2748,Z2748⟩⟩,⟨⟨Z599,Z3880,Z7695,Z599⟩,⟨Z1374,Z5253,Z1374,Z1374⟩,⟨Z2159,Z5754,Z2159,Z2159⟩,⟨(R (R Z2996 u114 114) u121 121),Z6758,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z775,Z4820,Z775,Z775⟩,⟨Z1513,Z5376,Z1513,Z1513⟩,⟨Z2308,Z5992,Z2308,Z2308⟩,⟨Z3236,(R (R Z7138 u35 35) u99 99),Z3236,Z3236⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z4945,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R u96 Z1652 96),Z5488,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2461 48),Z6320,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3500,(R (R Z7298 u35 35) u99 99),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3560,Z7373,(R u3 (R u1 Z99 1) 3)⟩,⟨Z1130,Z4969,Z1130,Z1130⟩,⟨Z1831,Z5534,Z1831,Z1831⟩,⟨(R u112 Z2484 112),Z6388,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z459,Z3810,(R (R Z7579 u35 35) u99 99),Z459⟩,⟨(R (R Z1301 u73 73) u81 81),Z5126,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R Z2028 u99 99),Z5655,(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨Z2797,(R (R Z6586 u35 35) u99 99),Z2797,Z2797⟩⟩,⟨⟨Z648,Z4750,(R (R Z7739 u35 35) u99 99),Z648⟩,⟨Z1405,Z5304,Z1405,Z1405⟩,⟨Z2188,Z5802,Z2188,Z2188⟩,⟨Z3052,Z6816,Z3052,Z3052⟩⟩,⟨⟨(R u66 Z926 66),Z4875,(R u66 Z926 66),(R u66 Z926 66)⟩,⟨(R u96 Z1549 96),Z5408,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2348,(R (R Z6134 u35 35) u99 99),Z2348,Z2348⟩,⟨Z3331,(R (R Z7193 u35 35) u99 99),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u66 Z183 66),Z3632,Z7439,(R u66 Z183 66)⟩,⟨Z1168,Z5003,Z1168,Z1168⟩,⟨(R Z1869 u99 99),Z5558,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6428,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z504,Z3832,(R (R Z7602 u35 35) u99 99),Z504⟩,⟨Z1325,Z5160,Z1325,Z1325⟩,⟨(R u112 Z2067 112),Z5706,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2864,Z6641,Z2864,Z2864⟩⟩,⟨⟨Z707,Z4775,(R (R Z7777 u35 35) u99 99),Z707⟩,⟨(R u32 Z1432 32),Z5331,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2239 u99 99),Z5833,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3103,(R (R Z6852 u35 35) u99 99),Z3103,Z3103⟩⟩,⟨⟨Z999,Z4911,Z999,Z999⟩,⟨(R u96 Z1599 96),Z5437,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2386 112),Z6184,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3399,Z7223,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z308,Z3670,Z7479,Z308⟩,⟨Z1194,Z5053,Z1194,Z1194⟩,⟨Z1930,Z5582,Z1930,Z1930⟩,⟨(R u49 Z2688 49),(R (R Z6500 u35 35) u99 99),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z557,Z3868,(R (R Z7656 u35 35) u99 99),Z557⟩,⟨Z1351,Z5217,Z1351,Z1351⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z5737,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z2962,Z6735,Z2962,Z2962⟩⟩,⟨⟨Z748,Z4800,Z7813,Z748⟩,⟨(R u61 Z1482 61),Z5359,(R u61 Z1482 61),(R u61 Z1482 61)⟩,⟨(R u112 Z2274 112),Z5869,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3158,(R (R Z7073 u35 35) u99 99),Z3158,Z3158⟩⟩,⟨⟨Z1035,Z4933,Z1035,Z1035⟩,⟨(R u32 Z1639 32),Z5472,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2428 112),(R (R Z6258 u35 35) u99 99),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3449,(R (R Z7259 u35 35) u99 99),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z353,Z3758,Z7527,Z353⟩,⟨(R u96 Z1229 96),Z5093,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z1974 u70 70),Z5616,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨(R Z2755 u50 50),Z6553,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z611,Z4733,(R (R Z7700 u35 35) u99 99),Z611⟩,⟨Z1381,Z5261,Z1381,Z1381⟩,⟨Z2166,Z5766,Z2166,Z2166⟩,⟨Z3005,Z6766,Z3005,Z3005⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4829,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1517 u125 125),Z5383,(R Z1517 u125 125),(R Z1517 u125 125)⟩,⟨(R u61 Z2314 61),Z6005,(R u61 Z2314 61),(R u61 Z2314 61)⟩,⟨(R Z3261 u125 125),(R (R Z7142 u35 35) u99 99),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),Z4953,(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨(R u96 Z1656 96),Z5501,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2466 48),Z6336,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3514,Z7330,Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3572,Z7412,Z141⟩,⟨Z1143,Z4978,Z1143,Z1143⟩,⟨(R Z1839 u35 35),Z5539,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u115 (R u113 Z2602 113) 115),Z6408,(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩⟩,⟨⟨Z478,Z3820,Z7584,Z478⟩,⟨Z1307,Z5138,Z1307,Z1307⟩,⟨(R u48 Z2038 48),Z5665,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2810 u51 51),(R (R Z6596 u35 35) u99 99),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4757,Z7744,(R (R Z666 u69 69) u73 73)⟩,⟨Z1409,Z5311,Z1409,Z1409⟩,⟨Z2202,Z5815,Z2202,Z2202⟩,⟨Z3077,(R (R Z6830 u35 35) u99 99),Z3077,Z3077⟩⟩,⟨⟨(R u3 Z942 3),Z4888,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R u96 Z1559 96),Z5417,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2352 48),Z6142,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3339,(R (R Z7206 u35 35) u99 99),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z187,Z3641,Z7445,Z187⟩,⟨Z1177,Z5013,Z1177,Z1177⟩,⟨Z1879,Z5563,Z1879,Z1879⟩,⟨(R u115 Z2661 115),Z6440,(R u115 Z2661 115),(R u115 Z2661 115)⟩⟩,⟨⟨(R u3 Z517 3),Z3849,(R (R Z7634 u35 35) u99 99),(R u3 Z517 3)⟩,⟨Z1330,Z5183,Z1330,Z1330⟩,⟨(R u112 Z2074 112),Z5714,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2870,Z6664,Z2870,Z2870⟩⟩,⟨⟨(R Z721 u70 70),Z4780,(R (R Z7782 u35 35) u99 99),(R Z721 u70 70)⟩,⟨(R u96 Z1446 96),Z5336,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2243 48),Z5842,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u61 Z3109 61),Z6858,(R u61 Z3109 61),(R u61 Z3109 61)⟩⟩,⟨⟨Z1014,Z4917,Z1014,Z1014⟩,⟨(R u96 Z1603 96),Z5447,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2390 112),(R (R Z6198 u35 35) u99 99),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3420,Z7235,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u3 Z318 3),Z3697,(R (R Z7492 u35 35) u99 99),(R u3 Z318 3)⟩,⟨Z1199,Z5062,Z1199,Z1199⟩,⟨(R u6 Z1937 6),Z5588,(R u6 Z1937 6),(R u6 Z1937 6)⟩,⟨(R u61 (R u49 Z2698 49) 61),Z6524,(R u61 (R u49 Z2698 49) 61),(R u61 (R u49 Z2698 49) 61)⟩⟩,⟨⟨(R Z563 u67 67),Z3872,Z7663,(R Z563 u67 67)⟩,⟨Z1355,Z5234,Z1355,Z1355⟩,⟨Z2141,Z5745,Z2141,Z2141⟩,⟨(R (R Z2970 u50 50) u57 57),Z6743,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z764,Z4806,Z764,Z764⟩,⟨(R u61 Z1486 61),Z5365,(R u61 Z1486 61),(R u61 Z1486 61)⟩,⟨(R u112 Z2281 112),Z5943,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3201,(R (R Z7109 u35 35) u99 99),Z3201,Z3201⟩⟩,⟨⟨Z1039,Z4937,Z1039,Z1039⟩,⟨(R u96 Z1644 96),Z5476,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2432 112),Z6284,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3456,(R (R Z7263 u35 35) u99 99),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u6 Z365 6),Z3762,(R (R Z7533 u35 35) u99 99),(R u6 Z365 6)⟩,⟨(R u96 Z1238 96),Z5101,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1993,Z5624,Z1993,Z1993⟩,⟨Z2774,Z6561,Z2774,Z2774⟩⟩,⟨⟨Z616,Z4737,Z7706,Z616⟩,⟨Z1388,Z5265,Z1388,Z1388⟩,⟨Z2170,Z5773,Z2170,Z2170⟩,⟨(R (R Z3020 u51 51) u57 57),Z6786,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4839,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1521 32),Z5390,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2328,Z6018,Z2328,Z2328⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7155,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u6 Z1098 6),Z4957,(R u6 Z1098 6),(R u6 Z1098 6)⟩,⟨Z1723,Z5512,Z1723,Z1723⟩,⟨(R u112 Z2472 112),Z6354,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3521,(R (R Z7353 u35 35) u99 99),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3530,(R (R Z7362 u35 35) u99 99),(R u66 (R u65 Z69 65) 66)⟩,⟨(R u6 Z1112 6),Z4962,(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5522,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2477 112),(R (R Z6367 u35 35) u99 99),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z386,Z3769,Z7549,Z386⟩,⟨(R u96 Z1247 96),Z5116,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2007,Z5633,Z2007,Z2007⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R Z6576 u35 35) u99 99),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z628,Z4742,Z7724,Z628⟩,⟨Z1396,Z5280,Z1396,Z1396⟩,⟨Z2179,Z5785,Z2179,Z2179⟩,⟨Z3032,Z6802,Z3032,Z3032⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4854,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u32 Z1532 32),Z5396,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2339,Z6104,Z2339,Z2339⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7179 u35 35) u99 99),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z160,Z3614,(R (R Z7425 u35 35) u99 99),Z160⟩,⟨Z1148,Z4984,Z1148,Z1148⟩,⟨Z1858,Z5544,Z1858,Z1858⟩,⟨(R u115 (R u113 Z2616 113) 115),(R (R Z6414 u35 35) u99 99),(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩⟩,⟨⟨Z497,Z3825,Z7594,Z497⟩,⟨Z1314,Z5144,Z1314,Z1314⟩,⟨(R u48 Z2047 48),Z5679,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2821,Z6616,Z2821,Z2821⟩⟩,⟨⟨(R u6 Z676 6),Z4767,(R (R Z7769 u35 35) u99 99),(R u6 Z676 6)⟩,⟨(R u32 Z1419 32),Z5318,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2225,Z5826,Z2225,Z2225⟩,⟨Z3092,Z6842,Z3092,Z3092⟩⟩,⟨⟨(R u115 Z969 115),Z4903,(R u115 Z969 115),(R u115 Z969 115)⟩,⟨(R u32 Z1576 32),Z5424,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2363 48),Z6156,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3375,Z7215,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u6 Z267 6),Z3658,(R (R Z7453 u35 35) u99 99),(R u6 Z267 6)⟩,⟨Z1186,Z5022,Z1186,Z1186⟩,⟨Z1899,Z5573,Z1899,Z1899⟩,⟨Z2672,(R (R Z6460 u35 35) u99 99),Z2672,Z2672⟩⟩,⟨⟨(R u3 Z529 3),Z3859,Z7647,(R u3 Z529 3)⟩,⟨Z1338,Z5192,Z1338,Z1338⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5726,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2888,Z6684,Z2888,Z2888⟩⟩,⟨⟨Z737,Z4789,(R (R Z7788 u35 35) u99 99),Z737⟩,⟨(R u96 Z1457 96),Z5343,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2254 48),Z5857,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u61 Z3120 61),(R (R Z7044 u35 35) u99 99),(R u61 Z3120 61),(R u61 Z3120 61)⟩⟩,⟨⟨Z1019,Z4922,Z1019,Z1019⟩,⟨(R u32 Z1628 32),Z5457,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2405 48),Z6221,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3437,Z7243,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z336,Z3707,Z7512,Z336⟩,⟨(R u32 Z1210 32),Z5077,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1955,Z5600,Z1955,Z1955⟩,⟨Z2742,Z6540,Z2742,Z2742⟩⟩,⟨⟨Z591,Z3877,Z7689,Z591⟩,⟨Z1364,Z5246,Z1364,Z1364⟩,⟨Z2153,Z5751,Z2153,Z2153⟩,⟨Z2991,(R (R Z6755 u35 35) u99 99),Z2991,Z2991⟩⟩,⟨⟨Z772,Z4816,Z772,Z772⟩,⟨Z1504,Z5373,Z1504,Z1504⟩,⟨Z2295,Z5978,Z2295,Z2295⟩,⟨(R u61 Z3222 61),Z7130,(R u61 Z3222 61),(R u61 Z3222 61)⟩⟩,⟨⟨Z1057,Z4942,Z1057,Z1057⟩,⟨(R u96 Z1649 96),Z5483,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2437 112),Z6308,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3493,Z7284,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3555,(R (R Z7366 u35 35) u99 99),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1125,Z4966,Z1125,Z1125⟩,⟨(R u66 Z1756 66),Z5529,(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨(R u112 Z2481 112),Z6381,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R Z403 u70 70),Z3793,(R (R Z7569 u35 35) u99 99),(R Z403 u70 70)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5120,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R Z2024 u99 99),Z5649,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z2787,(R (R Z6581 u35 35) u99 99),Z2787,Z2787⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4746,(R (R Z7736 u35 35) u99 99),(R (R Z643 u5 5) u9 9)⟩,⟨Z1401,Z5291,Z1401,Z1401⟩,⟨Z2185,Z5792,Z2185,Z2185⟩,⟨(R u115 Z3042 115),(R (R Z6809 u35 35) u99 99),(R u115 Z3042 115),(R u115 Z3042 115)⟩⟩,⟨⟨Z920,Z4862,Z920,Z920⟩,⟨(R u96 Z1546 96),Z5404,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2345 u125 125),Z6128,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3324,Z7186,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u66 Z180 66),Z3618,Z7432,(R u66 Z180 66)⟩,⟨Z1161,Z4996,Z1161,Z1161⟩,⟨(R Z1866 u99 99),Z5550,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2646,Z6420,Z2646,Z2646⟩⟩,⟨⟨Z501,Z3829,(R (R Z7599 u35 35) u99 99),Z501⟩,⟨Z1321,Z5150,Z1321,Z1321⟩,⟨(R u112 Z2061 112),Z5701,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2837 u117 117),Z6632,(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨Z694,Z4771,(R (R Z7773 u35 35) u99 99),Z694⟩,⟨(R u32 Z1426 32),Z5328,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2236 u99 99),Z5830,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3099,(R (R Z6849 u35 35) u99 99),Z3099,Z3099⟩⟩,⟨⟨Z989,Z4907,Z989,Z989⟩,⟨(R u32 Z1580 32),Z5434,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2377 112),Z6172,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3394,Z7220,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u6 (R (R Z272 u2 2) u5 5) 6),Z3665,(R (R Z7457 u35 35) u99 99),(R u6 (R (R Z272 u2 2) u5 5) 6)⟩,⟨Z1190,Z5036,Z1190,Z1190⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5579,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u49 Z2682 49),Z6480,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z544,Z3863,(R (R Z7653 u35 35) u99 99),Z544⟩,⟨Z1343,Z5212,Z1343,Z1343⟩,⟨(R (R Z2130 u97 97) u121 121),Z5730,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z2946,Z6731,Z2946,Z2946⟩⟩,⟨⟨Z745,Z4793,(R (R Z7794 u35 35) u99 99),Z745⟩,⟨(R u61 Z1473 61),Z5353,(R u61 Z1473 61),(R u61 Z1473 61)⟩,⟨(R u48 Z2261 48),Z5863,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u61 (R Z3127 u57 57) 61),Z7051,(R u61 (R Z3127 u57 57) 61),(R u61 (R Z3127 u57 57) 61)⟩⟩,⟨⟨Z1028,Z4928,Z1028,Z1028⟩,⟨(R u32 Z1636 32),Z5465,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2409 48),Z6240,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3445,Z7251,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z3716,(R (R Z7522 u35 35) u99 99),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1218 32),Z5089,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1971,Z5609,Z1971,Z1971⟩,⟨Z2749,Z6549,Z2749,Z2749⟩⟩,⟨⟨Z600,Z3881,(R (R Z7697 u35 35) u99 99),Z600⟩,⟨Z1375,Z5258,Z1375,Z1375⟩,⟨Z2162,Z5760,Z2162,Z2162⟩,⟨(R (R Z2997 u114 114) u121 121),Z6761,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z777,Z4825,Z777,Z777⟩,⟨(R Z1514 u125 125),Z5380,(R Z1514 u125 125),(R Z1514 u125 125)⟩,⟨(R u61 Z2311 61),(R (R Z5994 u35 35) u99 99),(R u61 Z2311 61),(R u61 Z2311 61)⟩,⟨(R Z3258 u125 125),(R (R Z7139 u35 35) u99 99),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z1070,Z4946,Z1070,Z1070⟩,⟨(R u96 Z1653 96),Z5489,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2462 48),Z6324,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3509,Z7303,Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3561,Z7380,(R u3 (R u1 Z100 1) 3)⟩,⟨Z1134,Z4970,Z1134,Z1134⟩,⟨Z1832,Z5535,Z1832,Z1832⟩,⟨(R u112 Z2485 112),Z6392,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z471,Z3813,Z7580,Z471⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5127,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R Z2029 u99 99),Z5658,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨Z2807,(R (R Z6588 u35 35) u99 99),Z2807,Z2807⟩⟩,⟨⟨Z654,Z4751,Z7741,Z654⟩,⟨Z1406,Z5305,Z1406,Z1406⟩,⟨Z2189,Z5806,Z2189,Z2189⟩,⟨Z3054,Z6819,Z3054,Z3054⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4877,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1556 96),Z5413,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2349 48),(R (R Z6135 u35 35) u99 99),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3333,Z7200,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z184,Z3635,Z7440,Z184⟩,⟨Z1169,Z5005,Z1169,Z1169⟩,⟨Z1870,Z5559,Z1870,Z1870⟩,⟨(R (R Z2650 u50 50) u51 51),Z6429,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R u66 Z505 66),Z3842,(R (R Z7603 u35 35) u99 99),(R u66 Z505 66)⟩,⟨Z1327,Z5164,Z1327,Z1327⟩,⟨(R u112 Z2070 112),Z5707,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2865,Z6644,Z2865,Z2865⟩⟩,⟨⟨(R Z718 u70 70),Z4777,(R (R Z7778 u35 35) u99 99),(R Z718 u70 70)⟩,⟨(R u96 Z1440 96),Z5333,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2240 u99 99),Z5834,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3104,(R (R Z6853 u35 35) u99 99),Z3104,Z3104⟩⟩,⟨⟨Z1002,Z4912,Z1002,Z1002⟩,⟨(R u96 Z1600 96),Z5442,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2387 112),Z6193,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3412,Z7224,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z309,Z3680,Z7489,Z309⟩,⟨Z1195,Z5055,Z1195,Z1195⟩,⟨(R u6 Z1931 6),Z5583,(R u6 Z1931 6),(R u6 Z1931 6)⟩,⟨(R u61 (R u49 Z2692 49) 61),Z6512,(R u61 (R u49 Z2692 49) 61),(R u61 (R u49 Z2692 49) 61)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3869,(R (R Z7657 u35 35) u99 99),(R (R Z559 u67 67) u73 73)⟩,⟨Z1352,Z5224,Z1352,Z1352⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z5738,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z2965,(R (R Z6739 u35 35) u99 99),Z2965,Z2965⟩⟩,⟨⟨Z749,Z4801,Z7827,Z749⟩,⟨Z1483,Z5360,Z1483,Z1483⟩,⟨(R u112 Z2275 112),Z5870,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u61 Z3163 61),(R (R Z7086 u35 35) u99 99),(R u61 Z3163 61),(R u61 Z3163 61)⟩⟩,⟨⟨Z1036,Z4934,Z1036,Z1036⟩,⟨(R u32 Z1640 32),Z5473,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2429 112),(R (R Z6260 u35 35) u99 99),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3451,(R (R Z7260 u35 35) u99 99),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u6 Z354 6),Z3759,Z7528,(R u6 Z354 6)⟩,⟨(R u96 Z1232 96),Z5095,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z1975 u70 70),Z5617,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R Z2756 u50 50),Z6556,(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z612,Z4734,(R (R Z7701 u35 35) u99 99),Z612⟩,⟨Z1382,Z5262,Z1382,Z1382⟩,⟨Z2167,Z5767,Z2167,Z2167⟩,⟨Z3006,(R (R Z6770 u35 35) u99 99),Z3006,Z3006⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4831,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1518 u125 125),Z5384,(R Z1518 u125 125),(R Z1518 u125 125)⟩,⟨(R u61 Z2315 61),Z6008,(R u61 Z2315 61),(R u61 Z2315 61)⟩,⟨Z3262,(R (R Z7143 u35 35) u99 99),Z3262,Z3262⟩⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z4954,(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨(R u96 Z1657 96),Z5505,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2467 48),Z6340,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3515,(R (R Z7334 u35 35) u99 99),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z3575,Z7413,(R u3 Z146 3)⟩,⟨(R Z1144 u70 70),Z4979,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨(R Z1840 u35 35),Z5540,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u115 (R u113 Z2603 113) 115),Z6409,(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3821,Z7586,(R (R Z480 u2 2) u9 9)⟩,⟨Z1309,Z5139,Z1309,Z1309⟩,⟨(R u48 Z2039 48),Z5668,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2813 u51 51),Z6604,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨(R Z668 u69 69),Z4758,Z7745,(R Z668 u69 69)⟩,⟨Z1411,Z5312,Z1411,Z1411⟩,⟨Z2205,Z5816,Z2205,Z2205⟩,⟨Z3078,Z6836,Z3078,Z3078⟩⟩,⟨⟨(R u3 Z944 3),Z4893,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R u96 Z1560 96),Z5418,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2359 48),Z6148,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3340,Z7208,Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3652,Z7446,(R Z192 u67 67)⟩,⟨Z1178,Z5014,Z1178,Z1178⟩,⟨(R (R Z1893 u5 5) u33 33),Z5564,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u115 Z2662 115),Z6444,(R u115 Z2662 115),(R u115 Z2662 115)⟩⟩,⟨⟨Z518,Z3852,Z7635,Z518⟩,⟨Z1333,Z5184,Z1333,Z1333⟩,⟨(R u112 Z2076 112),Z5716,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2878,Z6668,Z2878,Z2878⟩⟩,⟨⟨(R Z723 u70 70),Z4782,(R (R Z7783 u35 35) u99 99),(R Z723 u70 70)⟩,⟨(R u96 Z1450 96),Z5337,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2247 48),Z5849,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u61 Z3113 61),Z6860,(R u61 Z3113 61),(R u61 Z3113 61)⟩⟩,⟨⟨Z1015,Z4918,Z1015,Z1015⟩,⟨(R u96 Z1604 96),Z5448,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2401,(R (R Z6200 u35 35) u99 99),Z2401,Z2401⟩,⟨Z3432,Z7238,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u3 Z319 3),Z3701,Z7497,(R u3 Z319 3)⟩,⟨Z1201,Z5068,Z1201,Z1201⟩,⟨(R u6 Z1942 6),Z5589,(R u6 Z1942 6),(R u6 Z1942 6)⟩,⟨(R u61 (R u49 Z2699 49) 61),Z6528,(R u61 (R u49 Z2699 49) 61),(R u61 (R u49 Z2699 49) 61)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3873,Z7669,(R (R Z564 u67 67) u73 73)⟩,⟨Z1356,Z5236,Z1356,Z1356⟩,⟨Z2144,Z5746,Z2144,Z2144⟩,⟨(R (R Z2971 u50 50) u57 57),Z6750,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z765,Z4807,Z765,Z765⟩,⟨Z1497,Z5368,Z1497,Z1497⟩,⟨(R u112 Z2285 112),Z5958,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3202,Z7113,Z3202,Z3202⟩⟩,⟨⟨Z1040,Z4938,Z1040,Z1040⟩,⟨(R u96 Z1645 96),Z5477,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2433 112),Z6288,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3460,Z7266,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u6 Z366 6),Z3763,(R (R Z7534 u35 35) u99 99),(R u6 Z366 6)⟩,⟨(R u96 Z1241 96),Z5102,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z1998 u35 35),Z5625,(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨Z2775,(R (R Z6569 u35 35) u99 99),Z2775,Z2775⟩⟩,⟨⟨Z617,Z4738,Z7707,Z617⟩,⟨Z1389,Z5266,Z1389,Z1389⟩,⟨Z2171,Z5775,Z2171,Z2171⟩,⟨(R (R Z3021 u51 51) u57 57),Z6794,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4840,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1522 32),Z5391,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2330,Z6020,Z2330,Z2330⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7163,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u6 Z1101 6),Z4958,(R u6 Z1101 6),(R u6 Z1101 6)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5513,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2473 112),Z6357,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3522,Z7355,Z3522,Z3522⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37179 ok37179)
