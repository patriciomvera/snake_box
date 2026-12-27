import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s21311 : Store4 := (node (node (node (node (node (node (lf 2113546) (lf 9371864822732938641460) (lf 2113546) (lf 2113546)) (node (lf 12819325087) (lf 1157560359734657128) (lf 12819325087) (lf 12819325087)) (node (lf 136905372803241) (lf 7785185330) (lf 136905372803241) (lf 136905372803241)) (lf 3490125)) (node (node (lf 117658348617879) (lf 9372026973210245202010) (lf 117658348617879) (lf 117658348617879)) (node (lf 1486237360156401674) (lf 129750157590536) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 62129856946281) (lf 9224480052113669275756) (lf 62129856946281) (lf 62129856946281)) (lf 7600770206279531741200)) (node (node (lf 161631296618535) (lf 909815644944941070) (lf 161631296618535) (lf 161631296618535)) (node (lf 1777877) (lf 1044913185855258638) (lf 1777877) (lf 1777877)) (lf 1144052860663447770) (lf 8043600157037493141532)) (node (node (lf 30239992635415) (lf 141298384650278) (lf 30239992635415) (lf 30239992635415)) (node (lf 6376087583) (lf 891797396399898650) (lf 6376087583) (lf 6376087583)) (lf 3457297) (lf 7600842277067709333544))) (node (node (node (lf 42334217707533) (lf 9371900852629469298742) (lf 42334217707533) (lf 42334217707533)) (node (lf 1564857) (lf 141304022384756) (lf 1564857) (lf 1564857)) (node (lf 1941613) (lf 1071984262045827122) (lf 1941613) (lf 1941613)) (lf 3309929)) (node (node (lf 50029859659787) (lf 141297310679048) (lf 50029859659787) (lf 50029859659787)) (node (lf 120960239378634) (lf 84670180179980) (lf 120960239378634) (lf 120960239378634)) (lf 8389566517) (lf 9372026932528314974224)) (node (node (lf 128105521160359) (lf 1157516373765963798) (lf 128105521160359) (lf 128105521160359)) (node (lf 9076798002144061472918) (lf 9076842997451894620174) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 114852675792886373586534460) (lf 8043744272225569259548)) (node (node (lf 1107989974220062870) (lf 141300532297778) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 761937) (lf 7785037860) (lf 761937) (lf 761937)) (lf 3490077) (lf 7600959370658021179432))) (node (node (node (lf 113261375897743) (lf 9298140900131284402234) (lf 113261375897743) (lf 113261375897743)) (node (lf 178126521466949) (lf 1062931982679457800) (lf 178126521466949) (lf 178126521466949)) (node (lf 139104127590605) (lf 1071967769371164740) (lf 139104127590605) (lf 139104127590605)) (lf 3408249)) (node (node (lf 10478164998020239958028) (lf 88520215609356) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 131405666967751) (lf 7785185292) (lf 131405666967751) (lf 131405666967751)) (lf 140204444672183) (lf 8043618169236979400728)) (node (node (lf 129754989985965) (lf 1157562553255018518) (lf 129754989985965) (lf 129754989985965)) (node (lf 67626206978075) (lf 1062931982679687190) (lf 67626206978075) (lf 67626206978075)) (lf 1056895) (lf 8855220868584682405918)) (node (node (lf 16711622809) (lf 108862456250436) (lf 16711622809) (lf 16711622809)) (node (lf 9445732885817342951584) (lf 137447141703716) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3506477) (lf 9298239969427482083368))) (node (node (node (lf 1482909) (lf 9298086866831360507980) (lf 1482909) (lf 1482909)) (node (lf 1646665) (lf 137447141163016) (lf 1646665) (lf 1646665)) (node (lf 140203907735759) (lf 1107994367904088134) (lf 140203907735759) (lf 140203907735759)) (lf 3383707)) (node (node (lf 1318945) (lf 8657993740) (lf 1318945) (lf 1318945)) (node (lf 5436416017) (lf 7305604285601620901902) (lf 5436416017) (lf 5436416017)) (lf 113643749955258445950812216) (lf 8043492070646436053020)) (node (node (lf 11879702697) (lf 91270269943844) (lf 11879702697) (lf 11879702697)) (node (lf 8389369947) (lf 84670180261914) (lf 8389369947) (lf 8389369947)) (lf 3350935) (lf 8043681222930297585694)) (node (node (lf 8389107757) (lf 141300532674630) (lf 8389107757) (lf 8389107757)) (node (lf 15503777959) (lf 909818391979180070) (lf 15503777959) (lf 15503777959)) (lf 3293509) (lf 9150485876150976970798)))) (node (node (node (node (lf 40134926082057) (lf 7896044233139708969014) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819226783) (lf 129753177555052) (lf 12819226783) (lf 12819226783)) (node (lf 9150666052579047833768) (lf 1044943972181000242) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3359063)) (node (node (lf 1253401) (lf 9372081028500401651824) (lf 1253401) (lf 1253401)) (node (lf 119860593524939) (lf 137447141703688) (lf 119860593524939) (lf 119860593524939)) (node (lf 132507192107241) (lf 1126035154961088628) (lf 132507192107241) (lf 132507192107241)) (lf 7379454313390888255504)) (node (node (lf 127005875364007) (lf 1157554856136638478) (lf 127005875364007) (lf 127005875364007)) (node (lf 12617996333166656798742) (lf 1125977980355887118) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 1135045110511911098) (lf 7600896313666168111132)) (node (node (lf 65424633159703) (lf 1044926383820439590) (lf 65424633159703) (lf 65424633159703)) (node (lf 6375989279) (lf 1062934182240288794) (lf 6375989279) (lf 6375989279)) (lf 3277079) (lf 7527082322370501181480))) (node (node (node (lf 25840603766799) (lf 9372026953419035902006) (lf 25840603766799) (lf 25840603766799)) (node (lf 1548449) (lf 7784726536) (lf 1548449) (lf 1548449)) (node (lf 68726792233005) (lf 1071986461069115442) (lf 68726792233005) (lf 68726792233005)) (lf 3285391)) (node (node (lf 10404368998033204142090) (lf 17247535112) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 129757137731789) (lf 91262820859916) (lf 129757137731789) (lf 129757137731789)) (lf 66528305913909) (lf 6715317487938654404632)) (node (node (lf 127555698237606) (lf 1157533965952270358) (lf 127555698237606) (lf 127555698237606)) (node (lf 5973385241) (lf 1125977980356427790) (lf 5973385241) (lf 5973385241)) (lf 2089087) (lf 9371927859933582409756)) (node (node (lf 8120639543) (lf 141300800766002) (lf 8120639543) (lf 8120639543)) (node (lf 1827033) (lf 7785185316) (lf 1827033) (lf 1827033)) (lf 3178789) (lf 9298059825442386935848))) (node (node (node (lf 26939175854089) (lf 9371864833728054919240) (lf 26939175854089) (lf 26939175854089)) (node (lf 179225630408775) (lf 1125984577425457160) (lf 179225630408775) (lf 179225630408775)) (node (lf 9298240007368016167116) (lf 1108013059601662020) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3506553)) (node (node (lf 17044242358287) (lf 88521021014028) (lf 17044242358287) (lf 17044242358287)) (node (lf 113813078204559) (lf 111058459639820) (lf 113813078204559) (lf 113813078204559)) (lf 140204310323383) (lf 9372062965723380514840)) (node (node (lf 12819226791) (lf 891801247240732698) (lf 12819226791) (lf 12819226791)) (node (lf 14832853195) (lf 1125982378402398230) (lf 14832853195) (lf 14832853195)) (lf 2105599) (lf 7379517371482252951582)) (node (node (lf 67623924949019) (lf 141303216980036) (lf 67623924949019) (lf 67623924949019)) (node (lf 15705358564) (lf 909818389160411174) (lf 15705358564) (lf 15705358564)) (lf 3359031) (lf 9372080988917983051816))) (node (node (node (lf 116560313417880) (lf 8855401038958056620110) (lf 116560313417880) (lf 116560313417880)) (node (lf 57729259970569) (lf 135247849619464) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203773485231) (lf 1062960570519355466) (lf 140203773485231) (lf 140203773485231)) (lf 3539327)) (node (node (lf 270353) (lf 141304022384652) (lf 270353) (lf 270353)) (node (lf 16174948559) (lf 8781343811501069385742) (lf 16174948559) (lf 16174948559)) (lf 1153058410315186392) (lf 9371657643955939688476)) (node (node (lf 11879686289) (lf 141300532297764) (lf 11879686289) (lf 11879686289)) (node (lf 8389369933) (lf 891797393312727066) (lf 8389369933) (lf 8389369933)) (lf 3514795) (lf 8855364983772758523934)) (node (node (lf 12685058221) (lf 1044946175029739594) (lf 12685058221) (lf 12685058221)) (node (lf 66528037642281) (lf 1044926380800540710) (lf 66528037642281) (lf 66528037642281)) (lf 3227975) (lf 9298086850338686091310)))) (node (node (node (node (lf 1812045835) (lf 7896107283534492270646) (lf 1812045835) (lf 1812045835)) (node (lf 516145) (lf 1157562559026380908) (lf 516145) (lf 516145)) (node (lf 15906726091) (lf 1107994367903711282) (lf 15906726091) (lf 15906726091)) (lf 3375457)) (node (node (lf 10330573028833030774792) (lf 88520753422358) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1679437) (lf 1071934784021839884) (lf 1679437) (lf 1679437)) (lf 9445818463007429755056) (lf 9371765723749927010320)) (node (node (lf 126456052433063) (lf 1107974028549603342) (lf 126456052433063) (lf 126456052433063)) (node (lf 14564384919) (lf 78073110757390) (lf 14564384919) (lf 14564384919)) (lf 68727732084829) (lf 9150422815860589019164)) (node (node (lf 135802102669479) (lf 91270270582822) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967038159) (lf 91262820859940) (lf 14967038159) (lf 14967038159)) (lf 3473689) (lf 8855256902879259574312))) (node (node (node (lf 9961448981879765196810) (lf 8043681238323460374586) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 2105529) (lf 909805195020582920) (lf 2105529) (lf 2105529)) (node (lf 139104127639757) (lf 130849669234738) (lf 139104127639757) (lf 139104127639757)) (lf 3408241)) (node (node (lf 102265185861787) (lf 141302814277640) (lf 102265185861787) (lf 102265185861787)) (node (lf 43435743043599) (lf 111055640870924) (lf 43435743043599) (lf 43435743043599)) (lf 8121147447) (lf 6862900447727854010392)) (node (node (lf 15772115117) (lf 1062938032812687382) (lf 15772115117) (lf 15772115117)) (node (lf 14564384981) (lf 1062931982679572502) (lf 14564384981) (lf 14564384981)) (lf 115457138711704186634747966) (lf 6862945487022662680606)) (node (node (lf 8120639513) (lf 141303216980018) (lf 8120639513) (lf 8120639513)) (node (lf 1810641) (lf 1107996566926999588) (lf 1810641) (lf 1810641)) (lf 3162407) (lf 8855364989270316662824))) (node (node (node (lf 82209907429036952849055752) (lf 9371900862525073948744) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 127007486189767) (lf 4563812360) (lf 127007486189767) (lf 127007486189767)) (node (lf 1957999) (lf 135247850012740) (lf 1957999) (lf 1957999)) (lf 3375485)) (node (node (lf 52228882915343) (lf 10804936716) (lf 52228882915343) (lf 52228882915343)) (node (lf 131405532684431) (lf 1126029657402867724) (lf 131405532684431) (lf 131405532684431)) (lf 1144050661371723958) (lf 6420178592157042720796)) (node (node (lf 105015105872015) (lf 1157552657918656538) (lf 105015105872015) (lf 105015105872015)) (node (lf 16846151899) (lf 1107967979624628246) (lf 16846151899) (lf 16846151899)) (lf 3162371) (lf 7600896314765679738910)) (node (node (lf 1126004373065261210) (lf 137449758998596) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16577798375) (lf 91267250143270) (lf 16577798375) (lf 16577798375)) (lf 3408193) (lf 9372026947921477763116))) (node (node (node (lf 47832447000599) (lf 9298239990318203011150) (lf 47832447000599) (lf 47832447000599)) (node (lf 128107668906183) (lf 108859436351496) (lf 128107668906183) (lf 128107668906183)) (node (lf 140203773255855) (lf 1126010965705261130) (lf 140203773255855) (lf 140203773255855)) (lf 6862891436130552741904)) (node (node (lf 1319057) (lf 141296773922830) (lf 1319057) (lf 1319057)) (node (lf 14698602709) (lf 78073110495246) (lf 14698602709) (lf 14698602709)) (lf 2056315) (lf 6862963500321660567580)) (node (node (lf 1378133375436881971) (lf 141303082745892) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14832853197) (lf 1071941381091901466) (lf 14832853197) (lf 14832853197)) (lf 3293449) (lf 8855419026968287068190)) (node (node (lf 4228341807) (lf 141300801110090) (lf 4228341807) (lf 4228341807)) (node (lf 1621361843598065704) (lf 1107976775718043686) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3490121) (lf 9150666020136072118318)))) (node (node (node (node (lf 5033385995) (lf 9371864823832450269238) (lf 5033385995) (lf 5033385995)) (node (lf 466993) (lf 1157562559160598638) (lf 466993) (lf 466993)) (node (lf 1958123) (lf 1071967769371164722) (lf 1958123) (lf 1958123)) (lf 3490145)) (node (node (lf 32437673631771) (lf 17247076360) (lf 32437673631771) (lf 32437673631771)) (node (lf 59928551710733) (lf 909809593067159564) (lf 59928551710733) (lf 59928551710733)) (lf 1007735) (lf 9150485859658302554128)) (node (node (lf 57727112241161) (lf 725164212468531222) (lf 57727112241161) (lf 57727112241161)) (node (lf 16577650887) (lf 891790799330131982) (lf 16577650887) (lf 16577650887)) (lf 68727329366109) (lf 8043699236229295472668)) (node (node (lf 1107989974287311014) (lf 1125991177113255974) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 778333) (lf 111055640870948) (lf 778333) (lf 778333)) (lf 3277083) (lf 8043618178033072422952))) (node (node (node (lf 95668115996815) (lf 8043708259921224646714) (lf 95668115996815) (lf 95668115996815)) (node (lf 9445588753034933305504) (lf 1125977980355592200) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 132507057823917) (lf 137447141703730) (lf 132507057823917) (lf 132507057823917)) (lf 3506545)) (node (node (lf 1286173) (lf 17247928328) (lf 1286173) (lf 1286173)) (node (lf 61029271330831) (lf 7785037836) (lf 61029271330831) (lf 61029271330831)) (lf 8523800631) (lf 7379454317788934766616)) (node (node (lf 15704998062) (lf 141297311449110) (lf 15704998062) (lf 15704998062)) (node (lf 16711885013) (lf 82467935895574) (lf 16711885013) (lf 16711885013)) (lf 9445881521099733975230) (lf 8043555122140730982430)) (node (node (lf 12416622761) (lf 135248588226610) (lf 12416622761) (lf 12416622761)) (node (lf 2105561) (lf 1108015258624950308) (lf 2105561) (lf 2105561)) (lf 3326247) (lf 9150548923247225389096))) (node (node (node (lf 1286297) (lf 9372026963314640552008) (lf 1286297) (lf 1286297)) (node (lf 117661570236615) (lf 129749620244488) (lf 117661570236615) (lf 117661570236615)) (node (lf 69826438094895) (lf 909835984165224518) (lf 69826438094895) (lf 69826438094895)) (lf 3473789)) (node (node (lf 8191075032088930599054) (lf 127554154201100) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8781650092566125265038) (lf 675618012786769934) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 66528440393833) (lf 7379409283991684235292)) (node (node (lf 3288702993) (lf 141297579884570) (lf 3288702993) (lf 3288702993)) (node (lf 138003407790235) (lf 8781713111068560949270) (lf 138003407790235) (lf 138003407790235)) (lf 3260675) (lf 9150422816960100646942)) (node (node (lf 4094074925) (lf 1157552660871446598) (lf 4094074925) (lf 4094074925)) (node (lf 16040911047) (lf 1062940778772856870) (lf 16040911047) (lf 16040911047)) (lf 3522881) (lf 9150404811357684154414))) (node (node (node (lf 100615985504407) (lf 9372081013107238862932) (lf 100615985504407) (lf 100615985504407)) (node (lf 127557846040777) (lf 1107996566926999560) (lf 127557846040777) (lf 127557846040777)) (node (lf 9372026984762365821102) (lf 1108013059601760360) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 6715326490739862650896)) (node (node (lf 160532187676709) (lf 141296774037518) (lf 160532187676709) (lf 160532187676709)) (node (lf 1786068) (lf 9076545759876487626766) (lf 1786068) (lf 1786068)) (lf 8389615675) (lf 6862972507520915324956)) (node (node (lf 12617973941) (lf 141303753916452) (lf 12617973941) (lf 12617973941)) (node (lf 14832803997) (lf 84670180524058) (lf 14832803997) (lf 14832803997)) (lf 3211535) (lf 9372026940224896368670)) (node (node (lf 4228243487) (lf 1126010968322555978) (lf 4228243487) (lf 4228243487)) (node (lf 136904835899593) (lf 111055641018418) (lf 136904835899593) (lf 136904835899593)) (lf 3260747) (lf 8043618184630142189620))))) (node (node (node (node (node (lf 22541666230281) (lf 9372026952319524274228) (lf 22541666230281) (lf 22541666230281)) (node (lf 12819292335) (lf 1126027460996972648) (lf 12819292335) (lf 12819292335)) (node (lf 132506789159081) (lf 135247849619506) (lf 132506789159081) (lf 132506789159081)) (lf 3359055)) (node (node (lf 117659959230615) (lf 9372081016405773746266) (lf 117659959230615) (lf 117659959230615)) (node (lf 1486237360290619402) (lf 1108015258624950280) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 111225898279995991998988336) (lf 1108016358136643694) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 8043492064049366286352)) (node (node (lf 161631833489447) (lf 1157536164438687758) (lf 161631833489447) (lf 161631833489447)) (node (lf 1810645) (lf 1062927584633176078) (lf 1810645) (lf 1810645)) (lf 1144052860663447738) (lf 9371765730346996776988)) (node (node (lf 65424633258023) (lf 891803996489564198) (lf 65424633258023) (lf 65424633258023)) (node (lf 8523604055) (lf 909811794909413402) (lf 8523604055) (lf 8523604055)) (lf 3490065) (lf 8855220874082240544808))) (node (node (node (lf 42334217805837) (lf 9371909859828724056118) (lf 42334217805837) (lf 42334217805837)) (node (lf 1564849) (lf 1157562559697469558) (lf 1564849) (lf 1564849)) (node (lf 68727060930637) (lf 127551134302258) (lf 68727060930637) (lf 68727060930637)) (lf 3342697)) (node (node (lf 50031738740763) (lf 10804822024) (lf 50031738740763) (lf 50031738740763)) (node (lf 129756332400842) (lf 1125984577425457164) (lf 129756332400842) (lf 129756332400842)) (lf 7852433461) (lf 9372062961325334003728)) (node (node (lf 101166882300070) (lf 88520752775190) (lf 101166882300070) (lf 101166882300070)) (node (lf 8120901719) (lf 1062927585170522126) (lf 8120901719) (lf 8120901719)) (lf 1153060609606779068) (lf 8855419025868775440412)) (node (node (lf 1515577) (lf 111055640870945) (lf 1515577) (lf 1515577)) (node (lf 1056857) (lf 135247849472036) (lf 1056857) (lf 1056857)) (lf 3359007) (lf 7896107275837910876200))) (node (node (node (lf 1187857) (lf 9371927876426256826426) (lf 1187857) (lf 1187857)) (node (lf 1630279) (lf 1107967979624251400) (lf 1630279) (lf 1630279)) (node (lf 139104127590573) (lf 111058459639876) (lf 139104127590573) (lf 139104127590573)) (lf 3424633)) (node (node (lf 14832345243) (lf 141296773742604) (lf 14832345243) (lf 14832345243)) (node (lf 114912858267791) (lf 137447141310476) (lf 114912858267791) (lf 114912858267791)) (lf 136905775440055) (lf 7896107267041817853976)) (node (node (lf 1433647) (lf 1157516374034399258) (lf 1433647) (lf 1433647)) (node (lf 52232909840411) (lf 1071939182068645910) (lf 52232909840411) (lf 52232909840411)) (lf 1056893) (lf 7600869293167915466782)) (node (node (lf 1531963) (lf 141300532297796) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 1126035154961088548) (lf 1892581) (lf 1892581)) (lf 3522861) (lf 9372026945722454507560))) (node (node (node (lf 1745053) (lf 9372026965513663807564) (lf 1745053) (lf 1745053)) (node (lf 57729259987013) (lf 108856349327368) (lf 57729259987013) (lf 57729259987013)) (node (lf 140203907735727) (lf 1126008766682005574) (lf 140203907735727) (lf 140203907735727)) (lf 3441023)) (node (node (lf 270367) (lf 17247928332) (lf 270367) (lf 270367)) (node (lf 7583965201) (lf 7453178238191565750286) (lf 7583965201) (lf 7583965201)) (lf 113643749955258445145505848) (lf 8855148809891132719132)) (node (node (lf 11879702673) (lf 10804936740) (lf 11879702673) (lf 11879702673)) (node (lf 6241869853) (lf 747682203894595610) (lf 6241869853) (lf 6241869853)) (lf 3416479) (lf 9150485867354883948574)) (node (node (lf 8389107741) (lf 1107994370789785670) (lf 8389107741) (lf 8389107741)) (node (lf 9076870068535266164902) (lf 9076707902657212792870) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342661) (lf 7896134300734210031662)))) (node (node (node (node (lf 1188989886728896521) (lf 8043618185729653817398) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 17114325167) (lf 141303082811500) (lf 17114325167) (lf 17114325167)) (node (lf 9150666052578913616040) (lf 1062958370958917682) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3424599)) (node (node (lf 10330428900450345598984) (lf 9372081032898448162936) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 128656686547147) (lf 1126035154961088520) (lf 128656686547147) (lf 128656686547147)) (lf 132507192107217) (lf 8855220860888101011472)) (node (node (lf 100067236446375) (lf 1157555955648282638) (lf 100067236446375) (lf 100067236446375)) (node (lf 12618104422856315822102) (lf 909805195021025294) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 1144052309766652090) (lf 7896044218846057807900)) (node (node (lf 93696104730989123407855654) (lf 1157552658723962918) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8523603999) (lf 1071941381495046170) (lf 8523603999) (lf 8523603999)) (lf 3375385) (lf 7379517376979811090472))) (node (node (node (lf 43432789811215) (lf 9298276005921082507318) (lf 43432789811215) (lf 43432789811215)) (node (lf 2105533) (lf 137447140851720) (lf 2105533) (lf 2105533)) (node (lf 1639371844329504812) (lf 129750157590578) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3309935)) (node (node (lf 10404369013426501148682) (lf 108862456250376) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1695823) (lf 91267250044940) (lf 1695823) (lf 1695823)) (lf 68727329169461) (lf 6862891440528599253016)) (node (node (lf 1044936280432255142) (lf 909815645481811990) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 8120901705) (lf 9224480000436622770190) (lf 8120901705) (lf 8120901705)) (lf 69827243729007) (lf 9372026939125384740892)) (node (node (lf 3825639449) (lf 141302814277682) (lf 3825639449) (lf 3825639449)) (node (lf 2105567) (lf 135247849619492) (lf 2105567) (lf 2105567)) (lf 3227941) (lf 9371846801737359360040))) (node (node (node (lf 44533509398537) (lf 8855365006862502707272) (lf 44533509398537) (lf 44533509398537)) (node (lf 179226167279687) (lf 3355738120) (lf 179226167279687) (lf 179226167279687)) (node (lf 9298240007368016167084) (lf 129750157590596) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3539321)) (node (node (lf 34636696870935) (lf 10804822028) (lf 34636696870935) (lf 34636696870935)) (node (lf 131405532717199) (lf 127551134302220) (lf 131405532717199) (lf 131405532717199)) (lf 140204310192311) (lf 9372080980121890029592)) (node (node (lf 11745419407) (lf 1157533966220705818) (lf 11745419407) (lf 11745419407)) (node (lf 16846135515) (lf 909809593067536406) (lf 16846135515) (lf 16846135515)) (lf 2105597) (lf 8043600158137004769310)) (node (node (lf 12685107355) (lf 10805477444) (lf 12685107355) (lf 12685107355)) (node (lf 15906709733) (lf 1044926379994791974) (lf 15906709733) (lf 15906709733)) (lf 3506487) (lf 9371765739143089799212))) (node (node (node (lf 1237015) (lf 9150548944137946316878) (lf 1237015) (lf 1237015)) (node (lf 99135754527527676485877768) (lf 1044943972181000200) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 140203773452495) (lf 1071967769774112842) (lf 140203773452495) (lf 140203773452495)) (lf 5829855753602429288464)) (node (node (lf 1319071) (lf 1157507577135939598) (lf 1319071) (lf 1319071)) (node (lf 14027432137) (lf 693632415725469710) (lf 14027432137) (lf 14027432137)) (lf 1153058410315055288) (lf 6715371533333206204444)) (node (node (lf 16174686381) (lf 111061479538724) (lf 16174686381) (lf 16174686381)) (node (lf 6241755165) (lf 909811792090644506) (lf 6241755165) (lf 6241755165)) (lf 3547567) (lf 9371873817837565493278)) (node (node (lf 12684992669) (lf 1157552661139882058) (lf 12684992669) (lf 12684992669)) (node (lf 62129453998121) (lf 1062940779310055462) (lf 62129453998121) (lf 62129453998121)) (lf 3293511) (lf 9371873826633658515502)))) (node (node (node (node (lf 5033271307) (lf 8855337975369133785142) (lf 5033271307) (lf 5033271307)) (node (lf 1056831) (lf 141303217029230) (lf 1056831) (lf 1056831)) (node (lf 1941739) (lf 1126008766681628722) (lf 1941739) (lf 1941739)) (lf 3408225)) (node (node (lf 972878685320454294) (lf 17247928353) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 51132458688581) (lf 78073110315020) (lf 51132458688581) (lf 51132458688581)) (lf 974965) (lf 8043618164838932889616)) (node (node (lf 1384489) (lf 1157560353694859278) (lf 1384489) (lf 1384489)) (node (lf 119311441649815) (lf 1107963581578117134) (lf 119311441649815) (lf 119311441649815)) (lf 68727732084797) (lf 9297996768450533867548)) (node (node (lf 105015642742935) (lf 141298385190950) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967038111) (lf 1071947978161569828) (lf 14967038111) (lf 14967038111)) (lf 3490073) (lf 9150404808059149271080))) (node (node (node (lf 9961593097067841052682) (lf 8855337977568157040698) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1450145) (lf 1071934784021839880) (lf 1450145) (lf 1450145)) (node (lf 139104127639725) (lf 1108016358136594482) (lf 139104127639725) (lf 139104127639725)) (lf 3441009)) (node (node (lf 119857371906203) (lf 141303082745864) (lf 119857371906203) (lf 119857371906203)) (node (lf 52232104534031) (lf 127550328553484) (lf 52232104534031) (lf 52232104534031)) (lf 69827109511255) (lf 7379409281792660979736)) (node (node (lf 12483674284) (lf 1071945232067444758) (lf 12483674284) (lf 12483674284)) (node (lf 14564384969) (lf 1071939182068531222) (lf 14564384969) (lf 14564384969)) (lf 115457138711704186634616894) (lf 7379454321087469649950)) (node (node (lf 12416639145) (lf 10805477426) (lf 12416639145) (lf 12416639145)) (node (lf 2105565) (lf 127551134302244) (lf 2105565) (lf 2105565)) (lf 3211559) (lf 9150512894450206359592))) (node (node (node (lf 936845490254913678) (lf 8855401035659521736776) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 127008023060679) (lf 108856349179912) (lf 127008023060679) (lf 127008023060679)) (node (lf 69826572574799) (lf 137447141703748) (lf 69826572574799) (lf 69826572574799)) (lf 3391869)) (node (node (lf 52231030431771) (lf 17247387660) (lf 52231030431771) (lf 52231030431771)) (node (lf 8781650092566125297862) (lf 135247850012684) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1144050661371592886) (lf 6641539521041959993372)) (node (node (lf 131403384938639) (lf 1071945232335880218) (lf 131403384938639) (lf 131403384938639)) (node (lf 16846119115) (lf 9076707893861119770646) (lf 16846119115) (lf 16846119115)) (lf 3187075) (lf 7896044219945569435678)) (node (node (lf 4094124077) (lf 141304022384708) (lf 4094124077) (lf 4094124077)) (node (lf 15638257863) (lf 1107976775717503014) (lf 15638257863) (lf 15638257863)) (lf 3440961) (lf 9372080991117006307372))) (node (node (node (lf 47832447049751) (lf 9372062995410194464846) (lf 47832447049751) (lf 47832447049751)) (node (lf 1044953874766045382) (lf 1107994367903711240) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 9372026984762366017742) (lf 9224480033421971603530) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 7600761199080276983824)) (node (node (lf 29140078370853) (lf 747686058359308302) (lf 29140078370853) (lf 29140078370853)) (node (lf 14631485652) (lf 1107963581577854990) (lf 14631485652) (lf 14631485652)) (lf 8523849851) (lf 8043555121041219354652)) (node (node (lf 1482805) (lf 141303216980004) (lf 1482805) (lf 1482805)) (node (lf 16980353243) (lf 84670180376602) (lf 16980353243) (lf 16980353243)) (lf 3326217) (lf 9150566932148176764958)) (node (node (lf 4228341791) (lf 1107996566926999585) (lf 4228341791) (lf 4228341791)) (node (lf 132506789404841) (lf 1125991174495961126) (lf 132506789404841) (lf 132506789404841)) (lf 3162443) (lf 9372062977818008420398)))) (node (node (node (node (lf 42334217674763) (lf 7896134305132256542774) (lf 42334217674763) (lf 42334217674763)) (node (lf 1056817) (lf 135250735710324) (lf 1056817) (lf 1056817)) (node (lf 16846250187) (lf 111058459639858) (lf 16846250187) (lf 16846250187)) (lf 3514795)) (node (node (lf 50029859676187) (lf 88520215609352) (lf 50029859676187) (lf 50029859676187)) (node (lf 100344827939109294114947084) (lf 82471156891660) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 974899) (lf 9371864802941729341456)) (node (node (lf 57727112224777) (lf 1157509776696098838) (lf 57727112224777) (lf 57727112224777)) (node (lf 14430036119) (lf 909805197839646734) (lf 14430036119) (lf 14430036119)) (lf 68727329366077) (lf 9371864809538799108124)) (node (node (lf 1107989974287310998) (lf 1157562554328760358) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 778329) (lf 127550328553508) (lf 778329) (lf 778329)) (lf 3391773) (lf 8855274917277769089064))) (node (node (node (lf 113260302041231) (lf 8043744288718243676218) (lf 113260302041231) (lf 113260302041231)) (node (lf 1459212463857270853) (lf 82466727706632) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 139104396091597) (lf 1126035154961088562) (lf 139104396091597) (lf 139104396091597)) (lf 3539313)) (node (node (lf 33537051025421) (lf 135250735710216) (lf 33537051025421) (lf 33537051025421)) (node (lf 100948774286038799349235726) (lf 135247849472012) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 69826975031351) (lf 7379517368183718068248)) (node (node (lf 1417261) (lf 1107974029086474262) (lf 1417261) (lf 1417261)) (node (lf 16711885001) (lf 891795194289471510) (lf 16711885001) (lf 16711885001)) (lf 9445881521099197104318) (lf 6862972508620426952734)) (node (node (lf 16711622837) (lf 141303753916466) (lf 16711622837) (lf 16711622837)) (node (lf 1777825) (lf 130849669234724) (lf 1777825) (lf 1777825)) (lf 3506473) (lf 8855419032465845207080))) (node (node (node (lf 1482905) (lf 9372062992111659581512) (lf 1482905) (lf 1482905)) (node (lf 126457663258823) (lf 130849266089992) (lf 126457663258823) (lf 126457663258823)) (node (lf 1648379043718479918) (lf 1044943972986585158) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3506557)) (node (node (lf 8191210140627843104918) (lf 141303082745868) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5436465169) (lf 675618013994729486) (lf 5436465169) (lf 5436465169)) (lf 66528440393817) (lf 7526983236581629083676)) (node (node (lf 7583703085) (lf 1107974029354909722) (lf 7583703085) (lf 7583703085)) (node (lf 9224371956933029609626) (lf 1107967979625021462) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3293443) (lf 9297996769550045495326)) (node (node (lf 4094074909) (lf 1157554859894734918) (lf 4094074909) (lf 4094074909)) (node (lf 16040911015) (lf 91267250290726) (lf 16040911015) (lf 16040911015)) (lf 3547567) (lf 8043618181331607306286))) (node (node (node (lf 118208171548823) (lf 9150666042126304673878) (lf 118208171548823) (lf 118208171548823)) (node (lf 1663051) (lf 1071984262045827080) (lf 1663051) (lf 1663051)) (node (lf 9372026984762097385646) (lf 9224480049914646020200) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 6862900443329807499280)) (node (node (lf 1368103) (lf 141296774184974) (lf 1368103) (lf 1368103)) (node (lf 1786070) (lf 78069889384462) (lf 1786070) (lf 1786070)) (lf 68727731871803) (lf 8043564128240474112028)) (node (node (lf 1499191) (lf 137449758998564) (lf 1499191) (lf 1499191)) (node (lf 6376087639) (lf 8560181047596826542106) (lf 6376087639) (lf 6376087639)) (lf 3244303) (lf 9372062969021915398174)) (node (node (lf 8523341871) (lf 1157562556744679498) (lf 8523341871) (lf 8523341871)) (node (lf 136904835899561) (lf 127550328700978) (lf 136904835899561) (lf 136904835899561)) (lf 3293515) (lf 9371846808334429126708))))) (node (node (node (node (node (lf 40133852274697) (lf 9372062981116543303732) (lf 40133852274697) (lf 40133852274697)) (node (lf 12819292319) (lf 1157562558757945448) (lf 12819292319) (lf 12819292319)) (node (lf 136904835670185) (lf 137447141310514) (lf 136904835670185) (lf 136904835670185)) (lf 3457359)) (node (node (lf 963870386419859607) (lf 9298276037806919712880) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 120410416455883) (lf 130849669234696) (lf 120410416455883) (lf 120410416455883)) (node (lf 111225898279995991730552880) (lf 1126030756914561134) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 8855148803294062952464)) (node (node (lf 161631833538599) (lf 1044923633766301710) (lf 161631833538599) (lf 161631833538599)) (node (lf 1761367) (lf 78073110609934) (lf 1761367) (lf 1761367)) (lf 1144052860663316666) (lf 7379535384781250838556)) (node (node (lf 65424633258007) (lf 1157533967026012198) (lf 65424633258007) (lf 65424633258007)) (node (lf 6376054815) (lf 8707908122574102265882) (lf 6376054815) (lf 6376054815)) (lf 3522833) (lf 9150368779262130241576))) (node (node (node (lf 9887797121270329483274) (lf 9150666024534118629430) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1564833) (lf 3355541512) (lf 1564833) (lf 1564833)) (node (lf 68727060930605) (lf 1108013059601662002) (lf 68727060930605) (lf 68727060930605)) (lf 3244397)) (node (node (lf 50031738707979) (lf 10804936712) (lf 50031738707979) (lf 50031738707979)) (node (lf 1062970472298815690) (lf 3355738124) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 68727597867093) (lf 9372080975723843518480)) (node (node (lf 1044936280432255142) (lf 88520752922646) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 5973401625) (lf 9076861011850404134926) (lf 5973401625) (lf 5973401625)) (lf 9445872513899808129212) (lf 9150566931048665137180)) (node (node (lf 3825655861) (lf 111061479538738) (lf 3825655861) (lf 3825655861)) (node (lf 1056849) (lf 137447141163044) (lf 1056849) (lf 1056849)) (lf 3408159) (lf 8043681228427855724584))) (node (node (node (lf 9346855575561) (lf 9150666026733141884986) (lf 9346855575561) (lf 9346855575561)) (node (lf 1468220762757857351) (lf 84665750994952) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 130307497500845) (lf 1107996566926999620) (lf 130307497500845) (lf 130307497500845)) (lf 3449251)) (node (node (lf 990895282853224602) (lf 88520752545804) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 122609439695047) (lf 909835981346619404) (lf 122609439695047) (lf 122609439695047)) (lf 136905775308983) (lf 9371909843336049639448)) (node (node (lf 61026049777679) (lf 88521021210650) (lf 61026049777679) (lf 61026049777679)) (node (lf 67626341195803) (lf 82471157121046) (lf 67626341195803) (lf 67626341195803)) (lf 1056889) (lf 8043591150937750011934)) (node (node (lf 67624059232283) (lf 127554154201156) (lf 67624059232283) (lf 67624059232283)) (node (lf 1925349) (lf 91264028917798) (lf 1925349) (lf 1925349)) (lf 3506479) (lf 9298275998224501112872))) (node (node (node (lf 14295670941) (lf 9372062994310682837068) (lf 14295670941) (lf 14295670941)) (node (lf 40136939708425) (lf 111055641018376) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507191861423) (lf 1044946172009840714) (lf 132507191861423) (lf 132507191861423)) (lf 3473791)) (node (node (lf 270365) (lf 141303753916428) (lf 270365) (lf 270365)) (node (lf 14027448525) (lf 8559982882616152113166) (lf 14027448525) (lf 14027448525)) (lf 113643749955257345633878072) (lf 9150296715071022415900)) (node (node (lf 16174686383) (lf 17247387684) (lf 16174686383) (lf 16174686383)) (node (lf 6241820749) (lf 747682208323780634) (lf 6241820749) (lf 6241820749)) (lf 3449251) (lf 8043699237328807100446)) (node (node (lf 12685107373) (lf 1157560357452955718) (lf 12685107373) (lf 12685107373)) (node (lf 1908841) (lf 8707908129171172032550) (lf 1908841) (lf 1908841)) (lf 3162439) (lf 8855364992568851546158)))) (node (node (node (node (lf 1188989886728962057) (lf 8855274924974350483510) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 516157) (lf 1157560360003092588) (lf 516157) (lf 516157)) (node (lf 16040960235) (lf 1071965570347876402) (lf 16040960235) (lf 16040960235)) (lf 3539287)) (node (node (lf 10330573028833030774806) (lf 10805583884) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 128657491853515) (lf 78068681129996) (lf 128657491853515) (lf 128657491853515)) (lf 9445818464107209818288) (lf 7379517363785671557136)) (node (node (lf 126455515512999) (lf 88520216444942) (lf 126455515512999) (lf 126455515512999)) (node (lf 14564384967) (lf 1044913185855406094) (lf 14564384967) (lf 14564384967)) (lf 2072701) (lf 8043618171436002656284)) (node (node (lf 93696104730989123407855638) (lf 1157554857747251238) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14967070935) (lf 1107970178648277018) (lf 14967070935) (lf 14967070935)) (lf 3408153) (lf 7527091329569755938856))) (node (node (node (lf 43433863553039) (lf 9372062982216054931510) (lf 43433863553039) (lf 43433863553039)) (node (lf 1515697) (lf 78068681129992) (lf 1515697) (lf 1515697)) (node (lf 132507057873101) (lf 1108015258624950322) (lf 132507057873101) (lf 132507057873101)) (lf 3342703)) (node (node (lf 102815008792731) (lf 141300532297736) (lf 102815008792731) (lf 102815008792731)) (node (lf 61028331806735) (lf 4563812364) (lf 61028331806735) (lf 61028331806735)) (lf 2023543) (lf 8043483061248158040088)) (node (node (lf 127555698294953) (lf 1044923634303172630) (lf 127555698294953) (lf 127555698294953)) (node (lf 5973286937) (lf 82466727821334) (lf 5973286937) (lf 5973286937)) (lf 69827243663423) (lf 9372080982320913285148)) (node (node (lf 8120639541) (lf 129753177489458) (lf 8120639541) (lf 8120639541)) (node (lf 1826977) (lf 108859436351524) (lf 1826977) (lf 1826977)) (lf 3309861) (lf 9298077839840896450600))) (node (node (node (lf 82209907429036952849072140) (lf 9150512912042392404040) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 179226167328839) (lf 91262820859912) (lf 179226167328839) (lf 179226167328839)) (node (lf 9298240007368015970476) (lf 130849669234756) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3187075)) (node (node (lf 52228882915351) (lf 17247272972) (lf 52228882915351) (lf 52228882915351)) (node (lf 131406606491847) (lf 1108013059601661964) (lf 131406606491847) (lf 131406606491847)) (lf 135805189939383) (lf 6198817663272125448220)) (node (node (lf 16040452263) (lf 909815645750247450) (lf 16040452263) (lf 16040452263)) (node (lf 14832853147) (lf 1071939182068793366) (lf 14832853147) (lf 14832853147)) (lf 2105593) (lf 7379535385880762466334)) (node (node (lf 16845889723) (lf 17247928388) (lf 16845889723) (lf 16845889723)) (node (lf 15839592677) (lf 1062940778772709414) (lf 15839592677) (lf 15839592677)) (lf 3350935) (lf 8043618180232095678508))) (node (node (node (lf 30238650343447) (lf 9371909873022863589454) (lf 30238650343447) (lf 30238650343447)) (node (lf 99135754527527676485861384) (lf 1062958370958917640) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 140203773452463) (lf 9076870052035007725642) (lf 140203773452463) (lf 140203773452463)) (lf 5829873768000938803216)) (node (node (lf 1319069) (lf 725164211931660302) (lf 1319069) (lf 1319069)) (node (lf 14027432081) (lf 9224065669270903930894) (lf 14027432081) (lf 14027432081)) (lf 9445854497302006923448) (lf 6862945485923151052828)) (node (node (lf 32439284441139) (lf 127554154201124) (lf 32439284441139) (lf 32439284441139)) (node (lf 8389369885) (lf 1044919782925025306) (lf 8389369885) (lf 8389369885)) (lf 3178761) (lf 8043744273325080887326)) (node (node (lf 16980091037) (lf 1157555959674814538) (lf 16980091037) (lf 16980091037)) (node (lf 66527500509225) (lf 9076861025044543668262) (lf 66527500509225) (lf 66527500509225)) (lf 3342663) (lf 9150548926545760272430)))) (node (node (node (node (lf 1812062219) (lf 9150485880549023481910) (lf 1812062219) (lf 1812062219)) (node (lf 499769) (lf 1157560360137310318) (lf 499769) (lf 499769)) (node (lf 16846282987) (lf 1044946171204288562) (lf 16846282987) (lf 16846282987)) (lf 3440993)) (node (node (lf 1269787) (lf 137449759055994) (lf 1269787) (lf 1269787)) (node (lf 59928551710789) (lf 1125977980355592204) (lf 59928551710789) (lf 59928551710789)) (lf 1007733) (lf 7896107262643771342864)) (node (node (lf 22542605918217) (lf 1125988427059118094) (lf 22542605918217) (lf 22542605918217)) (node (lf 14967038151) (lf 1125977980356034574) (lf 14967038151) (lf 14967038151)) (lf 68727732019293) (lf 9371783744745506291740)) (node (node (lf 135802505322663) (lf 1107976778603741222) (lf 135802505322663) (lf 135802505322663)) (node (lf 17114587343) (lf 4563812388) (lf 17114587343) (lf 17114587343)) (lf 3522841) (lf 9371765736944066543656))) (node (node (node (lf 9961593105864873598986) (lf 9150485882748046737466) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 2105521) (lf 78073110315016) (lf 2105521) (lf 2105521)) (node (lf 130307900154029) (lf 1126030756914511922) (lf 130307900154029) (lf 130307900154029)) (lf 3457393)) (node (node (lf 981886983952629915) (lf 130852689133576) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 61028197556239) (lf 129749620244492) (lf 61028197556239) (lf 61028197556239)) (lf 69827109511223) (lf 8043492068447412797464)) (node (node (lf 15704899756) (lf 1157555956185153558) (lf 15704899756) (lf 15704899756)) (node (lf 16711885015) (lf 1107967979624366102) (lf 16711885015) (lf 16711885015)) (lf 115457138711704186097745982) (lf 8043537107742221467678)) (node (node (lf 12416639129) (lf 17247928370) (lf 12416639129) (lf 12416639129)) (node (lf 1810593) (lf 1071986461069115428) (lf 1810593) (lf 1810593)) (lf 3227943) (lf 9371873823335123632168))) (node (node (node (lf 936845490254913678) (lf 9150548940839411433544) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 127008023109831) (lf 111055640870920) (lf 127008023109831) (lf 127008023109831)) (node (lf 69826572574767) (lf 1126035154961088580) (lf 69826572574767) (lf 69826572574767)) (lf 3416479)) (node (node (lf 86441664369572614550765582) (lf 108862456250380) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8191291231262545068174) (lf 137447141703692) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1117028512710705334) (lf 6715326497336932417564)) (node (node (lf 8781505959783715618958) (lf 1157555956453589018) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698504347) (lf 9224281846451064619030) (lf 14698504347) (lf 14698504347)) (lf 3195139) (lf 8043618172535514284062)) (node (node (lf 4094124061) (lf 1157536168196784198) (lf 4094124061) (lf 4094124061)) (node (lf 15638257831) (lf 1125991174495420454) (lf 15638257831) (lf 15638257831)) (lf 3473729) (lf 7600878309163263246382))) (node (node (node (lf 1252047977422454807) (lf 9372081009808703979598) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 118761216090310) (lf 1044946171204288520) (lf 118761216090310) (lf 118761216090310)) (node (lf 9372026984762366017710) (lf 1071984262448529512) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 8043483056850111528976)) (node (node (lf 160531650773029) (lf 1157516373229092878) (lf 160531650773029) (lf 160531650773029)) (node (lf 14631485652) (lf 747675606824828942) (lf 14631485652) (lf 14631485652)) (lf 69827377979483) (lf 9297933718055750565916)) (node (node (lf 33538661834789) (lf 10805477412) (lf 33538661834789) (lf 33538661834789)) (node (lf 14832804045) (lf 1107970178647736346) (lf 14832804045) (lf 14832804045)) (lf 3244301) (lf 9298140884738121613342)) (node (node (lf 8523341883) (lf 1107996567665557578) (lf 8523341883) (lf 8523341883)) (node (lf 128108608430249) (lf 9224480013630762303526) (lf 128108608430249) (lf 128108608430249)) (lf 3195211) (lf 9372080992216517935150)))) (node (node (node (node (lf 24740957921293) (lf 8855364996966898057270) (lf 24740957921293) (lf 24740957921293)) (node (lf 96718788214909369626001440) (lf 141303753916532) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2056427) (lf 1107996566926999602) (lf 2056427) (lf 2056427)) (lf 3539297)) (node (node (lf 50031738724379) (lf 141296773742600) (lf 50031738724379) (lf 50031738724379)) (node (lf 130306155323595) (lf 84665750994956) (lf 130306155323595) (lf 130306155323595)) (lf 1007667) (lf 8043708236831480463376)) (node (node (lf 89464347826477860678582280) (lf 88520752660502) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 16577650839) (lf 9076707889463073259534) (lf 16577650839) (lf 16577650839)) (lf 114852675792889672658288700) (lf 8043708243428550230044)) (node (node (lf 1107986675685179542) (lf 10805084210) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 778321) (lf 129749620244516) (lf 778321) (lf 778321)) (lf 3440925) (lf 9150422822457658785832))) (node (node (node (lf 113261375783055) (lf 8855419042361449857082) (lf 113261375783055) (lf 113261375783055)) (node (lf 178125984563269) (lf 891795194289242120) (lf 178125984563269) (lf 178125984563269)) (node (lf 139104396091565) (lf 108859436351556) (lf 139104396091565) (lf 139104396091565)) (lf 3252619)) (node (node (lf 51129237069837) (lf 141303753916424) (lf 51129237069837) (lf 51129237069837)) (node (lf 100949364644900102929432590) (lf 137447141163020) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140204444672231) (lf 7896026202248525037592)) (node (node (lf 59926403915789) (lf 1157560354231730198) (lf 59926403915789) (lf 59926403915789)) (node (lf 16711884953) (lf 909809593067388950) (lf 16711884953) (lf 16711884953)) (lf 9445881518900173848766) (lf 7600842271570151194654)) (node (node (lf 12416524441) (lf 137449758998578) (lf 12416524441) (lf 12416524441)) (node (lf 2105553) (lf 1108016358136594468) (lf 2105553) (lf 2105553)) (lf 3391789) (lf 9150566937645734903848))) (node (node (node (lf 1745049) (lf 9372081006510169096264) (lf 1745049) (lf 1745049)) (node (lf 126458200129735) (lf 7785037832) (lf 126458200129735) (lf 126458200129735)) (node (lf 1648386740299874350) (lf 1062958371496099910) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3539325)) (node (node (lf 8191210140627843104910) (lf 7784898572) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5436448785) (lf 675618017215954958) (lf 5436448785) (lf 5436448785)) (lf 66528440393785) (lf 7600770212876601507868)) (node (node (lf 3288670225) (lf 1125988427864424474) (lf 3288670225) (lf 3288670225)) (node (lf 6241869909) (lf 9224480004834669281302) (lf 6241869909) (lf 6241869909)) (lf 3318163) (lf 9371783745845017919518)) (node (node (lf 8389107765) (lf 1157555959406379078) (lf 8389107765) (lf 8389107765)) (node (lf 16577781959) (lf 1107976775717650470) (lf 16577781959) (lf 16577781959)) (lf 3178821) (lf 7600959373956556062766))) (node (node (node (lf 118209782161559) (lf 9372026971011221946454) (lf 118209782161559) (lf 118209782161559)) (node (lf 43435877294091) (lf 127551134302216) (lf 43435877294091) (lf 43435877294091)) (node (lf 9372022478413690945710) (lf 9076870070726705397868) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 7379409277394614468624)) (node (node (lf 30239724216359) (lf 891801246435426318) (lf 30239724216359) (lf 30239724216359)) (node (lf 1744981) (lf 891790796242960398) (lf 1744981) (lf 1744981)) (lf 8523833403) (lf 8043591149838238384156)) (node (node (lf 65424767508503) (lf 141304022384676) (lf 65424767508503) (lf 65424767508503)) (node (lf 6376087631) (lf 8707755000186771390490) (lf 6376087631) (lf 6376087631)) (lf 3375377) (lf 9372080983420424912926)) (node (node (lf 8523341855) (lf 1157555961688080488) (lf 8523341855) (lf 8523341855)) (node (lf 128108474212521) (lf 129749620391986) (lf 128108474212521) (lf 128108474212521)) (lf 3342667) (lf 7600977391653600460852))))) (node (node (node (node (node (lf 40134926016521) (lf 9372080995515052818484) (lf 40134926016521) (lf 40134926016521)) (node (lf 17114325175) (lf 1157555961956515948) (lf 17114325175) (lf 17114325175)) (node (lf 9150666052579048063176) (lf 909835981346619442) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3391829)) (node (node (lf 117659959279767) (lf 9372063014101892137072) (lf 117659959279767) (lf 117659959279767)) (node (lf 129206509478091) (lf 1108016358136594440) (lf 129206509478091) (lf 129206509478091)) (node (lf 111225898279994892218925104) (lf 9224480053213180903534) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 6715371526736136437776)) (node (node (lf 100617059377319) (lf 1062938032275816462) (lf 100617059377319) (lf 100617059377319)) (node (lf 65426780905495) (lf 1107963581577969678) (lf 65426780905495) (lf 65426780905495)) (lf 9372081034554964132026) (lf 7527109337371195686940)) (node (node (lf 65425170161687) (lf 1157536166049300518) (lf 65425170161687) (lf 65425170161687)) (node (lf 8523604047) (lf 1044919783730774042) (lf 8523604047) (lf 8523604047)) (lf 3211543) (lf 9371729708147047514152))) (node (node (node (lf 1171471) (lf 9298239977124063477814) (lf 1171471) (lf 1171471)) (node (lf 2105535) (lf 111055640559624) (lf 2105535) (lf 2105535)) (node (lf 62129722466349) (lf 1126027458379579442) (lf 62129722466349) (lf 62129722466349)) (lf 3211631)) (node (node (lf 10404224882845128286218) (lf 10805084168) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 129757137707210) (lf 7784923148) (lf 129757137707210) (lf 129757137707210)) (lf 68727597867061) (lf 5829873772398985314328)) (node (node (lf 127555161366694) (lf 891801246972297238) (lf 127555161366694) (lf 127555161366694)) (node (lf 8120901717) (lf 1107963581578510350) (lf 8120901717) (lf 8120901717)) (lf 1153060608667254972) (lf 9298140883638609985564)) (node (node (lf 3825655833) (lf 111059332055090) (lf 3825655833) (lf 3825655833)) (node (lf 106390194915959185433296928) (lf 130849266237476) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3490079) (lf 8855337967672552390696))) (node (node (node (lf 26939175854093) (lf 9372026955618059157562) (lf 26939175854093) (lf 26939175854093)) (node (lf 1468220762757857351) (lf 891797393312530440) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 139104127393965) (lf 127551134302276) (lf 139104127393965) (lf 139104127393965)) (lf 3473785)) (node (node (lf 1302559) (lf 141297310679052) (lf 1302559) (lf 1302559)) (node (lf 131405532717255) (lf 108859436351500) (lf 131405532717255) (lf 131405532717255)) (lf 140204310323415) (lf 9372026936926361485336)) (node (node (lf 91277957943850287122137102) (lf 141297579343898) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 67626072629275) (lf 1107967979624480790) (lf 67626072629275) (lf 67626072629275)) (lf 1056881) (lf 6863008537417445982238)) (node (node (lf 67624193450011) (lf 141302814277700) (lf 67624193450011) (lf 67624193450011)) (node (lf 1925351) (lf 891803990382493734) (lf 1925351) (lf 1925351)) (lf 3309875) (lf 9372062974519473537064))) (node (node (node (lf 1745077) (lf 9372081008709192351820) (lf 1745077) (lf 1745077)) (node (lf 57729259986953) (lf 7785185288) (lf 57729259986953) (lf 57729259986953)) (node (lf 140203773485263) (lf 9076843030437243453514) (lf 140203773485263) (lf 140203773485263)) (lf 3506559)) (node (node (lf 270361) (lf 137449758998540) (lf 270361) (lf 270361)) (node (lf 14027448521) (lf 8707556835206096961550) (lf 14027448521) (lf 14027448521)) (lf 136905775456473) (lf 9297870667660967264284)) (node (node (lf 11879686313) (lf 108862456250404) (lf 11879686313) (lf 11879686313)) (node (lf 8389369941) (lf 84666959151130) (lf 8389369941) (lf 8389369941)) (lf 3482023) (lf 8043708244528061857822)) (node (node (lf 16980091067) (lf 1157562556476244038) (lf 16980091067) (lf 16980091067)) (node (lf 66528037642313) (lf 8781695105466144456742) (lf 66528037642313) (lf 66528037642313)) (lf 3211591) (lf 9150512897748741242926)))) (node (node (node (node (lf 1006739467) (lf 9150422830154240180278) (lf 1006739467) (lf 1006739467)) (node (lf 516153) (lf 1126029660020228204) (lf 516153) (lf 516153)) (node (lf 16846266603) (lf 108859436351538) (lf 16846266603) (lf 16846266603)) (lf 3318163)) (node (node (lf 84628054252200188107210760) (lf 88520216551438) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 128657491869899) (lf 909805195020582924) (lf 128657491869899) (lf 128657491869899)) (lf 9445818464106941382832) (lf 7896026197850478526480)) (node (node (lf 126456052383911) (lf 141296774578190) (lf 126456052383911) (lf 126456052383911)) (node (lf 16577667287) (lf 1071934784022282254) (lf 16577667287) (lf 16577667287)) (lf 68727732084845) (lf 8855274910680699322396)) (node (node (lf 101717107859607) (lf 1157555957258895398) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967070927) (lf 1125984577426194458) (lf 14967070927) (lf 14967070927)) (lf 3424537) (lf 7896026211044618059816))) (node (node (node (lf 43433863667727) (lf 9372080996614564446262) (lf 43433863667727) (lf 43433863667727)) (node (lf 1515681) (lf 891790796242665480) (lf 1515681) (lf 1515681)) (node (lf 132507057873069) (lf 1126029657402867762) (lf 132507057873069) (lf 132507057873069)) (lf 3375473)) (node (node (lf 120407194837147) (lf 127554154201096) (lf 120407194837147) (lf 120407194837147)) (node (lf 61028197556295) (lf 108856349179916) (lf 61028197556295) (lf 61028197556295)) (lf 8523817079) (lf 6715326495137909162008)) (node (node (lf 12550791341) (lf 1157552657650221078) (lf 12550791341) (lf 12550791341)) (node (lf 8120901657) (lf 909809593067274262) (lf 8120901657) (lf 8120901657)) (lf 115457138711704186634747998) (lf 6715371534432717832222)) (node (node (lf 3825541145) (lf 141303082745906) (lf 3825541145) (lf 3825541145)) (node (lf 1810649) (lf 111058459639844) (lf 1810649) (lf 1810649)) (lf 3326245) (lf 9371864816135868874792))) (node (node (node (lf 82209907429036952849072136) (lf 9371873840927309676616) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 118211393167559) (lf 1071947978161569800) (lf 118211393167559) (lf 118211393167559)) (node (lf 9298240007367613317292) (lf 1108016358136594500) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3219847)) (node (node (lf 34636696870927) (lf 91270269943820) (lf 34636696870927) (lf 34636696870927)) (node (lf 122609439662223) (lf 129750157590540) (lf 122609439662223) (lf 122609439662223)) (lf 1144050661371723990) (lf 6346391615862070296604)) (node (node (lf 16040452239) (lf 1044923634571608090) (lf 16040452239) (lf 16040452239)) (node (lf 14967070923) (lf 82471157268502) (lf 14967070923) (lf 14967070923)) (lf 2105585) (lf 7527109338470707314718)) (node (node (lf 16845856923) (lf 141303753916484) (lf 16845856923) (lf 16845856923)) (node (lf 16040927463) (lf 1071947978161668134) (lf 16040927463) (lf 16040927463)) (lf 3375425) (lf 9371864818334892130348))) (node (node (node (lf 47830836387863) (lf 9150666037728258162766) (lf 47830836387863) (lf 47830836387863)) (node (lf 128107132035271) (lf 1071965570347876360) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407143362735) (lf 1107996566927343690) (lf 131407143362735) (lf 131407143362735)) (lf 6715317483540607893520)) (node (node (lf 1319065) (lf 88520215789582) (lf 1319065) (lf 1319065)) (node (lf 16174948553) (lf 78068681310222) (lf 16174948553) (lf 16174948553)) (lf 1153058409375531192) (lf 8043537106642709839900)) (node (node (lf 3691421747) (lf 141302814277668) (lf 3691421747) (lf 3691421747)) (node (lf 14832853205) (lf 1062934181702942746) (lf 14832853205) (lf 14832853205)) (lf 3211529) (lf 9371909846634584522782)) (node (node (lf 4228341815) (lf 111061479882826) (lf 4228341815) (lf 4228341815)) (node (lf 1621357445551554600) (lf 1071947978564812838) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3457353) (lf 9371909855430677545006)))) (node (node (node (node (lf 5033287691) (lf 9371846809433940754486) (lf 5033287691) (lf 5033287691)) (node (lf 499761) (lf 1126030759531855982) (lf 499761) (lf 499761)) (node (lf 16040943819) (lf 1062960569982206002) (lf 16040943819) (lf 16040943819)) (lf 3473761)) (node (node (lf 17044376608779) (lf 10804625416) (lf 17044376608779) (lf 17044376608779)) (node (lf 42336231399437) (lf 82466727706636) (lf 42336231399437) (lf 42336231399437)) (lf 958515) (lf 8043681215233716191248)) (node (node (lf 57727112241189) (lf 1157562552718147598) (lf 57727112241189) (lf 57727112241189)) (node (lf 14967038103) (lf 7453376396575170412558) (lf 14967038103) (lf 14967038103)) (lf 68727732019261) (lf 8043681221830785957916)) (node (node (lf 855785096552431766) (lf 1157560355305472038) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14966972575) (lf 108856349179940) (lf 14966972575) (lf 14966972575)) (lf 3195163) (lf 7379535391378320605224))) (node (node (node (lf 113811198828687) (lf 8043699252721969889338) (lf 113811198828687) (lf 113811198828687)) (node (lf 2105505) (lf 1107963581577674760) (lf 2105505) (lf 2105505)) (node (lf 139104396091621) (lf 135247850012722) (lf 139104396091621) (lf 139104396091621)) (lf 3482023)) (node (node (lf 119859250954395) (lf 10805477384) (lf 119859250954395) (lf 119859250954395)) (node (lf 61028197523471) (lf 130849266089996) (lf 61028197523471) (lf 61028197523471)) (lf 66528440148023) (lf 6715371531134182948888)) (node (node (lf 15704998060) (lf 88520753315862) (lf 15704998060) (lf 15704998060)) (node (lf 14564368585) (lf 7453232285785140805654) (lf 14564368585) (lf 14564368585)) (lf 140204578889967) (lf 6862963501421172195358)) (node (node (lf 16711622839) (lf 135250735710258) (lf 16711622839) (lf 16711622839)) (node (lf 1777873) (lf 129750157590564) (lf 1777873) (lf 1777873)) (lf 3309863) (lf 8855401018067335692328))) (node (node (node (lf 114361021759633) (lf 9298239987019668127816) (lf 114361021759633) (lf 114361021759633)) (node (lf 1035945575865450695) (lf 127550328553480) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 62129856700463) (lf 8560199086184591867974) (lf 62129856700463) (lf 62129856700463)) (lf 3441021)) (node (node (lf 87421577519247) (lf 111061479538700) (lf 87421577519247) (lf 87421577519247)) (node (lf 8781650092566125297806) (lf 1126035154961088524) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1144050110474928310) (lf 6862900449926877265948)) (node (node (lf 3288719377) (lf 88521021751322) (lf 3288719377) (lf 3288719377)) (node (lf 16846119067) (lf 1044917584707518486) (lf 16846119067) (lf 16846119067)) (lf 3227907) (lf 8855274911780210950174)) (node (node (lf 8389107771) (lf 1044943976006484038) (lf 8389107771) (lf 8389107771)) (node (lf 16577847527) (lf 1044926379994939430) (lf 16577847527) (lf 16577847527)) (lf 3506497) (lf 7896026214343152943150))) (node (node (node (lf 1252047979033116695) (lf 9372026969911710318676) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1044953874766045382) (lf 111058459639816) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 8855513644349823500462) (lf 9076870068527682142312) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 6198817656675055681552)) (node (node (lf 160532187643941) (lf 88520215904270) (lf 160532187643941) (lf 160532187643941)) (node (lf 1753300) (lf 747675611254013966) (lf 1753300) (lf 1753300)) (lf 69827377979451) (lf 6715398554930970476572)) (node (node (lf 64324987412517) (lf 17247928356) (lf 64324987412517) (lf 64324987412517)) (node (lf 16980353237) (lf 1125984577425653786) (lf 16980353237) (lf 16980353237)) (lf 3326221) (lf 9371927861033094037534)) (node (node (lf 4228309023) (lf 1157560357721391178) (lf 4228309023) (lf 4228309023)) (node (lf 136905372803301) (lf 108856349327410) (lf 136905372803301) (lf 136905372803301)) (lf 3244363) (lf 9371765743541136310324)))) (node (node (node (node (lf 42333143965709) (lf 9150512902146787754038) (lf 42333143965709) (lf 42333143965709)) (node (lf 1564861) (lf 137449758998644) (lf 1564861) (lf 1564861)) (node (lf 1925323) (lf 1126010965704917042) (lf 1925323) (lf 1925323)) (lf 3178857)) (node (node (lf 32437673615371) (lf 88520752545800) (lf 32437673615371) (lf 32437673615371)) (node (lf 1062970472298815690) (lf 1044919782924828684) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 8389599349) (lf 9371873810140984098832)) (node (node (lf 128104984289447) (lf 747686058896179222) (lf 128104984289447) (lf 128104984289447)) (node (lf 135804116066455) (lf 1044913186661007374) (lf 135804116066455) (lf 135804116066455)) (lf 114852675792889672121417788) (lf 8043735265026314502172)) (node (node (lf 9076653869361651826838) (lf 108862456250418) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761945) (lf 130849266090020) (lf 761945) (lf 761945)) (lf 3473693) (lf 7527172394363048755240))) (node (node (node (lf 927837191354318991) (lf 9150566947541339553850) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 178126521434181) (lf 909809593067159560) (lf 178126521434181) (lf 178126521434181)) (node (lf 132507057627309) (lf 1044946171204288580) (lf 132507057627309) (lf 132507057627309)) (lf 3375481)) (node (node (lf 10478164998020239958042) (lf 137449758998536) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 114912858300615) (lf 111055641018380) (lf 114912858300615) (lf 114912858300615)) (lf 140204444672215) (lf 9371765728147973521432)) (node (node (lf 11068532865974057410572) (lf 1125988427595989014) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1794139) (lf 1044917583901769750) (lf 1794139) (lf 1794139)) (lf 2105473) (lf 8043564129339985739806)) (node (node (lf 16711622825) (lf 141304022384690) (lf 16711622825) (lf 16711622825)) (node (lf 1712289) (lf 135247850012708) (lf 1712289) (lf 1712289)) (lf 3457325) (lf 9150666016837537234984))) (node (node (node (lf 14295670937) (lf 8855365009061525962828) (lf 14295670937) (lf 14295670937)) (node (lf 126458200178887) (lf 135247849472008) (lf 126458200178887) (lf 126458200178887)) (node (lf 132507192090799) (lf 9076870049835984470086) (lf 132507192090799) (lf 132507192090799)) (lf 3359103)) (node (node (lf 8191210140627843072142) (lf 10805477388) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 7583965257) (lf 693632411296284686) (lf 7583965257) (lf 7583965257)) (lf 66528306077753) (lf 7895918118056491204636)) (node (node (lf 7583703057) (lf 1157562553523453978) (lf 7583703057) (lf 7583703057)) (node (lf 6241869901) (lf 84665751076890) (lf 6241869901) (lf 6241869901)) (lf 3326211) (lf 7896107270340352737310)) (node (node (lf 4094009373) (lf 108862456627270) (lf 4094009373) (lf 4094009373)) (node (lf 16577781927) (lf 891803993469665318) (lf 16577781927) (lf 16577781927)) (lf 3195205) (lf 8855337970971087274030))) (node (node (node (lf 100066162573463) (lf 9372081014206750490710) (lf 100066162573463) (lf 100066162573463)) (node (lf 1486230763086635018) (lf 1108013059601661960) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1974385) (lf 1108015258625015916) (lf 1974385) (lf 1974385)) (lf 7526983229984559317008)) (node (node (lf 1324087980348211239) (lf 1157533965415399438) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1531287651155116117) (lf 909805195020877838) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 69827243499579) (lf 6863008536317934354460)) (node (node (lf 34638307680279) (lf 91270270042150) (lf 34638307680279) (lf 34638307680279)) (node (lf 8523604059) (lf 8781541976481743814682) (lf 8523604059) (lf 8523604059)) (lf 3440913) (lf 7379481348182792060968)) (node (node (lf 12819325111) (lf 141302814376040) (lf 12819325111) (lf 12819325111)) (node (lf 136905372803273) (lf 130849266237490) (lf 136905372803273) (lf 136905372803273)) (lf 3457357) (lf 9298077846437966217268))))))
set_option maxRecDepth 524288 in
private def p21311 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xee41de82750816152442d86c90f8e0024381456b937633144cb4429884610a43e8423b8a9e15341de83b9046a08c4091827507aa101a079c14b0219018611d85490a96219c2a78863046a08ac03081410f9e109445940ad8ad61612030c231046a152403087af024608ec2a588670a9e218c1de83b3046e08ac0a080570f9e1a6c21288db003a011438d8909018a052c09980ad0071018611d85490a96219c2a78863077a08dc11a822b0282015c3e7869b084a25c446d80f3003a2004030871a909308ac11a8140905b265c414c49b1301208620c8c8c9033152c2a481831a1a288a40bc54b0a9226bc4c0850f1a1a26fa3e5c98d0332060c05f423b903205cc2a5854f089a04ec2a4854d10ca219c43183bd07721f2c252844907860f2c40b84d907ce21241398ca5139e08ec4bc481792de205c4e347cb8a9e15242a688650f96218a40cc54b0a9e15242a6886510ce218c40084a70f97152c2a7844d027625dc22483cb13fe27341f383e90cab08f431ac7cb01e9166e2cd86550b19113e2b38634889b113c1e2844c8817102c1e184088e0722b4454826311611a4611a8231024902fe05f85490a9a20b42a788290a9620bc691881908461a4441084a514151a462a4854f1052152c4178d231032108c05f83bd046e08d402b88db0d22007c03187029a4702fc690c3bd07660aa268fc24b0f2b08fc23dc5dd0bc902fe2a4854d105a152c417823104561e5405f83cb08f627fa68dc15f05c6121a0eec1dd0a4133ee32088938caa194a40bc817048108ee11d88178bc616bc07c47f790be040a3e5c5ad0bc3183c2f040bf8a92153c2a58413089608c43e585490a9a20b42a5882f094e02fa3e5c1e90fed1e562a4854f1052153441683e7102e0f9435fc3bd077209e22cac56b0b2915a6118822b02f111ee25381790fed11e623d83c708f102fe05f89e10a920ef41dc88b9139a09d41328816817f02fc4718549076608ac11b80c50e060ef411a80571a3e1a4400f881905420b2401e814b1a3502fe04a85490a9e20a42a5882f112614fc11a822b0d7e1c0c1b681e3017e16842b4865b0a42108421281410f951afe2a480590d7e238c2a483bd046e08d411888b900ae347c34880030f2a048c0a58cfa9a3f243c2a483bd046e08d445c8055008a1a4268ec22b044e0a940e84d1b9326152411a823112ee22e409181150f29346600b827e9a2f279c1578a189a2b0f5c2394d1387b2097a688c0d7016515b6326856c9a1f152c2a48d0d8a020d5c1524d0b8636097a684ca19093a26c2224c54f0a96104c22446f5880213ba0f0c1e103ae074c37a41e18de207843894d0785d609d2309c6130181341611383ab01b9110622083c89a070e9c299865f0c2133ce2a68cf29a030dd415043f587ea0ff41e444918a9e124267fc5d1043933de67b821c99fb15ac30e45658aca190a309c3a70b36195430945bd8caa16f267dc123025a0f5408846078caa181a30cc5690c320e9a67cc3a905a9180630d860099ef173c32fc6610cbd161e327858699eb0f841e44cf3880a13ba466c8cd119608e24bec41b053d25ee4bd897d047133c60778ce9077208e2677c41d079133b61e583c883d307a40bc4ceb87c20442674c0ef0125339e1f0825e99cb00d466d85e899c7105466f4cd183c63342670c41919bf0f5c1e44cdd806a16d62da8cdb8c7a15ea66cc41f051d335e29b83d709ad335620a83c899a70f7412f4cd18a860db410e80c10ba2333e32a859a999b151c2428ccb843a18d431b85d4997f198430446038cc2180a2c4c6290b111e6e1de8237046a014a3cbc54f0a9a1e743cb83e70f3532ee30785ea90f732ec14145578aae000242fccc10b6116e62a7854d10f51576000855b8aba156a152c2a501f632fc2dc885e99870a0c655ccab049116e666188d28ac315842dc4cc3854a03ec65fc3d70aa532be2dc824d0ac217b22bcc64f0af120962a7854d07d60fb4412487b87d60fb443d45f78c7a17da152c54b0a92107415285008b5f15842d74ca3827632660008c9901f1207622c84551039251e01088da8be7051408242a581f60a942a985f311a7125c66145f381f6217c2a9c54d0a9208c411384cf09a20c740cb42a5883a152c1a9833f0a9e0f0c6518caf1352251c00c82a5135e1124225829102760a044b285f3136a154c2d480f5022e124c4d583d113750a96152885f9376124c4da42a59352234c14c842107660ef4152854f07560f741e882d3134226ac157848110bd32be20e8353194632bc65f4a1d892e2872664c493121d331e1e1854f0a9a0ef41dc83d304ea102a662c181127932be24b8caf1987126c50e4caf93e203ec2a783bd075608d411883dd07a20b4c4f08125195e27fc15784810f61330632685a8997f0f0c2a7854b197e112424b8a0a997f0ef465ec3b30541328e65189b0997700042fb8cb98c7a155a65bcc8f020132d625d87f2996712ec658c4b710e5329e653823c8bf7183c2fd4caf92ee045c4ff4cad85060934655cc970be932a61408241194f17cc2eec64d0bb932962a685490632133a651c4971425328624981891271325664a8a129927324c4f04c9f8312040a64ec0f71937000464cc5a90c9a154264bc64f0bcd32562498a149927124c4f24c9186360bea647c64f0b6532362a78549029a11d2645c2631391) (ReplayFast.packedGroup 6 0x152c2a4877d000e10a41de8235046e0154352802b10ea093c057805d05ed02be2a585490a9a222c365832f036210a416f8037077a08d411b80550d4a0b8c0af80e907a60f94121853f0756089c057806b0636342c046887f0102162c2c980dd0cc2186c3048639061212141bd845111060d5416b40af8a92152c1de8235046e10a400382df00aa1a941d58231044e037c3be802900561fd443a824f10fe112403780af114220bc001819f020e1f2216fc54b0a9215344458037046a08c416f83e9025a1f2216fc9ff12de152c2a48231045605e44d58177100d001e00380370a9615242a6888b10ba0f9c458854d08520f4c2a5854904ba00dc42e82df11160cac12183e704d617bc31b8591046e0ee41d58231044e169406f877d01c60c6445c8093117a1b2c26e80908b4b169421440078a96152442e8429046e0ef41dc8235046201543528005000e1b2c3e48093025a16961e9831b04b916861ee8ca4885315242a583bd046a08dc02a86a504770ee41de82750a9e15342a58549076610a4205823b07960aa438d88668b07108468d45698a96152443a80370fea115c2a5854910ea153c3fa8479005a242a2b1c61b0b0512960af82e3009911262a6854907a2133a214c0370a9615241de83b9046a08c409682770f921c0c42e43fd82960102191c31b010102be2a585490f9e02bc43f41dd8c36168205cc3bd0772097c12c83d304f102be038893c80cf107c1e440658902263202fc05f0e521c5405186e880bf017c3ae809b10850186665848680bf027404c8776808f262c5008183135500de03288e3008e15242a783bd046a08dc02b86a100ca0ecc11580370e5603141dc88b9008a243c02f86c7000a216415082a904ea1044164828f015e00ea02fc5490a9e00dc02c872a808f15242a783bd046a08dc02b86a100ca00dc39588b9008e1f0c001805e808f15242a78065008e018442c40658a92153c01b872b0a9622242a68887094a129c03240618a92153c1de8235046e015c35080370e5622e4002805f80b21b1a023c5490a9e0ef411a823700ae1a8402383b9109209e41fe8448808f01842a7854b0a921f442268429128d00de2a585490a9e0ef411b8235046208ac113804700d6015c67886a10d8e00dc030801f1132001400188590f86017c226842911b5017e11a822b0b0a0ff42248140806f0ef465e805f0a9e152401b8355110100de19f805f008e01ac05c854f0a92152c44483ab046e08d41158227083e336405980df006e0b2409a8067028101f61188227032e0f7c0cd405f808e01ac2a7854b0a920eac11b822701b61de402f8881013601f44af841b0a0101f62a585490a9e2224115822709e213ec400405f8a92153c0ee807d0d8e017c4ac407d8a92153c2a6888703ba152c444807d10ee12944ac407d8a92153c11383ab008e01ac11b80db00fa1de2178c1e306da147467d84e083bb15242a782270756011c035823701b61de404c884704560d4c0e8407d80de0bc443e405387a20f22023c54b0a92153c444836d008e158c29f854d110e194c0298d210a9e152411a822b00c201f40a087d10852008c46d407d808e158c329854b0a92153c444836d0a9a221c29f8053884207742b48802808f15242a780e50a9a221c2c680470d8e0cbc0d8808c808f15242a7804700b6200a023c5d10b4a16342a585490a9e22240f180e50a9a221c29f83bd046e08d425381ad115a1b1c320839b064621f449c807b00fa1de405f81f7043a035401380530d421afc2a78549077208c4108804701aa1de403d8ce88d7f15242a7854d110e1904191887d0736163445686c7035a17442d2854b1112078c072853f118e01ec03e8779017e07dc10e80d500922262320c5490a9a153c44381ad0a962224253853f0c8213941f285490a9a153c443823504621afc3d548ad835a0394197808c90cb039c45648518c8a163a2e9c5d3043920060e888468ff7039c04880510b93163c322857e80cb21dc032880280bf152c2a4854f1112153444384a5094e21dc02f88028b0319842e444ab8c36164a033c54f0a9a0ef41dc827500ce0f2c11d840a80cf0ee41de8275095615342a4858110b6214440089ff094e019c3fd4801877215241de82750b02153442d823504621eae09688628e070fac400469b93b227ac15789fc83bb129c0ee45818d361c0c4e18267138d12ae25584a507720ef413a854f0a9208d411888b9139a2784132885910ca1eac2c0812c90cb153c2a6811307d2102c4ff48638a9e152443183e710c9218e2a7854910c621622c2c235046204b2255c4ab0b0920162d186108d930e9c351c58f0c8a18522c2c5490a9a1b241de83b9046e08d413a858510b6015c35180050e0616061e5823a895715342a488b30956016c40245678ace1602459c54d0a920ef41dc89cd13c209d445c826510b5168e33085a2915b02442cd80c08f5f061405f469b8e0609a434d44298a9e152c2a484290f5e2222454c23504560504214871a8f9726bc5068231044e1f2a432c3ed0f85218e1f487aa9003001c45847d38a9615242a6888b0a9e22241de83b904f221741f3800511611f3e2a6854b0a92222c25b887e8f5f109c3e9471b8a9615242a78889077a08dc11a822b00ae050435287d30042109c46d44298a9e1524214469b84ca27622c2c54f0a9a)) (q (ReplayFast.packedGroup 6 0x15ee2a686bf0b7217ba22dc2b113d9019603283df0af615241e3854b08b6140403283e107b6052c1a987148ba328744dd445b80ca0f1c115822708b6052c09c81d107be0f841ed83b907561e0c19087290e29116e03283df0b1e245a063c6bf10aa0fa43d14065878e152c2a4806507ba1cac06380648173094405c40d787ba089c118819907a60f64129831b0ad6035c3518640889714ac05f868b1316062449740c787ba174203ec54f0a9600dc27a887080cb0f1c2a5854900fa140c28081cf067e0a9447a89430e820f5c1e883531316263c4c281c3078e0f0c2a7854b077a0eac1698987055e006414185f50bf2193c31486270b3202ac0638041028604bc22d844b00c91d062a483c70a961cae28181cf054a20b238ac237077a0eac11a82d30d8f015c01e44298a9e152421446a1991e177a348c9e7093227922c9c3ed10dd01f63be879100fa13e635089e680fb0f441eb854d0a9213e4348859100fa134c18e80d70d8e164c38a45a98a9e153439545938f2e0c142c88691078e0f0c2a7854b093a26ac34587410f4216a4097844b135e12042c98817136916a634583c70a9e153409a85a90e551e8634583c7026e16a43b447418a9e0ef41d584590e8203f422a835505a61ec23cbc98f1362060449a46c781ae1a8c2f5c49d1355035e4cd8a050f421a8a03ec3d7077a0eac266807d0e52035c16986c689f30f441e3854d0a9208ac11381d10272050c2f584d302f61ebc24e89ab09f21e5a3d7c99b12be23a400887ab820a156e000855b0b6d17ae115822703a20f441eb84cd063a34242f587af1336262c4c087ab12851ebe1138305078e08ac0e881370f421ebc4d587b30b521e5c27b86910b22164a2d4c13b08a609342f2864d12ca16a408b80f48f6726ac11a8231024a164434547af830224bc48d87ab83921e5e2a686910b221e5c3b483eb07d220d23d0c9bf030225022f5c22b044e07442f58715133517ae05f8305078e04e40a1854f0a9604142db860f0bd60934125845304c2203441384f7140a1a4435147918f220f8c11a82310246331a3c9c1830b1e26fa3c8c2270efa0f1c11583cf029e04e40e882270462066434885910f0615ac35186a48f0708dc1de823501ae015c01c477d922e127447c477988aa21ba25bc54f0a9212dc3f1473d903612d443546bf8a9e1cf22b5c6bf124215ac0c289808ed71a2c31a47698d16153c2a6859309ee1e5c42283ed1065164e2a7854d0a96164a3a0c54f0a9603f422a87c109ea1eea39ec7b70b72214a345c54d0a9200dc431868b07d6216a396c3e907d61f82395c7f10f060fb43ef472986aa0bea38dc355051d19063208a008e2b12744c046e9849a1b2e00085e70c9e1552363c237077a08d402b803a8d47153c2a686a3104a204c1f488148d7f32842b546a58b1e2812351c54f0a9a1e443c983e70f151a8624e89a08d371ec43d983e70f411a2e2a6854910c61f1a330c9fd0d3614ac22e42df8a9a152416f46538b1e288a321c54f0a9a1f9c3f283e70fb919064fe892f135614ac3d744b790da115443442df85be12dc25a84b30fad12de2a4854d05be02fc25b87ee8c6b08c41138199008e02fa304ccaf020917be1f387b88ba3163c2b445a5860a09322c9c8850f820fb442b4591877a0ee4139458f893213f624e89ba89f313f427c800689e713cc420458b88a61a2c01587408b07098c11e445988b2115c01b457b9992244a2b4ca230926288229fc02b005a1cfa242c54f0a921dac3b484550e7910a63ee884f08aa212a195c0c9006a000465c857a861300140ac801d0ff50b7e3ec8cb50fd908ee1758371078102be2a384848127078c28f407b874e201406a407981d2007c1b580c080b703940ef801d018101660d8832f074e1a8c04640078a9615242a6888b046e0ef411a80570d4a03a4049806b000e1b2c0d8832f00f219142c7808c800f0ef41dc800704f20f942a4854b046a08dc02b86a50a9a222c01b853f0766016c40381ad00b201743968879064e12a447184e5003e190c4338645055218cc2c14007800e024c2a4854b077a08d411b80570d4a153444580370a9e08c442e83e7015e1b2c02d880700ba08ec43c84a913fe102c09183d30296097403d8038815f152c2a4854d11160cac049806b077a08d411b80570d4a03a40d88079000a19142c7808e812715242a583bd046a08dc02b86a501d2153444583b90462024c36581b1065e01e4322858f015e21740028090815f15242a5823704620ee404986cb00f219142c783bd046a015c352854d11160cbc0d880e9015e1f240018090815f15242a583bd046a08dc02b86a504620ee404986cb0fa609d41e980070a9a222c29f832f03620f9403c86450c86138c25682350462089c091814b0336044203cc5490a960ef411a823700ae1a943e983e5006e14fc1d986331a36108415488a910cd01560a58138800f152c2a48237077a08d400380550d49001e03c82fd000e23c447d854b0a920174031889d11861b2c39680050006007431a823e80f3001c48784290a9615242a6888b046e0eac11a8231044e21e4254880705ee0c6c06f88eb0efa016c44e86cb000a000c036885d0f9220bc1278123020e15a2003c54b0a92153411b83bd077208d411880550d4a02bc049800700f601e441784d30f9e22f402288e4800f) (q (ReplayFast.packedGroup 6 0xb7c16c43eb825a04321f1c237077a08d40a586c685bf00bc1188227029609543c1819a854b1564000425582960442063c0fb005e154c12a80c7078a343c2b4425581f600bc2a9858e82131e5412440c781f6042406342538a96152428140c781f6021c2a7854d077a0eac1188227017e1074209841f04a60b4c0cc858f13f628644df8a231a2e09540c1881d018d095601b863509021f2a129c9dd13ca27644f382df0a5600da05fc02f0791021e0178821021200bc410882d08320ef42a4802f0a9e11cc1d58475029e0b5404382530d2210641de8549005e153c23983ab08ea053c16a808704a602fc1828728817f00bc2a4854f083211d40a184730556182405f84fd0c4d094e2a58549039e1afc2834109805e154a05cc9a1092e2782043c02f1042154c1de8549005e153c20c8473075611d40a782d51042021c4cb854b0a921dfc3be4087854a1a441528653005e15242a7841908e611d40a7882102860a9415580b9044e08c40cc82371a0a02fc1828086817f00bc2a4854f083211d40a1847305561e4c30440b99a3a0a942b58109017e27944f389a11296072405c40bf844e08c40cc856b017e3474152854d0a96194c05c84b3060e20ac27b89408213042447a89851242250c126801501923392084c60911fe252c4948015019233740824065846a08c4091802f0a9e15341de83b904ea1022017c065005e0f542c240b9844e08c40cc854d07720eac2b58321017e2024259880e80cb08c411a8123005d011e2a68549008e32c405f4047896612ec40f402f80ca009c1e3854b0a920ef41d5804707aa0f6c1f083df05b200bc4ec8a010d3602e40a1810904a61c6c12a8a05039e140a12ac9fd13b214ac12a866084a7019401382371a0a254400a86e906560c14043892e8173011c1ea83e107560ef4032802707b60b6401783df14021a6c05c89fd078e152409c842904a6073c502852b006e1ed43cd87030d3d094e1ea83e100ca0f6c34d83c70a961524115822712a2074400a85010f020cfc43d89ea805f011c1f083ab077a019401383db05b20f7c01789e5142a0adc05c80d6805f011c017810907c20eac1de8065004e0f6c16c83c70a9a08dc1f1868b01ae1a8c22d84b50f021c6c682879b04a60fac4ee852b13cd0fae15b8c8a87c702e402342df93ba12044ed402f808e02e40174255817e18ac65d8254805f08dc0328027078e011c1f083ab077a0f6c16c80d708b61c6c682854f0b261e6c016802f0d0a19f41f5867681730f841ea8590808f01940138227046a011c0aa83d7105a01940138227046a011c0aa83d701720f1c6878065004e089c11a804702aa0f5c1e782df0d49031e063860885bf01940138227046a011c0aa83d7046206641e38d0f07b20f3c237854d0a9608dc11582df0ed6035c35184b5030626fc4d082b113521c6c0e88d050ed21e6c12983eb0b721e7216fc065004e089c11a804702aa0f641e7859084ab15342a48cb30499094e3b1802b0d31035e2a7864101ae0fb41f4884a81af153c2a6886f07d62132023c065004e0f1c2a7854d0a9208dc02380d707b20f4c1ee8997140228540a2859304a21cb415a89f70e361e6c682858b0e55035e0238065004e0ef41d580d704a6265c1eb83d105b217e4396898a84a7035c02383c702720194013854f0a9a152c2a483bd0756343c68e825305b21c6c22d87eb0e5a1fa412a83d10816279451189f704c213d400b8cc284ab019422d83c71a1e15342a483e313b227f450289eb09ea005c14185f50c9e179c2d9824d0be60c140bd84d284a70f3c1eb8a010b22164a06bc0d71326125c4c040fd8232040a06bc04701ae01940a283c71a1e342206bc3d701730f1c6878652808f0f1c05c804707a603f416f80d704a6343c2c9898a81fb12b439e40d787a60f6416f82530636164c4fe844b1409011e41480b9095a0f1c09c8065004e0ef41d58231044e066468e82df060a011c1e782d901ae1c6c22d40478a9e15241f1859108f2164c15589d9008e182206bc7d50a9a15243f584b50fcd02e605c8829079e01941e38d0f028a126450c40c78966207a05cc4ad078e04e40328027046e08c411380fd07b2066405c898f13161164063871508aa073c1298d051286121406480871241031e1288255018d02e62568227046206641ec8065078e343c0a280d713fa26c40c180b90d4503f625683c702720194013854f0a920ef41d583e308f20b5407e88288f030f1c2a585490eff0d4c28040fd895a089c1188199078e343c68e83550b221dac07e857b893626aa07ec54f0a9a152c35180fd030612d43e287bf0af613d44df477d8932266a3a0c05d01011cf6118822703311cb62a7854d0f021f9c1f487e48e5700dc3f983e90f0d1c562a6854908b205144c58997133614ac01b887307d21ed22f5c5eb1409095611882271316265c34584bb04a91afe1ac82a488ab10a42a7854d08aa1a2a12ac1990d45031e032802707c2089c11a83d902aa0f741e9823104a20954063898b13fa28040a2819905bd115632084550c851a6e4ec82b713f916a639e886c8b2715342d4445588aa164a320c54f0a9a1a6a313c819137d17e64c282b7131d116e2fc845b13b916a62d4872d0f0a0f9c3bf457b8f7a0f9c3d240c78a9a15ec06345f9856a0adc4ea45ef8a1e27822dcc4f70f89) (ReplayFast.packedGroup 6 0xcdc19882568b730d5c17c45b38d9609220b1c16300ad149e0a185268b530abc13f45a7925e24b411c45a5912633fa120c29504820a042ccc2fd067e0be2204c4090aad165e182859385fa0bda2c8c3cf0791163e1ab82fa8b170aac23e40a9854a1124054404181b601022c2c3d904b515ee26c83f08aef0a6414a8aac8aeb05ac11b457395f60994516457185d2096a2b7ccf709d114ce13485328ad70f4c12d45698636342c12e82e704ba0bec13885528abf155c2a885f70a3d079e285850103ce08d22acc35d048106860db80dc833b0684110819c8a7714ec120430386060be228fc2610a3d155619f830505f5154e1a583510781154629d823c8a9f12041f74025847a009424285e28a9b329c13f454b8362011a2a4c11501e914f6246821c8a771774000453984ce092a29ac1b3033514ce14a823c8a630114012451f8a3e096a297c11b01e9149e0bd81108a4b050c23f84768a4701142ab84090049148630c86668a3f0aac13f451d81c6325c125450785620932281c48309fb113c1f544f981ca184a184c2e106110bc62a182f080b3039c02c44ef81ca3342049c543012513b62a686f489cb151427244e38a8a138a060c0e5018113ae2a0853289d3150429a44e18a8214ba269c5410a6103a62a284e080a303a4028404d81d20132243c547090d02460738090811b039c046408b81ce022a047c0e7011d12ee2a1851c896f150c29044b58a86147a241c547090512962ed85c2891f186c2f8448d8c36169a1d9c5cd076512162e6857688f317342b9446f8c1e15c222dc6370c09116631b85fe88ab18dc2df444b8c8a182a224c6290b3110a631e8624881318f42ba43fd8c9e15ba1f6c64d0c3d0e9e30e83a687d7185c1d343e38c2a0e9a1dec611074d08762eb821c8773175410e40018aa200021d9c55f0001038e2aa8000809f03a402740d581c603521d5c0e909490cae2a38d1a85bf0cdc68341e985d634020dcc1b903d1015e0788056818b03b406240df81d6037a06dc0eb01b5094e2a7848e846f153c24642358a96149a118c54d09dd08ae2a4853c844f153427640dd8a9a13aa06cc54d09d1035e07580d8818f03ac06e40bf8a9214ea043c5490a7101f62a5852480cb152c2914047843a0e9c67e85d8806f173c10e402f843a176c2ec4007805e152c2a48237077a0eac118822b044e021c01b800708920c74023841d04a614042a981cf06a6036c169817907fa019449489a113c2252c4b488ff019205dc22d874280cb011c2a48007083a152c2808353006e00bc03283bd010e0eac1698553044e112418e823704a6073c06d83fd067e0c142144065877a021c1d580470a92001c20e854b0a020d4c169802f0aa6089c01b8449063a08dc12981cf01b60ff41e483cb07660a7c115823102f226c44f6890b12e6281c4e48a1302ee116c22a404789f200bc01b8087077a0ecc1d58047083e0f241e5806500fa0b64154828a80fb107c03e40b9802a0caa023c037017e019401b83bd010e0eac169802f07920f2c03e80470812031c22c404787660ef414f822b046205e42a58a19136227b44b98a071392284c0bb82950a1e1ffa003cc93000e107401b802f079215242a5850106a6021c1e5833f1a1e20b4023807d192a102405c864f0bce16942a4841d0a9614041ab83ab044e08dc06e874105ed02e62fa88d3089501f611a822b0296050409a4047800e107468785490a9614041a9882d005e0ef404383ab05a60ee411882270642066c12a83eb0812011c2e84007806e021c05c89dd13ce2794295800707c601f205cc0d7017102fe1e2807c817300dc05f83ab077a021c16f82d9046a02e411582270e3607440a08136817f00dc1d583bd010e0b7c16c83ed081202fc1e5858f08b308ac118817907660ef414f8235044e26fc4fd897b13a62884508817708ab0a543fe43ed87560ef404382d9006e152c1d98a1913da242c22d83ed07960a7c50389c914260a54287886087db00dc03ec02f0a9e153403e43eb87560ef416c8a151216116c02342df80ca035c16f43e3879617bc4ed406580ca00da06bc02f0a9a00dc2a783c500fb01f420340b9805e153c2a683bd07720f2c13a840680fb0ef41dc8274806f02e4043802f0a9a15241de83ab006e133c18283e3083a104c20f82d30aa60fb41f58409049a179c32785f50bd6035c24e89af0896120403e43ed810e0f8c20e8d0887c700dc2a68549005e133c18e8305010e152c11b83bd0756089c1f182530a02154c0e181cf067e0d4c06d82d307fa0fb4214c409049a179c32785f50896125c487842913e1112e47c89a90853005c14143ed926a25544f680191216116c064824d0156179c327859687c7031c06bc9bf092e2882063c49d092a26d201bc54b0a92035c20f877f01ae107c2c780c7010e0ef41dc83ab0456089c5118a19140a266c1f6895f03a204e40a582d9122e0adc00a8273006e0c1437442df829604e4115822705be074206bc0c7010e0ef41d582d3105a10a41f184090ba2112c2bd83bd07721154083827301ad115601785850219112e0178235046204b40874037808e153c2a680d7006e041c25b864309661de2214c08719290fae01782350462052c1f54047808e15342a485a8806f15342a4803710e60f9c427440988b60abc48143ed883e021c1de83ab0e36)))) (q (q (ReplayFast.packedGroup 6 0x27427d86e6838b13c41d68225010e12b405f80f101da1bdc0e285130a2a026c33882e305b61c3c23087088a27084c19781b1076a08a4278807d0c3a150c1a2834101e2038407683bf046617fc30c83e50c9212440748513008e1aac04d867102be1c3a355c0f101d619ec0af8756838b0ed411484f100fa187410983ad044a02fc2288087095a1aac0e246f781d603b43ac809b0e21187607580ed0c391aae07880ed0a2a026c0fc86710df20b8c231870e8a2b03c4075867b05c60b6c3ab84610ea1084e07580ed01de1aac04d86b0838b08441078213068a0d0407580e101da0efc119832f0bfe18641f286490c721244074850f09061d5c04d870e831b13c41d6822509e602fc2288087095a0ed4114807d01e203ac07083bf046603bc0c684910fae07143aa869310821b0441f883d0a86078c0d8832f02be0b8c28a8595005e032c04641c581e203ac07081c5038e1ad404c87730eea1a0c37b87708faf03c407080ed01de1c3439387250cea1ab439181c5038e1bde2a181b1065e057c171802f0a2b192c31d80e90a1e120a0c6c4f1075a08942798087095a02fc1da822900fa03ac07683e50fae07240e281c70a2a06342c0c72501321dca0c6c6b5095a03c407080ed0a8a06c419784e30c7e191c3258581089e00bc3ee85ff0fbe02641c48385019a19d438e8721031a055c23884cb0ded1f7e22880f101d61a0c3bc81570ee2118c39f47dd88a203c407587dd01321a0c3bc82db0ee211843b347dd88a203c407686750ef20b6c39184610e3914561da822909e201f407580ed0fb21c9c288851514111f6604c836d0ee91ad607580ed01de1ad404c86ac8bff15140d8832f0bfe138a3ebc45101e203ac07080ed01de1d5434988410e1a1b0441f854306da06c419784e30c8e19242278779107a118441c838905b618623eac3bf0466100424844f381d603b4279805e8fa7013c2b383b889e70ed411484f100fa1f443e784f28a7b01b40d3853d01a91f4607580ed09fe13dc30f47cf81d603b427a861d8c3a1d6a3e5c41b06a618f417983750eba0f023e4c49b092e2efa3e3c33f051d082e105846d02aa0f7c1154477883211da3e2c41f051506ee0dd823082d305a402b47c3802a0eca3e0c419029e04e2199cd13066616123dfc25d05ce097a3dec40f0a151e563ca824685cb0a34172828e8f770ad443d464385ca0dc417d864305f11ee620b828e8f6f04f407a4609845e03ac11280ef00fe182404047b58f6a003c00a88c88f6b230400888ec8edf14dc68a46c581d603bc411876f00da1b123d9c3bf076a0f241e582a88f4b03c4075803a8f2f1e5c3d2801111be0d4c24a88e68f6303c4075814f059600fa3d7c0f101d60b2401d47a58f2e0d543d0c35312ba12544ab479b90be03d23cbc0eb01da1e5c0098019119218443cd479d913e045448e479781d603b446b80110f2e2532191c0eb01de0c8a3cdc8e7093a23423cbc61113f212544f7479390a2174a2cdc20d041e166c0604791852215423c3c17900d11e1617e80688f0703ac077873300da1ae2346c0f101de1e2c35d80030d191e061348263115506d60da810e8eff09a426c823f0e860fc22c8c3cb0b211df615886e8804b0a5c012477982be0b8c05745c983620cbc04785c9009d1dae01481f901a91da60d98161020e04aa3b1c1b101d11d7619b833104b91d0e2f086208e830b24145473d882e0b2c14540d9866a036239cc3d119dd0e3620f828b19b2096c12f8333871a0cca39bc29704791cb60a181348e57106409a472984d208f238ac04500150ec619d823082a70f6c0a98110854f0c7c04142a3854e0ec41514703872a02fa23cc4790bc50fee132823c837f06fc1fd812c8deb052c20c83db0d3f1a7c02a46cf86a60bea365c13903ca04d2363c41907b611f2199c33304751afe15a8282836f06dc11846a5883e1a8e1f081390d3f043409a81ff0366059a34dc13902ce04d21c9c39301bd1a6620f81368087010c01e416782ce079411c410b821a042c1e381ff02711a4607880eb0d17052c01c468586aa02ca330c2ab00750596174846502ca094a329c26307de092465d86208c9f0f8412d464d829a0f6c08846458726035a321c33107230e441e0464187ae14dc267463d86a60a3231bc1810a59130e0db81a10462130c2b44635898a0682315c31d05ed18a60df8cf28c4f16f409f41ad835a129c074445f885e117c11b459b8b36023219ec33d04610dc61b8837505f115a62078cec800f001c2b44553800e154a11dc00704750f0600383c08473001c11c462585220aac145461f8c0a1dd230ec09b0e25186e164828e8c2f0e2c0fe8d028c2b07f427446138e321d9404c88368c230d5c059460f8d9e1ce404e87368c1710740e781368b9b10742e64609863e0662302c84101321c9a2ffc56507c517e63a9874700e21ac22f8c4f50eb917be28d8046848b0c1412245eb895e13aa2e8c4ad09d5168608b8100800f17442d080068bcf217c08045d18ba2124c24d89b48bb7104c1e444df89be120a2ecc0c90069175e0cd810e8bab045c08145cf828a04022e6c1cf0271170e2f0823c8a63003c2984523801e148a296c55b0205137e2278664896f098c11e847b88f60922072c15f05c6078c1b680e50cb618e425a84b70906121c26f852d04390d6e1b7835a8b7f) (q (ReplayFast.packedGroup 6 0xc9403d40ff865e03fa0c6c0ed04520ed41b082350e2503fe07880ed0ce20b8c0af8547077603841df8619077a18e430180af057a0f941f3824304ee1c12067c0f101da034c04d86710142084c01b80eb042207f406780cb03f207dc02f86f90dfe117c1c3870f0dee0b8c2e480030aba1bb42db850d020e03fc253899908d214dc28740d381d603b40c6875501a620f417881fd03f2017c22f87da85e303b40c6870d01d61d541df823301a620f411b850d0c0a078c1b6845101de1b04178883f065e06c42fc80f10d2600dc070860d00be0e2c27486670cd2186401782db02ae20e423287da8c1b0efc119823701e21a4c075875501c2117c23087db1072055c1c482db008d174e1c5861481a703bc0c686c105e220fc2fc80ed0e1a03c434980eb0eaa038411483b50ba601660af832f0362078c02c80d3019a0874255808c80b3078c1b682e302be0cbc0d8804701960162178c5f9031a03bc36080ed0e1a03c434980eb0eaa00dc1dd822f01c208a41da82f1035e069c3cc880b0faa0e1c41e805f05c608d406e86290c0a12b4418836d065a185a2fcc18d01d61d540768229076a150c2e942f1831a17fc2fc82f101de1b04076870d01e21a4c0758755006e0eec11780e104520ed4119821d19fe15d44498831046a08c430283ff06da024c41e842502821f322ffc0eb0eaa03b40fe81f700be0e1c40545f981da063438680eb0eaa08a41da81e30ba708d4302457589560cb426942f181e21a4c0ae815f0f321f5441e418d806e03c407580e101da1ad40c6809903aa1a0c178839b07460c94196832f0eda1d843b98513097e017c28c8521005e05740af873509e61dc2290c3bb01d606bc31487348a330eec11786690a2f13ac25680dc897f0eec11784bf01b9144e07580ed03de07d43a5844b870e017a178c0eb031a0264078868303aa1ad407682f10e6a000c0ae81af0896017c289877105c61fec07580ed045208cc00e81410c1d0d060d783408a2703c4075868301c20efc119823708c2117c3b3803f0e7e0b6c29f81f1111e1f4a225c6b5035e03c407580990d060754070854103ea0d02178c0eb031a026407886830d6a00dc07080ed04520ed422582f1041e069c0d8874b0ee61f543b882e3070e017c26084ad098a1db41c184eb0cce186411a87d889830eec0d04387877613040d042f1831a0264075803701da0e1c0f881ef03ea1cfc3a5805f0a1a1dd4253846905e2143e1d682250a12021a178c0eb095a13043b9849f05e1129e1d68225094d143611483b50469129e02580be88bf0efc1198463046d0e1e0c68099089603c40758683006e03840768229077e0ed411984a702b2055c0af860f0e7e1dc422f823709e6114423284630ec21d9c02f850b05c20e1c03e84e90fb21482253c18d0132112c07880eb0d06075435a83bb01c2174c42884d30ec2129c3148772894f063404c80eb0d6a03c434180e1089607542e9885109a61d842798771005e197411483b5046a06340ea8099006e03ac07687d90eea024c25d84a7084a1d140dc860e89e70efc11984030921134e0028090889703ac2a385450ee21f543b9418d81da08a41da818d046a1c9a1a0c00302ba1e4c048418d81d603b437081f301e219d435a83bf0a1a075c0c6872503620cbc1a0850508960f94269815902ae057c37986fb0e46118c2ba44d3865e06c42a180e1005e192c24f84e4889714340d8832f068214142a180ed01e219d41d680e1077e08cc11284910e46057c171802f0c96112c2718ccd095a1144115444b8cba03b41df850d0a0a00dc07583b5089612d41b4861312fa1422225c0ed04660efc248872307ce1c5c32e864b01d600dc21186130896127c25d444b865e0eec1d683bf076a089428c8763095a08ac14f8273058e1ee21a0c54301da03c433a80eb0dc200dc1d680e1077e08cc1128a0f0682021c02f838b08960f94248872302be12042b7444b81d603b4370838b0a8603c433a80e108961c8c0af82e3005e011c325851909c9112e07580ed0dc20e2c2a180f10cea03841df8233046e114427486630cce19a42b2802f09ca055c28c86fb0c32119416d871c8683150c07680f10cea00dc07580e1077e12b41a083e509c618fc325865f005e05640ab815f0de61bec391857508c61144269805e868312b401b8a0f0a8603b4078867501c20efc119849114061c8c0af83e9084a00bc37786f30c9606b40dc86fc831b143435a83bb045e06342828231006e03b40788675117e00140018717080a1bba185c003117d063628683ad044a06341158087082a14220c6c50d01d603b437086b5006e03bc26084bf0e020214036893f009710742844037875a03ac0768229076a089407784f100fa13cc043818d098212fc042803706821ad402580990c0a1c841858700809703ac0778085076a08a4278807d0eea1d2c3b6807100950d0607580ef010a0ed411484f100fa1d54420883b10160c2e039804b9262143c49b403789e20eb41128087095a02fc1da822900fa03ac07080ef06820d140e282130c3a150c01b809b0a2a17e43a9832507c6112c18540378a8603ac077808501e2038407686d70ce21bfc385806d034e07dc192830b1262183465f85170b2a00dc1de804b011d071607580ed0a25063627983b5045213c403e80eb01da06340e285138146) (ReplayFast.packedGroup 6 0xaf6428809083f308bc119812c81ff0af41e380cf01da034c03d80a301e203ac04e866d010a1b8c171815f0a8e03bc3538037077608bc11483b5046a03fc373850900be0d840eb8a0f142e07d424081f914060cbc1e880dd0dc90af606780ed01a601ec05180f101d6027433680850dc60b8c0af854701de1a9c01b8229077e0ed411a86e706c2075c07f805f0a0a07d45078a170846114c24086db0dba280c0fc832d065e1b6437283f9053e0a1c1e441f981d603bc07686a7077603841de80470cbe069c0d884eb0daa1b9425681a0831b03b407580ef0d4e0c9419786df097e1b92067c0d300f6028c07680eb013a0eb411483b5044a0dec1bf837d0dbe017c36e830b01da034c03d809d014603ac11483b5019e075c072c2350dcd033e03d80d30146027407580ed06fe017c1be86dd08e21b440f8845101de1a9c1bd86df097e1b940d880f10cda021437182e302be0eec07083bf199a0f941f386d9049e09da042c0d300f6027405180eb01da0efc1198237010a0dfc1be805f08c21b72042c0d300f6028c04e80cf010a03ac07683bf046608dc28686e706c2150c078866d01de1a9c01b83bb045e03841d3859501ca1b64002818d0dca037445f85370a09063607580ef01da1a9c0d8809081cb033c07580ed01e219b407786a7057a13cc37286cd0362000c04840cf81d603bc07686a7065a0cbc36c82bd0dc9021603d80eb01a6028c04e80ed077e08cc11b850d0dce075c2a1845101e219b407786a7006e03841ce82db05c21b7436c82f108ca0af402f86d10dca07d40ab81b10add01ee069803701e203ac07080ed04520efc1da8233042601ec36b867b010a07e437b81b1019e0e7417182db0eae1d4411b82f108ca08d4228805f0e7618740fd815703c615ba067c0d3042607e437b832f0362021407580ed00f61b5c1b180f10cf60384067805f06fe0e9c2ca80e509a613743a6800309e61cc2072c0d3042607e437b832f01c203ac076807b0dae0d8c04280cf00be0dfc30c865b0c92199c0d8803704520ed40c680e508a2051c27484e100fa083426c84bb0c39063625784e281cb03ac078807b0cf6034c10980ed0dae07e437b832f010a0d8c07080cf00be0dfc3ab8619006e08a41da823501d603b402f861d0a0a03942408a16819f034c10981f90dee0cbc0d8808501d603b403d86d706c60eb40708229076a089423486190c92033c11584ad01d208d424f861c819f0214069821303f21bdc19780eb01da01ec36b836301c211a41d380ad01e219ec2728751019e117c39d8157005a063402640cf81d601ec228808501a6084c0fc86f7065e03b436b836301c211a430c8639045e08cc06744e588a20214069821303f21bdc19780eb01da01ec36b836301c211a430c8639045e08cc17880cf8eae1aac06780af07d204b439844dd8b2a0242234c0d301d601ec1bd837d0ea61d44234846708e204e226dc0eb049e0b1c3a683e713d111a61d68229076a0894185c22b017e0c2c202c3ad077e0c64169430b883608d428440cf87ca01ec075875701a603b436b836301e219ec01b84510a1a1de430e86311126024c21280cf0c1d0bc61df823308c208da0fcc08501d601ec06980ed05e20c2c0fc837b06fe1d4c25f805e810b03ac03d8229076a150c042430b81d601ec07680d304260eec1178325065a1d4c3a684bf00be063411882bd0d5603ac3ab82f101e219ec1d68229077e08cc1f284050e62000c02885630c7202bc22884530ea2093c16981410d31063607580f10cf603b436b83bf076a007c0c642bd877e08cc15e42f181d603c433d83bf04660b8c17087570e9a0af61ff849083f3034c07580ed00f61b5c1b180f10cf6084c07083bf046618641d3865b0b2a07e43ab84910faa0ffc398874d035e134a0fcc0d301d603b403d86d706c600dc11483bf076a08d430e809308460636154874e819f08a41198140810b08d43ad407b84520ed411a818d01e203b4069809b0ce2021438782e302be03ac03d805f0a82033c1c08213006e038430e850506c2283c50b8481140607e437b81b1065e011c30c851b0c9213920fcc0f101da19c445f800500061c1420286ec831b03c407680d3013619c4042870f05c6057c075807b00be15040678381042600dc1dd822f01c208a41da845109d21994333844f015e0f940a3807d0c3a0d8430c832f04621bda0a3c4150a15021607580ed00f6017c2a080cf01e2034c04d86710702084c01b83bf046608dc248845107ca1434274861d0a0a198c333866906c2283c2b280850dee1f5418586ec810b03c4076867101c206c419784e50c32146c16d802f0e12055c23286f880f7033c07880ed01a6026c3388381006e0eec11780eb01c20efc119807b0e1e08dc22f84610a1a1be4384803f031a18740ab802905b6241c48a85430a6e244406e890d0dee136c26e85ee80f7033c07680d30136084c01b83bb045e03ac077807b01fe051c37b8387097e1bfc042806d127e14dc06e414788a203c4076809b0ce21be401482e302be151c050838104260384197818d0c320ef42e286390b46051c057876b07d201b429640ff875a089407f407b819e034c1d6822500f603fe05f8229076a08d4025407b81e203b404d867105c6151c1c0821301c2114423887090056063407f86f7070e12fc37f870b00da))) (q (ReplayFast.packedGroup 6 0x1da41f2840306561092026c0b500b21ad404c807b0376016c28981b9065e03ac07681f500be07c439f81ef0e9603c434181d5006e10841d680e1077e076c21282e303ba183c22384430eca007c1b582150c72158c3008619009a0a6c159802704f61d9c23882d6842b03c4075868305c60eb411280af03c7114405f822b099233ba0eec2e3003a04fc2e085bd0ac618c4028848700060f943b4873483b70eb41df8233044a10dc2318253017e1ce411541bb81e203ac05a805901321a0c01b85470a8610943ba843b0eca007c446407b81e203ac05a805901321a0c01b83ad01da08940ac815702be183c39f8425085e10f403d80c188c6142405f407b81e203ac05a805901321a0c0af8425006e03b40ac860f087e1d9400f843d0846141403d88e680b703ac05a80590132075435a80e101da08a41da805b07360c94197832d0eda06e43b084bf0a42017c017851909e201943e8405b81d602d402c80990d6a00dc21080ed00b6069c0d8874b03720e1c02f80bd08461f6428287d10126196c328865f01820e0c3b684c50981030607880eb016a016404c868301c2186417184eb084a12b411340bd806e08a41da80bb8f7a019202dc0f101d602d402c80990d06075435a803708420eec07080ed077e0ee40178cff043a1164227865d199e15d43b080bd068202ec02d80470fb20dac309843b084a09e41f2806080b702d402c809901d61cd43b080f10d06075401b8421077e08cc1cc80c109061094201825300b6108c25a807b08c2118c29f876680b703c407580b500b20264341803701da10f402d860e81830e6401380eb016a016404c80f10d0600dc21083ad01da0efc112845105721d9c16b82d904f6104412782510eda0e0c02f80bf0a12051c3b2801f053502ee070805903aa33fc05e802f0cba0ee4227856701e203ac05a80990d0600dc21083ad01da089405d804d0732007400f860f0c26111c21f8423084a12d405784f100f6114405f40bd81e203ac05a805901321a0c0ea8037084203b416e82e30c26109421f860f003a189a05dc3b9008e159c05e804c80f308ac1e8856880b303bc3608037077608a41da80591082019403c81a7036206b426181b880f303c434980790f9a056405d80ef0d8202d407080c107460e7c197805b037207742ff821c818300dc11483b500b22104032840f01e21a4c03c87cd003a056407786c107760efc184883101820e843fd80030f320fd413c40c181e21a4c07786c100f21f341848831003a056405d80eb0eaa02d41dd80e100b621942ce81dd000621443cc808d0c52032c0dc854504390166078869300f21f3400e815901de1b040758755016a0db402c81b9065e06c427780cb0b350166078869300f21f340ac8059107a150c05d80ef0d8202d41dd822f01c208c42ff84ed07fe1e6441881af0aea087203cc0bb01e21a4c07786c101d61d5405a8037077608bc0dd84230a860db403c821902ba057c3cc883d09da10fc0dc8837065e0b7400f80c109f216740668851011901e60dd842306da03c434980eb0eaa00dc21083ad077e016441e843f106e0b7400f80790ace1164026829b004e00a4015827b0fb620e423282d680f303c434980370376108c02c883d087e20dc05d859f00f101661b68543017603c434980ef0d8203ac3aa80b5006e10841dd822f01c203b402c82e3037208c42ff83e5065618e431d844f0ac600bc22081a70f3206b431483871062017c196838b07d506ee05d80f10d2600dc21e8447107a20dc00f836b0376167c06041bb81e21a4c171815f006e10841d683bf0ace116422783ab0536120c01382b504f6114416b8838817702d401b8215042e077c05d81db03c61f343fc8841087a20f425780f10d260b8c07786c1006e10841dd80510ff6158c19786390372121c1f281ba895f1f3401b843301e21a4c07786c1045e08cc00180050f3220c424fc3f5025901860af82e300c111a607680f10cea1c3405a803702b2057c379843d0849117e17184fd0655109607580ed0e4602643b8422781d603b405a83ad044a021c02f83bb045e089c35a803701e2122420083ff08be109400180090d2d117e07580ed0dde026439a4441800606bc02880bb005d109645f88bb0a5622d2206c40d19bd06e605a81b9107d108e05a80eb01da187a185c1f509d506e607580ed0b0106b605a80eb01da202c3a3809b0dfd051e207844081ff103c2c840b581d603b405a808481cb0c6417d40d38b2208c2067c40d0b2102be0af848280fb057c171850280970cbc2a5403781da0ed407580b5006e08a411a8957009601f2042c957092e251203ec49512b901ee03d84fb09ee1dda03dc5f10ea900de1dd822f01e203ac07080ed04520ed4077803701a601ec051809d0d4e19b404286e30a8e057c17180cf01fe1144072805f028e07d403e84e90dce199432f8361089e0ef4057832f07ca08c437240e581fe114406780ed01a601ec05180f101d6027433680850dc60b8c2a380e104520ed40c681ad0ef218e40728618835b034c03d80a3013a063407f80cf01da03c4075866d010a1b8c1718547006e0eec11780e104520ed41f2830b095a14dc03e8a0f0dce0d8421283e30c1e159411886e507d206b436681b90da50c2e1f280ed01d60eec11782270dca0fa40fc86cc81cb0d8407242f187c6) (q (ReplayFast.packedGroup 6 0x3ac04e8731016a00fc025809d01de03ac04d86b101e219ec001815d0eb200dc21083bb045e03b406e823107a2013402d8051003a007c307874f086a1eca02dc0eb01e219ec11783bb046201341f280ef0d62000c0ae81af0afe158c4288639090e1d5c1ff80a50e99013617182e10eae0ffc3a6404b807e02d401b8421077608bc07880ed00b60134118804b0142084c338808b017a0b8c170870f07fe1c1205ec0f101da19c4376800302ba02f4027408b81e203b433886ed000606bc07586d7045e0eec11883e50842009c064802b0e120334387832b0c7212ac04540cd87a20eb41df83ff09120b6444f831f04b902f607880ed0ce21bb4001815d035e08bc1dd823107ca15fc2b188510c72121c38783ff0e0a02961968090814308bc1dd803f04620f9402684ad016a00dc07880eb01da03bc051866d0d4e02f436681af02ba000c05086e307fe122436c88b5065a0b8405285bb023a0334068c04f057a15fa066c0fb01d603b41198225004e05140aa86d0814b03b407880eb0cda0b8407786a7065a0eb41df8563091e013c135802704860adc16c86dc814303ac07780ed016a00fc05186a701e219b4001803708420cac31786390cbe02840c6805f09fe0c2a050c4ab035e0242025c0b5007e016c11783bb04620f9401b8421009618a405280f101d6038407682130ce21b5c387870501420e042a382e306560cb40028639091e1864136835f06ba14ea052c22f077600fc11883e5016a00dc21080f101d6038407680ef014a028c33686a70dc61b642a382e306560cb40028639089e123c13683b30bc602f41f5835f0ab102f601f80b501d603b41bf837b00be12fc36f405b81d603b437b80a30dc901361dd822f01b9012e1dd822f01da012c2768710809700fc05a83bb045e03ac07680a309da1b9201fc0b5077608bc07880ed009a1c3433a803f02ba057c3778425009613b40dc404b806e013401f80b501da1c34078867502be109402581590de610e4217815d0dde055c37d821901d61b8407786ad045e0894197805b011e01ac036806f0e021c84083819f099a0f2202dc04d007e11a421180ed01e219d40ac86f3006e02d4386815f084a10fc38c836905ba085c10d80eb0dc21084070858d10a2224c1f184b50712016c38e409f81920344364808e809703b4078867502ba1bbc07786ad045e08cc0028717080604b201fc03701da013401f804b004e03ac37080f10cea00a437d802b0e3a02f404cc3ad077e08cc1128471041602fc16b8087828e103c146404b807e08a41da804b09e20192025c0ef01da0134356803f01e219d402580030dde001438b8037045e08cc03d840f093d01ee11483b500c9012e1dd822f0096034c07680f1009a19d403d80eb0dc203bc356822f044a1724035806d03361c02025c0ed01e2013433a807b009e15f432f85630e1a03ac37081f301de1ab405a84ad009606e42e4806d00de0334380872109d6132c02f404b807e03b4026870d01d61b840f9803701c2012c04c821d03a61bcc2198443010e02f204cc0ed009a1c3405a803701d6151c2a08895084a017c2078437010f12f41e4404b81de03b402686ad034e1c041c380bc807f01ec076804d0e1a02d407586e1013e07cc07886750846012c1cc8369007e021c02f8505013206ec027857d01aa197c2e841bb81de03b435680f10cea00142a889d081ab03b4026870d0846075c2a180eb0dc207cc07786ad077608bc0708563043a06c4069c0dd03710266043850501d603b405a804b007e013437080f10cea0eb41df8027019200ac49f871d01320c8c16c4099809a03b407586e101e219d4015871d00521bec05a808700be012c01f807b0e1a00dc210845108ca174c26f8424810f03b4075804d0dc203c433a80870e3a026401486fb08e2129a04cc04d01da021c38e842300960d9c38f80eb016a0da430983990e1a075c2a1807b0dc207cc07786ad01e219d4070853d0e020e1c0dc81b1077208742b3848d009e0354002806f0e2e1c8412782de810f03b4026842300960d9c38f80eb016a0da430983990e1a075c2a1807b0dc207cc07786ad01e219d4070802b0a7a1c041c381b903620ee42b3845b009e001438b81e905be09ec12182ba807f108c07580ed009a1b8407886750e1a02d41d6822509e213dc288805b00be1c7405f802b121a053c01f404b81da0134386842303ae150c03d80eb0dc207cc07786ad01e219d405a80e1013213dc02f805b0e3a00ac1c4853d00961c041c381b880b713c41d6822501d603b405a8423009a1c3427b805f010e12b405f8451006e0eec117805b08ce034c3eb409981da013438681d70a8603ac37081f301de1ab405a803708420eec11780e1096a194432e865f005e069c0d8870103720e1c02f838b0a2d01ee076804d0e1a03ac37081f301de1ab40788675016a00dc21083bb01c20e941d082dd05c60b6c30984250e3a10fc21d842303c2016c25a865d005e06bc0d381b10dde1c040dc8401036d016e05a83ad01d603b411284f109ee016602f8461017d013605a8037084203ac02c86b5013201ec0dd805b041e071c28981b9065e013421187d90126195c4288091016a016404c80eb01e21a0c35a807b0376016c10780370842071c02687d90846024c32d85750ec2196422781f10e7e07bc3a580030e6a) (ReplayFast.packedGroup 6 0x51c1e486db0886183c010869911ad01361d6822508d6131c115404b84520ed427880650389007e07580ed016a013c02f801f007e00a404e80ef01461a9c19780f10cda151401b8421075a0384112804d041a07bc0f886d50da2014402586e7096a196c30c82dd05c61b6c371842d0181012e01b801f0a8a02d401f8029013a028c07580ef01da1a9c197804d041a013c02f81ef0daa07c436880510096129410880f10cda10841d680e1044a016436d805b0c1e10f422186e303c601f202dc021027d01662188447026d014607580ed04520ed41b0835f0dce1b6c028846d028e0192028c3ad044a02fc11584c9028d013607580ed016a013c02f801f007e00a404e80ef01461a9c0d8832f01e219b42a2803708420eec1d680e1077e0894026863b00a2183c0e9815900960e841b0835f0dce1b6c21d86e300c2120c1f283e708a21b6405f822b028e0f74139404b8cba108407580e101da0e9c25a804b0dcd014607680f101d619b40708051074e0b7417186db087e1b8a028c0eb01da0142026c01f016a00fc014809d01d603bc07680a30d4e06c4078866d0a8a00dc07080590c1e0134028c36106be1b9c22386da809b02d407680eb007e00a405180e1003e151404e80f10cda03bc35381b100b2183c027805f065e00dc21083ad045e08cc11280510dce012c1f5844f086610f422186e300fa117c026845107ca1b3411583c907be049202cc1d302b200ba028c01f016a00fc014809d01d603bc07680a30d4e06c419780f10cda151401b842101c2075c25a802f0cb6057c0ac86190dc6183c16e843f0db5013e00f80b5007e00a404e80eb01de03b405186a703620cbc078866d0a8a00dc21080e109fe0dfc0fa804f0dce0d840eb84b50cb6197430c802f05ba0b8c0ac86db0dc610fc307404f805207d401f837f09fe007c05a809d01d603bc07680a30d4e06c4078866d0a8a00dc21083bb01c20efc027835f0db610ec22386e30c1e057c0e98061005e0f941f386690db213a42758453096609cc36e824f0dbd013e01b80b5007e00a404e80a3009607d41bf84ff003e03ac07780ed0d4e0cbc2a280e1077a197c2f5404b81da03c4075866d05ba0b8c36d843b0dc500ae303858c805303c4076803f016a012c04d8671042600dc027836106be187438384310052000c02c86ec805300dc05a803f009e0d8430e804b013603b41af8707086208a41da806501e219c4028870f003e084c02d8027005200ac37c87090132142a02cc0ed01e219c4002805907ea1c1202dc0f101da19c4171815f03620cbc068405981e203b433883bb077e001413c8704809f03c4076803f016a012c04d867100a21c3c1718381003e084c0d8832f0a8a00dc210822f01c208cc027845f0dda0f94096405181da00fc05a804b01360e0400f8213065e151401b80e100f201643768051074e165407880ed0ce2084c0d8832f045e08cc0488005025a100c3824051807e02d4025809b01da016437680f10ce2007c10981b10a8a00dc07582dd05b60b8438387090e0a10fc20186f100a2056402f81fd0116016a02cc037016a00fc04d807901e203b43388381003e084c0d8832f0a8a0eb407580e1044a013c16e82db0e0e1c2421d861d011e13c427a8058811f026c07680f10ce20384109838100f2013c16e87070876187421f81e100060574210805b096a032c32b8851011d01e6076836106be187421d8706809f000c0ae809f074e02b4027405b81e203b4338842101c20e8416e8707087e10ec0f0861d005e197425a404b816a00fc01b80f101d603b433d86d70096017c050808b05ba0b8c3a78757087e10ec3078505003a239a025c0eb00961cc4078867b003e00fc05a8037075a089402d82dd05c614543a78757017e10b421d850880b7084c07580f10cf6000c07686d706c606c4197854508420eb40708229076a089426e865d0c760e9c1a2837d01261d4430e8065009a1d5c028846100f101361f4832a809703ac078867b016a00dc07683bf0466012c355815902ae183c39d843f0e9e0b74050804d08c6094a025c03f01d603b436b836301e219ec00f80b5042606c41978545006e1084070804b00be0dfc043874d00b6022c05082dd05c60b6c3a787570ea210fc21d81650c1e187439d81df096a07ec2d240a1816a00fc07580ed00be022c1bf86d706c6007c109832f0a8a00dc21080e104520ed430c865b012602ec30e408b84520ed427880650f9d016e07580f10cf603841f2840300b5021e00282e105e1012e01f80eb01da1b5c1b180f10cf6007c05a8213065e151401b842101c2012c0fc83e5009a016e22f8756809b0eb4112804c809703ac05a803f0426007c01b8421075a08941ce834306fa0dec3a88753009601443ab805b045602fc20284c7081e021c284405b81d603c433d81b107760efc22884db015e18e42ba82770e9901461df823308c2094a025c0eb073a10841d6822507ca012c2438757009b12241f98569017d012e1f280eb068a03b436b8363042606c41978421075a08a41da82250c6218cc44985650126138c30e84ad00ca03fc115401f807e02d401b8421077608bc07880eb01c203b4077804b01360d8c04e867b0d621d6400f8629046213b43a683e5009a1d5c1968547065618e42ba8619034e0dfc22581ac803f00fc05a804b0136))))) (q (q (q (ReplayFast.packedGroup 6 0x202038c31919cd01b607580ef00da1aec35980730d8501b6036881100de1d22036c07100da1d7a0d4c3fb03522702200c99f092e277a1ffc181031226da1fdc1a9138a099c45343f5830226da1f9c31919a506660cc807e87d724dc249893a854322dc24988ba850b267424b89ca825f04ec0a0812f0f2e0a1414882a1114603b40778c990a7605cc3c242a1883e0a4415087a50aba16b4297854907d60fcc1ea87b287e72364291890487d723cc29188ce854308bc07880eb045208cc11288cd0a4600ec477416d82da0412115c8fd0156249a0a0c3bf076a0a82098c8b7092e2292097c01f026204bc114823302821114223822a864f046c08c8960845703ac07680b3003e03c411482250072074466c83ad077e0894033850108d608ac1ee82d8840b26cc24a89bc83531e04457826513ad058619f81c3003d056e14b8ca8827f0ce417b4109821e058408840e9840a020c06b401b822e098c25b865307d6092408485e50bda33041f6856101ee0fc408181d903520c9c25485b3003604fc32384b101d104fe0ad8455027d0fae25b84270ca50dee1e983c883d704542f380f6815f02bc1bd40b183d602c21f4c141082604e204cc3c701320a321bdc33101a9034e20a80d28503004c14b828083ef09bc2b88406814304540508548811f07dc047422d802e08b207fc3d501fd0d661bd8358813b106c04e40b587a602d202dc69100b50f9e12a80f300aa05440ff853487c709a408d8714838b0084005415187be052c34881c502a10e6608b839880a314dc02841cd883a0f540e643bd993615220a8c0f30296054434d43b98592097a0e6c691029601540798135039a04840b343ab852e14ea136c41b04d906561ef8cee82a306540a88110813f16b42db809e874f0f4403343a58ac2027a1d1c115074332dc071439f8ab617ca1cec1830be50e6e00b87ba87331fdc07a4391802a0caa1c5c2bd17910e2624b8bf08217042c07a43878276050c0fa409f822e027a1c1c5b702050d8e2f185fd06c50e06130864e86ff09842c24077802a032403b82a48157005406480ab0549081e10384ce80ef162403b437d883a04e21bdc49b093a321a1b1c29500320d8a1b6cb77092a2dca1b5cc250926308a1b4c497093631e21b3cb09092a2c121afc35f168d0bce05782f28177105c05d43638a3e08f21b0c3610926126461c43619876125461b435f89322d221aecb0709322c221adcbd509322f4a1accc33093230d21a2cc1d0687124c60d4341983e125460d433d83021eaa19ac2ab05221f12199c49716d10cbe24b8c588657045c14d431f87860c7c26a420d841a2d7a01ac14500690c962498c1c86270c4c5e8849b17e10c4e24b831189262f4a185c2690aa10c262498b0685e3125c57842e584322e62171c49715ed0b865ef8497178d0b7e5cb849717590b765e482db892e2f82167cb2307962c7a15ec49b17c50aee09d801d026a050c018429b8ab6173a13fc2cf05860f02139c3c304be1efc16287ca84db0d64146426b81de08a4076822f0f0d09460088a8e83831d0c0e040ab889202aa122c3c3002e157a121c1810be5081e26a82070e0508d608c81008463135c0db84ce845b0ac465641e7878a079a113cbb707962eca10ecbeb07962fa210dc0170ab9086624b8bae842f31941e58c68842b32ac13f42138bfa16a2108c4971705083e1318550841b125c5b0420b892e2a9a0fec3cb159507ee155824483f32e1c1e58b8883eb045c3cd85a083a7074c26b41eb83d604da0b5c16b028107ce0b5849083e3125c56041ef892e2b3a0f4c1bb1525078e008855c83c3050c15580b883bf125c5ed41b984ca06e20eec2b70dd1076e62583cb188d075e08b83c50b5a16dc04fc0f5013e16820eac1810ba906ce08881b30219074e294845c838f00542d941c5832204420e0c1170a9d06ee34883c50786052c34f8254814304ec05041b988f60fea0d8c10d022206cc09641af973604645c841ad892a30120c6c495174905965d4849717290576528849714cd055e24e8a8882ab1254530415384d2046c32a410b821610aa0a3c49d162904a6578849715dd049e62d83cb18b90496132824881b7082406d411f871e0d6a08ec2950abd02461318090821710a42d540bd878602f2083c2650aa103fe111822d023e175a070c3c3061a1d7417b40d5851e0b941c840d38a6e1402068c3c5078611cc21b8500819b178c11f40cb95c62ba41578ae081830c34138804e817b14dc26840bb858e0a3c199828a816b09c4189825c815f0dbc1ba828c815b00641d940a584c6092a051c31105ed028609a81430201027e09d872c813b0d4c02c80998c860a3a049c36f0781024600c851c811f039c29e402580260092045c0170ef9001e1e9800680fb1a8c675407b8292042a03cc6a519d50196094822d024d018620a876e80bf0cbc3b1405b8dea054a02cc41b0c7901460a686c6809f0f8412e404d83820cf2025c3350c6900fe134823e806f0dcc0324029846a15a4032401f875a03ac0768225006e108405a803f00520274051804f00be012c00f8399073a0df436e804d0dce075c25a8659089e014405f840f0a11014607680f101d619b42288461015e1b8a026c0eb01da02d4027805f007e00a4051809d006e012c00f837d0dba0dec36f804d068603c4336807b081e) (ReplayFast.packedGroup 6 0x2952054c2f7023e0bea001c003015d029e00180d48133000c04c409d800609fa04dc00304e5025e001809c8127000c05d408f80061a6a042c00302cd01fe001838c80f3000c03c407d800601f2003c003000d01ce0018552808b000c11d403380060f02014c0030471009e00183c304be0e3c3df82f701c2024a011c3b30bda091a010c3dd099d007e18c858e803b106c1a9828e80130ac468c400587a615a2001c0230052008c00e800300e6104400283d30f65001600f8027010a008c00187af0042241446c855719b603241dd80f101d60efc0778279115e011433e866b0066002415586770c9e0012010c027010a0a1400e8291003e0c2c01180730822000c3d780ed01de225c44d85570a7603240108cdb05fa01a4451817305763262039c01d077e0ed41544003803a0efc1da82a900fe259c00f800300fe01cc142801d052222ac185809713ad01ce011841113c6023c0398983022a22aa039c023082201ca047c8d5011e01ce011801d050a04bc03983ad01e203ac1df8699026a1a2c0a681c304560b643e3408f804e260c0f18189070501fe142801f011e01fc13282a0811f007c0478097804610441e887b30039023e00e8285052206a42a84003803e0a1400e8291077e0ed44a482a90006083c4a7400380461044001828f0f42008a03fc2850f220072001c01d077e0ed415483cb00460eb407880eb077e033c16c868b1292009c03983bb075a08bc11282cb0006254c4ae80bf074e0c844ad819f013614ac362401f8f2e007c11482250f6a000c0e8405987a6157a011c1410039008601382a50892008200ec28500fe016403f80eb01da184400e8084804303240538161012d00760478011003a0a5c29d82fd04d5007603f808f0006004401389ef1202032400e896b193205dc4d2401d81e203ac07680210db6007433f402181e203ac0768023004219b2047c08f11a1027e1a380aa812f0324054408f892e237a03fc205092e127450f406f829a1caa01cc3cb0bb500a607580ed0d09009e0398028800b08bc119812a800703c4075868b00e604c400187af0076009c00280299246125c49b4005845e00e411980290246001408a849712e900a64d283d3045e08a41df83b5046615a4014829f0246258c4d9899d02f226b408a82950f1212843d6402781e203ac3458027007325fc24b8990804f03c4075868b0262000c3d78039045e08cc0958026800b01cc11780f101d608940778181032e1adc397868700de00143c7824f0d19009e20e8073045e08a41198225004e24ac2d388c5123a004c036c55d013d009e193814300da27a401388d880db050c039822f01d603b4112806d119607d409d819711a2182c0c0863711921cbc04b86ea80db050c036896b03ea04ec305894d00220e8a036c143004f004c1d0400380e601b448e8131080208cc112822f00e608a403680030b4e099c078841d00fe0934075868b0256247c08c8689077e02f412987a702be03bc35c873312662244013809f1976065c125824904ee0e1422b808f03d607640fa400380e603c4075868b00da247c448807f049a10040988027045e08a41df83b5046603bc1e88275124a15a43ce8123126e00a413289310d121ae4399878b0f52146c0cc87b105a608dc00187a7070a057c047419980e624c449283bf076a24ac14f82950f3d01b6200813100da09944e58497033101b609880f101d61a2c03682d4800703c407786950d86000c3d142d5849a01cc1178225032e08bc119812b04ee0c9c3c140bd883a0efc119814f0a6e1cac67183d708ea10e4248406d883a01fc12683d104ea01b467782d3029e14dc05e83f708e90b4e117807f046603c4075868b02460f446778569060a093420083bf076a08dc125840b0bda12fc0f38797076509d607880eb0d1601cc1178225032d09361dd83bf04e90666132899c80ff04c420080f101d61a2c03983bb075a0c8403f85b7033209341ff897f030a2652126c19901e203ac345822f044a01cc0cf824d136e125c50d424d81e203bc183849b0d1e1af44bf80030205066603983ea80ff03c4075868b026232ec03f81990cc209320ccc199060e0fd44ca419980e624ec48f8183124501fe65d80f101d61a2c117822500e6067c03f80f101de1a3c35e8005049501fe65d80f101d61a2c117822500e6067c0768611013601fc3308248813701cc48c830712b501fe07580ed01de01fc35486af012e157203fc0f101d603b4002855d0cde025c33c407380e60c8c04d841f075a03c40758229077e08944ce82d30f2e0d541a9807f01c607440bd8c8f027204dc0a1812f020a066414542d380e60c8c4cf88a5133a099404d8229044a007c2018cd903a20aac367830505f20bf43ca419992fe1a2c0a682d880ff03ac077807e813701cc468807301e203ac04d88f70d161824169409b81360cfc03989a501d603bc202409b864603ac039819912fe03c434588f7080625144d283ad077e267c16a82b101360114452409b81e203ac07686730d02026c34e42d3875a03c407583bf0f4a00e40a782d2833303ec112822f01d603bc17d831d0331101e1e78cd4864f101c1938988880f045408c896c880b02041828073064608b44cf4277877608bc1df823304ee04ac346440381d603b405943fb822a3272039c4970936286c07580ef063a)) (q (ReplayFast.packedGroup 6 0x57c14a8285041e125c5b88a4504230abc0dc420f82be004c550420b82f6081618e8cd684070ccc5c041ff835607c60688cee83df125c56f41cf839e029a0f6cb79092e2d9a004c295001107a61588232839f125c5b74133826609720d7c02b02ee16b40d741bf96f62e045b48177035d06d618d81628357066406fc0df16e9068e5b1849716c9066624d849316e505ce2b0810e82df099411f416785fa347a099c13304b5058e1078c9082bf08445b5415987ae14dc3208339046104e6131821682670c3404e40bb810a096a040c0bb0101049e0af82fa80af0d541448c9100ad02f613780bd00660dc41444057859206aa020c03b00ae058c1118040823700cc039831705f5043e2fe8240816b0f8417b80b505f502261e987bf01120972084c3df01ca0c6405a82f681cf0d5404c40a5846a149405240c58d421ca205ec34f040902a60c48076814b04641f74091822a03da044c2710065021e10181ff0446087c1f4813281070f84034c1bb0bb5017e19680e7010d00360cc831b1a1633bc03380a880170034068800b009b2aec2498ab8805f046c3bf402b997617840e7824a801b0034005802b024e2ae45578263047e177c2f18c97014a0c1417d802f06ae0d4c54e80ad156100ae17e802b001600de55c802f892a2af2015c2f7060a002c2dc816715622a740938091155d0036556800b83e2125c01b800b158e03440cc8ad3030a2a6a005c497145207bc1e581db04c60f0c24b820b006e0134555817b021e044c08481bf025a068c0da800b1536020c18285390bca15b466085dd001a04e42c1803f06ca00aa005c17b11ba23841e1817f030a2b4c26a83050a7217942b68cc107da002c00681390a5e0fc40ac802f00bd01360bd818303022b4c54d804d158e098c1e28069197617842ae81a90492160c13e8ac880d3045c2d6816f01ed00de0f781db092e07a4555820b022e0f1405e8399020605cc09d85b70b6211bc2f0855d07da28a41348729007e087400683ef05220bf4564808908fe1134146806906e607b401b826d0189087600c8aa10c1608720f4c49703d22b1c068824283d3125c0ed82271592098c10b81e88487126c5694227812e087624e8ad4842f005c123404d854e013418f41fd82de040a0fdc145048616d40de40d18632009a030c04b0a6e018418780d1091601ca0edc497014d049e55a83cb1565029e0fe80a7042e076c14b821d03f6049a10ec1db014e085c14b81db014e085c0fc8245059d07ee053821703f20b3c0ed808b802e022c2cb853a83f307e40dd821c83f30a7c053821703fa004c1548226814f0a7c0fc828f0bc617b40ed81fb024e038405341fb84ca041c11f829105fa1f140fd82f685530f14050c00101c6330464780a0854316b42db80a083f3000c0fc801103f90a3e11383c50b5e1584147821d01420a7a147c28f03760b3a14fca7d07962a02147c3b3002a000c0fc41fd83fa2b3a142c557076617dc120c5e304810a0e24b8bba84ff124c6084279892630b212fc309160906f600a85d881af191406b839704bd06d60de81b4836304440d981b10446066a13bc4970936318213ac497162109ce24d8b1284d716bc1d241d382f6074a133c4971879029e0138315078601fc05382bf040b0d2401940b586de1d7405a41e380260a5c1854139823603da095c419025500ae194802a81d3004c10240d581aa03a204dc2c7013504be24d81e280df0f6c037410d85a21612042c337025d01be326814d00de106408681b3010a04e2129c13d0a91093e174847c849b125c51a4247856216ca0bac493168900be3258175005d08ee2498bd0841328dc24d8a2c840f0f7418c825682470994125409b87ba107c18c83c90136081c091834905e5048e18c82c507ba048c12e41b784ca0abc2d9412b829e04d4095803c83570d5414482c5057e0be417d80b306620de401940db8306040a01dc03b01b600f20c5c13d053214c2046c209072500ae0d582ff0056023209fc619008e172c0ba818a81df04fc0778a4e827f045408b8a7a817b045c05e404b8c82103466b83cb009604fc0db423984c616ca11bc263039e0292119c265048e0a0c182833f047e0bf417a40bf859a02fa117c3b719f108ae00b86be84530f7418c822585f6083e17b825f0f7e0e3c1b7875d0065081614b854c82c30f5c0b040a38602028a080c2b5052e3462016c02d020108061f0810e83eb182c1c385cc81bf126c24b8b8c817b1fdc07b40a7878a0c0c05340b7893602f2059c0b301be02da0f5c49d092e31c20f1c49d092e32220e7c3050b2608fa0e5c5b906ae073c03180b6835f045c07b41a99976178412486250479000e1aa800305f5067e24e849718a5066618d8026832f12740bcc49b18a9000e1e2835500060be2016c02d0015009e01382fa82cf0d4c17c41618a6e105423a415f871e0b5a0a0c49717bd04c624b8c5a810b07fc04240df8402037a097c37505d600ca095c2ed02d1042e09e82990902042a091c33b05ce00ca08fcba309262e82078c31117a103be5f3811b172503b624b8bee81d706bc08a811b179503a6528826314a50356133826917ed031e24b8b26817f0b0401940bd892e2d6a05dc0e9018d02d61f08ce70f7e0e3c01940b187a6342c648831b000e02d41c780a90f7e0d3401940af839602c2055ca77092e) (q (ReplayFast.packedGroup 6 0x4c0e240a1812e057c050841d015600642ae82a102b902ae5fc849718850286050809702be00b40558019083a02c41f28193050a080c24b849b03f2101c0298a868157107405580b18542048c2f080908143025c0af802d026e006405883d3000e001467781a3014205720d1c3d3044a0c6400c83e5034604542ae82850b6e0b3424b81f883470f4c11283190032068c142849b14b102c604b815f026e006405880a1883a02820e0c3b30bfa0a5c14085990a7504de09b816d812e0cbc114825a826f025c20e8c0706f6306c068832481f3070c09b837d0276050c0b680f88247085c09141bf83ea315a081c31b0b1d03be15a833f10f500b604b802d01c3072c0af4081883a01b201fc363185100b6040803f005a038400c826d01b70064067c2650766147405fc5e301230c142c9816e810300b41268a2c807f00b404b80cf01b6024404082630032157401f85b715b62bec0ea8b0c807f006405f831905ee0bf401f4081812a324418d835100bb0bdc02e8080807f04541d985e3007e06fc5804091812e00b406780db000a038400c80ad0aba16b4106810f01222c0c0bb8b2281c3025c016826281b72c5c57e801907f605dc58c40cf805a28bc1148208817f02fc0f781170c6e125c56e40bf960e2c0456c81170ab6327a058ca71092e294a052c269022a15ec1358622805b0294058801501c6323c1fe83b30bda025c05f8115005a036c081863702f60a245a582a9040a311205fc015012e0a2413a40b1814a02c405f8015058d02fe00a80e3191e02fc06780e107b206d467780ef022e075406d80d1148503be24d82c481c303ec07780db04522a1a067c01501c6323c195839d058902fe00a80e3191e29ac08b839103aa036c0818a6f147a082c53940b1814a00540718c8f012e0f94058811501b602fc06783d319de0fec0bb80a7050a034462840cf81c6323c08a80db03560f940e78cef07f605dc14740bf802a038c64780970162045406d855d0b5a02fc1e98cef092e034463740bf812205dc62c40b1802a090413a80cf000a0f4c0588cef01c2126c0d183190c82139c1fc80bf040d068e541828514d1038600a83b30bfa07ec072833f045609c2067c0e3191e298c1428a6d019e15a453783d1073a0a9a052c097014a00540718c8f07fa0ecc2f680e1005a0a245fc40e1802a0a2452a40a5802a038c64783b30c46090404b825304fa04540e0841d03460f640da8cd501a20b0407080bf06fe0292160cb3f193e30920d1c41d002a06ac0d18c20838307046048415034509f604b8253002a038c64782c084a700540718c8f04a60b2c08a827d000a0f4c0588cef01a20b341428c03193e2ce2166cb41193e30b213ec1c117ee033c13e42cb84a600545298a51000a0a1452c4253802a15742d68a55180e001460b825315610b1e08a81be858b29ac1148a7e85830b0452d8a5314ae0f6408b8cd5036a040c51d818901a2297a160c0150656295a15fc2fb067e08aa154ca65035631020fdc01509360aa41428b5103f6313a154c015055207ec63e42bb89263002154ca4103562d62153ca730356317a0e0c1c11819093e20a853707ae093c0b0429f892e314214dc497169d07ee15a81fa85230c14112428f987a0a14053428d8936319a144c2b1011501860308ce284ff09fc607427d850a302a13ac49714ed09c624b8a8484db2bec0eb8b1084c72bfc12ec4971635096e24d8251892e31ba125c49b18d909261f184790e51091e24d8b1c848b006400a8250846b060403b422789262eaa095c2cb02561cf210ec49b1669085e65d82a0838b038c1fe811504ca0ef40e28106841f045453e420d84ea2bea0d4c26503520a82101ca5b019e2962016c115024a099401641ef9642126c58041ed892e2b1a0ebc17707f5073e1e883cf18bd070657e8a53002a06aa0d8c01100d906ae08a829a834700540364199829e1caa0afc0510332006e0af8051041a037c0d583dd07ae006c0f640df81be085a0ccc1ab07be068a0cac269038214ca06fc05103320f4406f4193855e022a0c7c14b0361023e07983e704aa052c0c78193011d04e624b8b8a81970abc25b405180a2075a045c6e90aaa21ea028c1ab03da00ac0af81cf021206540dd820303de04e414a8235011612dc15580510195080e0ca81bb02121084101821d041e125c113421d843a029a0f7cb7d04622b820e7c15f00560f942b48109032a07340e782950406022c0f78aea848706ec677424186960c0a09ccb8516fa04e4573423595ca08c600b8284844f06ec2108adf056212dc14b800a841f2e0409c8aea829b05340da81b0826700cc1378132805700ac0d141ff893a2bb2015c02b03ad07f6524849d1489075e1b6849d092e2e3a015c02b03d906fe2ae8c9d0b6e07f20d7c14302c100ae0af81ab041e08340ff8cef035e06fc113802b03ae291c2f08532844f00ac5be41bf970a0a140098a9e8057098c01581d6835f33bc0d7853700960c3c030821f02c2050c10b81bf0b41087e1e2843705d201cc28041af82be085c00dc01b17162dfc5b88263035d006e08b820304c60abc015801b0b5a03d210ec49716d906fe2db85b1197617846608237037d085e5b68497170d083e1f281ab0ad207fc67781cf03da057c1e282950406085c29b8285002e083c24b8adf148a053c2c581b8842f) (ReplayFast.packedGroup 6 0x3242059c017001a126c596831b19220bdc19f82fd02b62a9204ac021001602240068017012a0084044800b0312005c006839f09362e7a04acba3012a2ef2054c017050a0e7c5da400b81120f64010800d00163354577849b01a22bca005c0210016022400680b307b206d406080b304f602a2059c3190165030610e8b2c815300340e5801b01820c1411a80a9174503061ec8224801702241ec8cd50042003406880cd0112001400b802107b206d400680c700420f640448cd5000a09ec00b800d01820c1406b801b0462002a06bc0170f8608d40878b9c819b089c5d440c7850a2cc205bc499169230bc6028173193d02560a2833c811308a406e40718f7e049c685406b984e1254611405f831a2e82027c3af07520c34044402997ba124c5ed402789320332010c06b021201ac0108029009e01c412f8071004e017c2498017076617f46018c3302022aea02fc017076617f46008c3102022ae2013c07107c206d404a80170aae336c15285890766178c10d85ad07c233541e68421004e0364182807104f602dc2498c0313722e8c005855f02be0a4c064807700ea05ec0d3820119d6044c0a180f7017200c425182b300be08fa05bc21b0c420f8466a8027060a005c0da827b180230dc005815f01ae032403b817b097212c41008ceb0ef6044c238838107e101c6038849b018d002e2dc82fd0756002a038c3e1036a09ec0e58cef02be01c40138305016e01dc0bd818519d6050c05c82b5092e320a038c3e10299013e014836b00520da2010c06b07c200a413d80dd063201c4068804f0f7e0f2407c84d7004206441d840f9872a119c16b408d86ba127404640df836a0d7a040c3e1036a020206ec12f06c1035661784951855030e0ef8bc48167056417b406b84520c4a028c49b071100e624e80b280570f4c01c4029805200ac03580c301aa0f4c0288285172903560028b9c818701ac1e980c300a20a1457d840914a2062c556405184f600640e58050818701ac061800507a607c413c40c387a60f940538cee80d701ac13d800707ca072c06f829b00320f941e98285018501ae084806b07ca09ec0e580df01aa0f4c6778027060a09cc03b8185053d035600c83d3023901ae00283d303e201aa061c1db19dd01ae24d849718fd00ae0358029000a0f4c13d81cb005600645e28285179901ae13d802907a6072c015800507a633bc24d80d100322f745f6806b15f103061e98224815f0f4401c40a3834a04fa04ec49d0452027204fc30d024500f620c803c80fb125c5f4403381662f52014c029006500fe1718af4806708a406a849d06b500a61e9827b0052057c0da806f00660f4c01c8109007e01f4584808d89362caa03ec01909320a14592403f828e2bea019c3d3007204241e98033007e01f43e183630936320203ec01900d630ba01fc3d3068e00fc0e4809f073600641e980c300d71f0c087403f868e1f0c1cd803e806700cc0bc8c0480670d1c01981c9013e0e6c5a6403387362ffa014c0c1021201ac07f80b5062a00cc05183d304de07dc32783c505d201f42058149011a0484057802881ab2fd4066c49317e5030e01c8b588167125c5f940b1893a125c59440ab89362f0a052c49d093631ea040c49d09362d72019c033069a0202051c0dd0342048410040a1893a027624d8bf48103030c059406b86360f4c0b1403d87b20b44086814f08ee00f409a82ef02d1018e24d8bb0801b018c050809701021074006806b14ea02c461f406b80d6315a040c1cb0102018c00680a1005a025c0af80190aba064c052849b092e02740518b57019a31da052c081012e057c00c800d0326018c0508177093602945ab80cd159a31240558a7e819b0c74315815918e902960508063001a025c0af801902ee083c31b40a3829e328c395409d830203e2040c063001a028404b80e1003204c4114808103ae126c53f40818262126c1148c7880d708a41464063805a025c040813300d6027403180970266057c051841d00da004451340a3812e057c099806b083a01b40588011157d027620e8a3f01622d2a035c0a50482028c0168133012e01ac648831b036a02741ab82f7078e09640af82fd04c201b41358011019a2afa035c1330142025c56281bf083a01aa052c1330102025c20e81cb00d62a62040c117001a025c31b84970266072c0af80111591003600680a1012e2ac40998ab2801b020400680a117f50036040800d01420292006c00d012e03540068081812e10740e5806b8362057a006c0a11812025c0508c151566004c006806b14ae08a408a855d0b6e0b02006c0a1001a2cfc04b8133167900360068081012e03560998ab0810300b404b80d50022020206ac15f00c70d5c03185b8801b00340508bfb014b10740588a56801b025c00680e0812b05d45a3400d805a003400c8095014a2a5c12080a302362abc16183f30099029606a8b3b083a2d141148a3b167202945a340d581aa06d418d8c9107ba0bdc19f82fd02b60aec60140d5883a294c5fb80d505420a5c2e14095801a028400c8b3f18120c6c64882f7067e0bf4000887b0bba0aac12c8261047e2fea006c097001a057c59e8103180d003604a8b3d180e00341ee83448267107404b806d03ea00640af40f9883a16b42db85c701f205c2050c1cb0141018e0318d1082470f4c18a81328157)))) (q (q (ReplayFast.packedGroup 6 0x11e009857701e6044c3db85ad0b5e17ec08785a917fd00f6015802107be06ec0338340805f016c00e402b80420f7c121805b093a00bc01582af013500ae01083df005e022c0098069158628ac0158ad0805f00bc0f54021800600f413f803d004209ec06e81cb02be006402d804d0382064c5ff403d800609dc010827b01ba072c0af805b092e006424d803c808330a452c81b717f900f60c98c82805b099439b4021805a008424b8344805b00840168c6e804f0994013403b852a032a01ac49d18c500c600182de803b00740058031039609ec0af8019032500c600580971732025c10c400b8016017a017c41f00aa052c04786cb01ce0f540e88221044604b403d402b852a06e2014c5ed0bfa178c11940278b1e16e41828166803f0f542b4401d85062e7a005c49d092e2f02003c2b7038d001614b824880070224002800d0016000c18d82f705fa02d400382290f92292c5d18b9b174203ac3bf400580060c6c05a800700160bdc17e8229000a2e445e98bcb149a00bc5e8400b80060c6c11480b500520034066400580060c6c05a822900a1000e114802b000a2e8c001801f17a5000e0188002800b00ac00e800b082600d401e8b2d1732292c5528189172a0a5c0138b9b000a0372013c0c501f9002e00e802b004e002c00182c9083e1d0430d834f0e360104176803a807b007c00e4027800600f4015801d004e0f4c0238b95173a2a9414a8056808f00ac0068047022a126405b804f80262af2013c27b054603ec0ce804f004e2d0c5968b41167e065451d402781f601940c4802717362e745258119052a1e3202bc0130abd013e5ca8bfd17fe2ab45fd81170215002e0058b98808f12645304027801a12641ac8c2f184e0654530401d8056000c00e808304750076015800300622aa4526804717920074013404780562f345c8813d00260a640158b91178a054c02c8bca80630f8402b402b808e126c018802b082600d40278bb1001a02ca027c49d082601140528bc300da004c56b4045801a1f22018c047093600c4022849d00ba013c09740318062007406e4031808e126c24e803100bb2ec40068c72806312740278031032d013e0e5800d02be2ee45d580190509011e0278047000607340974047809e011c04e404f8006013c0284057829609540d98087033500d600182c90e3600d2027c3e1031d011e1e98003044a090404f40458006013c1e982c9077215ac18a80bc806b0a2c30d829d069e010200ec00305920072018cc7318f62b5c0f18a8a805b126c1a14021812e0372005c00d0015007e00680dc801712642498c708007002c0018093003e00841148c1c8043007c001809300162e640108bc9001a00d2010c00b0006024c00f8109183a024c1a1401f8016000c049825d093a007c001800b005a008404983d9036a0252016c09301a1008604983d9036a2d5200fc01f0006127400582290126072c054401f8006024c0af8003001608a400f83d9052201da00fc093030a0942001c229008a000c005808115fd000e00f809700060114114802101ce037a010c01f008a025c001822906be01740da401f80060114114800b183a2cf45cc801f07c201c401a4003808a08a40058003011a3062001c045005a025c00180211749000e0168097008a08a4018804706aa015c073800305f60f2417c8315050e02ea024c00301ce019a023c0470932031c5ba404781722dda018c097045200c4042835a8063025c1148047018212640188b74808f2f545bb803187c201e403f402d808a08a40058c1d173200c45e4802d006900c6005804517322fe41148c1d0062057c0e580358932307a018c3e11346269c1148c1d002a03243e180e30002178c2bc8587198202d41828077006a01d40bd818702fa0aac15c82ad0402044432781130286098464e80f5006208f411f8a5503b201241b28329008d017604c834f06360172022c0450452018c046c09706b1018e11480450016092a022c0450452018c040c0970119018e02282290016091a022c04500c608a424e80970155018e005822900c50116022802d0145011606b804504520282022c0d7012e0114114808081af0114114800b057a0346114800b07c2126c0da8b52808b08a40058045057a028604b80a0808b011405140858006015c1aa80b519ea0be418a8287010a193a051c229025d0116114800b012e02d418280e107c2005406487c3006a01dc07185e305560ae4156817b030a05fc2bc85870c9e08040888c4513ea27cc03a82610226050c11f823d193a29e40188365065201240514021808a0082063c015035608a452f40c1893201145e940b9802a06ac530409b892e3212022c3dd0632039404d82f7069e1f1412b85bf008901e60f080788167127463940a9893631ca038c229001601c204acb2f001a2cda038c02d071500d603b85270171008624c8ba2803f0c6c038401b980a1254600400b80420224006800b15de0084044800d05e2002e00b802100160224006827b012a0f7418c801f036a006c01a8b330f860ad40a2839f0c5a074a01ac27b003e006c00b800d0192155c66d8035173e02a45d34035802e0ad401a40a987ba00340c080a901a2176a04ac0210112003404a8b95175600840c18089001602540068017073e2e9a04ac021001602240068017012a02cc59a8bbd01de) (q (ReplayFast.packedGroup 5 0x8400183df000206ec677801e805b000c00c8bcf178e00b45e482af178a293413280e9155100b600c8bd1012e12545ea40198006006416d8097007100660768017007200b40a082af04f602bc0e5815f003201f424b823917b500b60a082af083a09ec0e5815f0032125c016803517b208e45f24035806a00ec5ed403580322f5c14a80ad042500b61f28053014e0a145ed402b893a2fca00bc017002a03c200bc01500a1001e00380168037067c00d402980260702013c161049e07ca011c1eb068100860158000802b00840004009825200c4005809702ca002410c82b1001600f400a808a80132e64005801d0046338c0008029004e003c5c88b9d067e002411685f5060a323c66b864102f60fdc0d7810480530ac400e803d0a6e338c0018061009608bc10f8305063a058428381430bd2336c0de8b2c804f00741e68ce080471f2408f400f8a6e008c17c40058bc617b411b40018002003c00281cb06cd00160028011001e0004002802700920d02013c09714aa009c5fc401782aa2972007c00f002e0002011c0d306ee079a00bc1cb0161003e002800f00230ac400b808a801f003c0008497093a072c638400f809200060008023000a057c56f8a4516ce00440078a9c802300441d980be8047008c002800100522bfc00c857315f6154414b8a8c8053000404b8366804700b400280010046011c01a82b1002a1f0c037802917fd011e011806f1831008e3e185fd0bda00540ee8305057e29540118bf8806b01bc52d402d800a000401680150f86178c0238035012e06b2023cc01006b0244008402d94ba025c0aa4023856e0492008c265020e0cd40114007892e055a000c0050002057c0038011012e07fa008c00f012e12745514007812e07fc0378139012e07f415b84970b6609945bc4001800209140008011002a025c24e8a948003127401a8007000a01340238055000217740378b0f005a2a4202ac06f146501360c980479462033c5854035800e001401a87c30bc617f42f6806f092e31ac62681e9150900d600281dd060a1f0c2f1849705ee064c17e8a7702de310a003c005000e025c51c80cf1629001e0028097000e01bc04d4007892e001c544826518a500160018035000a01066098495181d00d6002802f8006007e24b8034800b00bc0018afd172e2fdc01e8a53002a025c6038aaf000a302400f8c0b021e12140c5403d8396025c0af402f82da00f401780030382099a01ec00303d900be00180170032072c570402b80420f7c121805b004200ac1ef803d005e01040348ab4808300ac5568ab70aee0844512402f805600f4017802107be004c02380690081) (ReplayFast.packedGroup 3 0x8a008c00300220cbc60340118022025c0174005800209ac00240118006025c0204001800201bc00b400180060b84061801100020b7400a80db0079007e155801e8023004424b8a4c803f010c01240018002025c00ac0150065000620f80008033107c0d44015892a004600c803f002a0b74001801117bd006600c87c1033207940a78bd1007201440b0801f02d5006600c8bd0802b2f4404b802a800300040a88014801f003400e8415001206640a78021008a05841278cdf004e003c1fb8073061e1902010c00d003a00240cc814f0f92007e206843902c1005e00b802d00060f7c010801f000206ec6778040803f))) (q (ReplayFast.packedGroup 2 0x6c00184951826002c6178413015e0014613400b892a0004004800d000e013c0008009001a006c142800680130594000803100160024018801d033204ec0a7800714962a941328013052e007c10a400b801e002a003c011002a001c004812b0039001e00a8001012e004400d8019000d005600082e5001a) (q (ReplayFast.packedGroup 1 0x2b52001c0010012003400180d50036001c1428001001a004c01b40038006002c60780010012003406e801b082602bc002806a80170004004800d01ba) (ReplayFast.packedGroup 0 0x2002400680070036000c24b849d0052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21311 : (runProg 6 (evenMask 217) (s21311,get4 s21311 0) p21311).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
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
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 57] [63] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6527 := (m.poolC false [24, 58] [63] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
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
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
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
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h57 h67 h69 h74 h85 h89 h105 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u105 (R u74 (R u65 Z441 65) 74) 105)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have u66 := (R (R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81) u97 97)
  have u2 := (R u66 Z35 66)
  have u68 := (R u74 (R u66 (R u65 Z63 65) 66) 74)
  have u70 := (R u74 (R u66 (R u65 Z66 65) 66) 74)
  have u82 := (R u74 (R u66 (R u65 Z69 65) 66) 74)
  have u98 := (R u74 (R u66 (R u65 Z70 65) 66) 74)
  have good : Claims4 f s21311 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),Z5624,(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33)⟩,⟨(R u96 Z1601 96),Z6668,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2672,(R (R (R Z7694 u89 89) u98 98) u122 122),Z2672,Z2672⟩,Z3677⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5865,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R Z6875 u68 68) u122 122),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2841,Z7848,Z2841,Z2841⟩,Z4776⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6138,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u105 (R u74 Z2166 74) 105),(R Z7122 u89 89),(R u105 (R u74 Z2166 74) 105),(R u105 (R u74 Z2166 74) 105)⟩,(R Z3152 u121 121),Z5133⟩,⟨⟨Z1374,(R Z6408 u89 89),Z1374,Z1374⟩,⟨(R u48 Z2405 48),(R Z7458 u122 122),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3395,Z5332⟩⟩,⟨⟨⟨Z263,Z5692,Z263,Z263⟩,⟨(R u96 Z1644 96),(R Z6708 u122 122),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2734,(R Z7719 u89 89),Z2734,Z2734⟩,Z3799⟩,⟨⟨Z633,(R Z5968 u68 68),Z633,Z633⟩,⟨(R (R Z1972 u70 70) u98 98),(R (R Z6943 u70 70) u122 122),(R (R Z1972 u70 70) u98 98),(R (R Z1972 u70 70) u98 98)⟩,(R u57 Z2953 57),Z4900⟩,⟨⟨Z1024,Z6244,Z1024,Z1024⟩,⟨Z2240,Z7161,Z2240,Z2240⟩,Z3184,Z5178⟩,⟨⟨(R Z1412 u89 89),(R Z6500 u89 89),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u48 Z2462 48),(R (R (R Z7519 u82 82) u89 89) u122 122),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3456,Z5374⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5745,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6774 u68 68),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2777,(R Z7744 u98 98),Z2777,Z2777⟩,Z3859⟩,⟨⟨(R Z697 u10 10),(R Z6030 u70 70),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z2009,(R (R (R Z6998 u70 70) u98 98) u122 122),Z2009,Z2009⟩,Z3032,Z5007⟩,⟨⟨(R (R Z1147 u70 70) u82 82),Z6292,(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨Z2305,(R Z7348 u89 89),Z2305,Z2305⟩,(R u48 (R u32 Z3274 32) 48),Z5231⟩,⟨⟨(R u96 Z1458 96),(R Z6534 u98 98),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2487 112),(R (R Z7565 u82 82) u122 122),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3533,Z5413⟩⟩,⟨⟨⟨(R u74 (R u66 Z502 66) 74),Z5794,(R u74 (R u66 Z502 66) 74),(R u74 (R u66 Z502 66) 74)⟩,⟨Z1818,(R (R Z6838 u68 68) u89 89),Z1818,Z1818⟩,⟨Z2821,(R Z7794 u122 122),Z2821,Z2821⟩,Z3881⟩,⟨⟨Z777,(R (R Z6091 u70 70) u122 122),Z777,Z777⟩,⟨(R u48 Z2048 48),Z7073,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3075,Z5068⟩,⟨⟨(R u96 Z1232 96),(R Z6350 u82 82),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2351 48),(R (R Z7408 u82 82) u122 122),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3328,Z5272⟩,⟨⟨(R u32 Z1534 32),(R Z6592 u122 122),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u113 Z2617 113),(R Z7609 u122 122),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3639,Z5548⟩⟩⟩,⟨⟨⟨⟨Z161,Z5657,Z161,Z161⟩,⟨(R u96 Z1606 96),(R Z6678 u122 122),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2679,(R Z7699 u89 89),Z2679,Z2679⟩,Z3716⟩,⟨⟨Z565,Z5871,Z565,Z565⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z6882 u68 68) u122 122),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2867,(R Z7852 u122 122),Z2867,Z2867⟩,Z4789⟩,⟨⟨Z980,Z6152,Z980,Z980⟩,⟨(R Z2211 u41 41),(R Z7127 u89 89),(R Z2211 u41 41),(R Z2211 u41 41)⟩,(R Z3156 u121 121),Z5140⟩,⟨⟨Z1380,Z6426,Z1380,Z1380⟩,⟨(R u48 Z2410 48),(R Z7480 u122 122),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3427,Z5343⟩⟩,⟨⟨⟨Z308,Z5704,Z308,Z308⟩,⟨(R u96 Z1650 96),(R (R (R Z6728 u68 68) u70 70) u122 122),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2754,(R Z7723 u89 89),Z2754,Z2754⟩,Z3823⟩,⟨⟨(R Z640 u9 9),(R (R Z5992 u68 68) u98 98),(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R (R Z1976 u70 70) u98 98),(R (R Z6960 u70 70) u89 89),(R (R Z1976 u70 70) u98 98),(R (R Z1976 u70 70) u98 98)⟩,Z2962,Z4909⟩,⟨⟨(R (R Z1039 u68 68) u82 82),Z6260,(R (R Z1039 u68 68) u82 82),(R (R Z1039 u68 68) u82 82)⟩,⟨(R u48 Z2255 48),(R Z7171 u122 122),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3211,Z5186⟩,⟨⟨(R u32 Z1420 32),(R Z6504 u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2473 112),(R (R (R Z7528 u82 82) u98 98) u122 122),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3488,Z5380⟩⟩,⟨⟨⟨Z359,Z5760,Z359,Z359⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6792 u68 68),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2781,(R Z7757 u98 98),Z2781,Z2781⟩,Z3863⟩,⟨⟨Z735,(R Z6042 u70 70),Z735,Z735⟩,⟨Z2016,(R (R Z7013 u70 70) u122 122),Z2016,Z2016⟩,Z3043,Z5055⟩,⟨⟨(R u85 Z1185 85),Z6314,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u105 Z2326 105),(R Z7352 u89 89),(R u105 Z2326 105),(R u105 Z2326 105)⟩,(R u112 (R u96 Z3300 96) 112),Z5248⟩,⟨⟨Z1485,(R Z6556 u98 98),Z1485,Z1485⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R Z7580 u89 89),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,Z3572,Z5417⟩⟩,⟨⟨⟨(R u74 (R Z508 u73 73) 74),Z5824,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1834,(R (R Z6846 u68 68) u98 98),Z1834,Z1834⟩,⟨Z2828,(R Z7809 u122 122),Z2828,Z2828⟩,Z3886⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6100 u70 70),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u112 Z2064 112),Z7078,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R Z3099 u122 122),Z5072⟩,⟨⟨(R u96 Z1241 96),(R Z6368 u82 82),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2362 48),(R Z7435 u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3337,Z5288⟩,⟨⟨(R u96 Z1556 96),Z6606,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2646,(R Z7620 u122 122),Z2646,Z2646⟩,Z3645,Z5564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z199 1),Z5666,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1629 32),Z6688,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2713 113),(R Z7703 u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3758⟩,⟨⟨(R Z591 u10 10),Z5891,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1924,(R Z6897 u70 70),Z1924,Z1924⟩,Z2892,Z4848⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z6162,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R u105 Z2219 105),(R (R Z7134 u98 98) u122 122),(R u105 Z2219 105),(R u105 Z2219 105)⟩,Z3164,Z5145⟩,⟨⟨Z1395,(R Z6438 u122 122),Z1395,Z1395⟩,⟨(R u112 Z2432 112),(R (R Z7490 u82 82) u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3436,Z5359⟩⟩,⟨⟨⟨(R Z321 u3 3),Z5712,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u96 Z1654 96),(R Z6740 u68 68),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2768,(R (R Z7727 u89 89) u122 122),Z2768,Z2768⟩,Z3827⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R Z6008 u68 68),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1990,(R (R Z6984 u70 70) u89 89),Z1990,Z1990⟩,(R u57 Z3003 57),Z4926⟩,⟨⟨(R u85 Z1077 85),Z6274,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u112 Z2269 112),(R Z7315 u82 82),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3233,Z5197⟩,⟨⟨(R u32 Z1432 32),(R Z6520 u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2478 112),(R Z7544 u82 82),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3498,Z5393⟩⟩,⟨⟨⟨Z379,Z5773,Z379,Z379⟩,⟨Z1797,(R (R (R Z6829 u68 68) u89 89) u98 98),Z1797,Z1797⟩,⟨Z2787,(R (R Z7766 u98 98) u122 122),Z2787,Z2787⟩,Z3873⟩,⟨⟨Z739,(R (R Z6058 u70 70) u89 89),Z739,Z739⟩,⟨Z2022,(R Z7030 u70 70),Z2022,Z2022⟩,(R Z3047 u121 121),Z5059⟩,⟨⟨Z1191,Z6328,Z1191,Z1191⟩,⟨(R u105 Z2333 105),(R Z7360 u98 98),(R u105 Z2333 105),(R u105 Z2333 105)⟩,Z3317,Z5260⟩,⟨⟨(R Z1515 u89 89),(R Z6566 u98 98),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u113 Z2603 113),(R (R Z7585 u89 89) u122 122),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3615,Z5505⟩⟩,⟨⟨⟨Z522,Z5833,Z522,Z522⟩,⟨Z1852,(R (R Z6853 u68 68) u122 122),Z1852,Z1852⟩,⟨Z2833,(R Z7816 u122 122),Z2833,Z2833⟩,Z4757⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6116 u82 82),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u105 Z2110 105),(R (R Z7092 u82 82) u122 122),(R u105 Z2110 105),(R u105 Z2110 105)⟩,Z3105,Z5091⟩,⟨⟨(R (R Z1275 u9 9) u17 17),(R Z6384 u82 82),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2376 112),(R Z7440 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3357,Z5303⟩,⟨⟨(R u32 Z1574 32),(R Z6620 u122 122),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7630 u122 122),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3658,Z5581⟩⟩⟩,⟨⟨⟨⟨(R u1 Z212 1),Z5679,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1636 32),Z6700,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u113 (R u85 Z2720 85) 113),(R Z7708 u89 89),(R u113 (R u85 Z2720 85) 113),(R u113 (R u85 Z2720 85) 113)⟩,Z3762⟩,⟨⟨Z621,(R (R Z5956 u68 68) u70 70),Z621,Z621⟩,⟨Z1934,(R Z6924 u70 70),Z1934,Z1934⟩,(R u57 (R u49 Z2904 49) 57),Z4865⟩,⟨⟨Z999,Z6234,Z999,Z999⟩,⟨(R u105 Z2229 105),(R Z7142 u122 122),(R u105 Z2229 105),(R u105 Z2229 105)⟩,Z3175,Z5160⟩,⟨⟨(R Z1408 u89 89),Z6446,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2456 48),(R (R Z7514 u82 82) u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3446,Z5368⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5727,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1658 96),(R Z6747 u68 68),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2773,(R (R Z7731 u89 89) u122 122),Z2773,Z2773⟩,Z3831⟩,⟨⟨Z671,(R (R Z6020 u68 68) u122 122),Z671,Z671⟩,⟨Z1997,(R (R (R Z6989 u70 70) u89 89) u122 122),Z1997,Z1997⟩,(R u57 Z3012 57),Z4942⟩,⟨⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R Z6284 u122 122),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R u112 Z2280 112),(R (R Z7343 u89 89) u98 98),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3260,Z5217⟩,⟨⟨(R u96 Z1450 96),(R Z6527 u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2482 112),(R Z7559 u82 82),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3506,Z5405⟩⟩,⟨⟨⟨(R u74 (R u66 Z496 66) 74),Z5785,(R u74 (R u66 Z496 66) 74),(R u74 (R u66 Z496 66) 74)⟩,⟨(R (R Z1813 u67 67) u97 97),(R (R Z6834 u68 68) u89 89),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2807,(R Z7773 u122 122),Z2807,Z2807⟩,Z3877⟩,⟨⟨Z772,(R Z6078 u70 70),Z772,Z772⟩,⟨Z2028,(R Z7057 u89 89),Z2028,Z2028⟩,Z3054,Z5063⟩,⟨⟨(R u32 Z1215 32),(R Z6340 u122 122),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2341,Z7388,Z2341,Z2341⟩,Z3323,Z5265⟩,⟨⟨(R u32 Z1530 32),Z6580,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u113 Z2613 113),(R Z7592 u98 98),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3619,Z5529⟩⟩,⟨⟨⟨Z544,Z5852,Z544,Z544⟩,⟨(R (R Z1870 u68 68) u98 98),(R Z6861 u68 68),(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨Z2837,(R Z7840 u122 122),Z2837,Z2837⟩,Z4772⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z6128 u89 89),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),Z7105,(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121)⟩,(R u57 Z3112 57),Z5104⟩,⟨⟨(R (R (R Z1355 u82 82) u89 89) u122 122),(R Z6396 u82 82),(R (R (R Z1355 u82 82) u89 89) u122 122),(R (R (R Z1355 u82 82) u89 89) u122 122)⟩,⟨(R u112 Z2387 112),(R (R Z7450 u98 98) u122 122),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3384,Z5309⟩,⟨⟨(R u32 Z1580 32),Z6626,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2668,(R (R Z7689 u89 89) u98 98),Z2668,Z2668⟩,Z3666,Z5603⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z5649,Z158,Z158⟩,⟨(R u96 Z1603 96),Z6670,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2673,(R (R Z7695 u89 89) u98 98),Z2673,Z2673⟩,Z3680⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5868,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6876 u68 68),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2864,(R Z7849 u122 122),Z2864,Z2864⟩,Z4779⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6140,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u105 (R u74 Z2169 74) 105),(R Z7123 u89 89),(R u105 (R u74 Z2169 74) 105),(R u105 (R u74 Z2169 74) 105)⟩,(R Z3153 u121 121),Z5137⟩,⟨⟨Z1375,Z6414,Z1375,Z1375⟩,⟨(R u48 Z2407 48),(R Z7465 u122 122),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3397,Z5336⟩⟩,⟨⟨⟨Z267,Z5697,Z267,Z267⟩,⟨(R u96 Z1645 96),Z6712,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2748,(R (R Z7720 u89 89) u122 122),Z2748,Z2748⟩,Z3800⟩,⟨⟨Z634,(R (R Z5974 u68 68) u82 82),Z634,Z634⟩,⟨(R (R Z1973 u70 70) u98 98),(R Z6945 u70 70),(R (R Z1973 u70 70) u98 98),(R (R Z1973 u70 70) u98 98)⟩,(R u57 Z2956 57),Z4902⟩,⟨⟨(R (R Z1036 u68 68) u82 82),(R Z6250 u89 89),(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨(R u48 Z2248 48),(R Z7164 u122 122),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R Z3207 u122 122),Z5183⟩,⟨⟨Z1413,(R Z6501 u89 89),Z1413,Z1413⟩,⟨(R u48 Z2466 48),(R (R Z7520 u82 82) u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3460,Z5376⟩⟩,⟨⟨⟨Z353,Z5746,Z353,Z353⟩,⟨Z1765,(R Z6777 u68 68),Z1765,Z1765⟩,⟨Z2778,(R (R Z7745 u98 98) u122 122),Z2778,Z2778⟩,Z3860⟩,⟨⟨(R u74 Z704 74),(R Z6032 u70 70),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z2010,(R (R Z7000 u70 70) u98 98),Z2010,Z2010⟩,Z3034,Z5015⟩,⟨⟨Z1148,Z6300,Z1148,Z1148⟩,⟨Z2310,(R Z7349 u89 89),Z2310,Z2310⟩,(R u48 (R u32 Z3280 32) 48),Z5239⟩,⟨⟨Z1466,(R Z6536 u98 98),Z1466,Z1466⟩,⟨(R u113 Z2506 113),(R Z7566 u82 82),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3534,Z5414⟩⟩,⟨⟨⟨(R u74 (R u66 Z503 66) 74),Z5813,(R u74 (R u66 Z503 66) 74),(R u74 (R u66 Z503 66) 74)⟩,⟨Z1821,(R (R Z6839 u68 68) u98 98),Z1821,Z1821⟩,⟨Z2822,(R Z7795 u122 122),Z2822,Z2822⟩,Z3883⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6092 u70 70) u122 122),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u48 Z2050 48),Z7074,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3077,Z5069⟩,⟨⟨(R u96 Z1235 96),(R (R Z6358 u82 82) u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2352 48),(R Z7412 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3331,Z5274⟩,⟨⟨(R u32 Z1535 32),Z6594,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2626,Z7610,Z2626,Z2626⟩,Z3641,Z5560⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5658,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1607 96),(R Z6680 u122 122),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2680,(R Z7700 u89 89),Z2680,Z2680⟩,Z3719⟩,⟨⟨(R Z586 u10 10),Z5872,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z6883 u68 68),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,Z2869,Z4822⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z6156,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R Z2212 u41 41),(R Z7129 u98 98),(R Z2212 u41 41),(R Z2212 u41 41)⟩,(R Z3157 u121 121),Z5142⟩,⟨⟨Z1382,Z6428,Z1382,Z1382⟩,⟨(R u48 Z2411 48),(R Z7483 u122 122),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3432,Z5353⟩⟩,⟨⟨⟨Z309,Z5705,Z309,Z309⟩,⟨(R u96 Z1651 96),(R (R Z6730 u68 68) u70 70),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7724 u89 89) u122 122),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3824⟩,⟨⟨(R Z644 u9 9),(R Z5994 u68 68),(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1977,(R (R Z6968 u70 70) u122 122),Z1977,Z1977⟩,Z2965,Z4910⟩,⟨⟨(R Z1040 u68 68),Z6262,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u48 Z2259 48),Z7172,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3222,Z5189⟩,⟨⟨(R u32 Z1425 32),(R Z6512 u89 89),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2475 112),(R (R Z7529 u82 82) u98 98),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3491,Z5381⟩⟩,⟨⟨⟨Z372,Z5764,Z372,Z372⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z6795 u68 68) u82 82) u89 89),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2782,(R (R Z7760 u98 98) u122 122),Z2782,Z2782⟩,Z3864⟩,⟨⟨Z736,(R (R Z6046 u70 70) u82 82),Z736,Z736⟩,⟨Z2019,(R (R Z7024 u70 70) u122 122),Z2019,Z2019⟩,Z3044,Z5056⟩,⟨⟨(R u85 Z1186 85),Z6316,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u105 Z2327 105),(R Z7354 u98 98),(R u105 Z2327 105),(R u105 Z2327 105)⟩,(R u112 (R u96 Z3306 96) 112),Z5253⟩,⟨⟨(R u85 Z1500 85),(R (R Z6558 u98 98) u122 122),(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u113 Z2549 113),(R Z7582 u89 89),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3578,Z5453⟩⟩,⟨⟨⟨Z512,Z5825,Z512,Z512⟩,⟨Z1843,(R Z6850 u68 68),Z1843,Z1843⟩,⟨Z2830,(R Z7812 u122 122),Z2830,Z2830⟩,Z4734⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6108,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u112 Z2067 112),(R Z7079 u122 122),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z3101 u122 122),Z5076⟩,⟨⟨(R u96 Z1242 96),(R Z6370 u82 82),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2363 48),(R Z7436 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3339,Z5291⟩,⟨⟨(R u96 Z1559 96),Z6608,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2647,(R Z7624 u122 122),Z2647,Z2647⟩,Z3649,Z5565⟩⟩⟩,⟨⟨⟨⟨(R u1 Z201 1),Z5668,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1631 32),(R Z6692 u122 122),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u113 (R u85 Z2714 85) 113),(R Z7704 u89 89),(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩,Z3759⟩,⟨⟨(R Z616 u68 68),(R Z5942 u122 122),(R Z616 u68 68),(R Z616 u68 68)⟩,⟨Z1929,(R (R Z6898 u70 70) u122 122),Z1929,Z1929⟩,(R u57 (R u49 Z2895 49) 57),Z4854⟩,⟨⟨Z989,Z6164,Z989,Z989⟩,⟨Z2224,(R Z7135 u98 98),Z2224,Z2224⟩,Z3165,Z5146⟩,⟨⟨Z1403,(R Z6440 u122 122),Z1403,Z1403⟩,⟨(R u112 Z2434 112),(R Z7497 u82 82),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3437,Z5360⟩⟩,⟨⟨⟨(R Z322 u3 3),Z5713,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u96 Z1655 96),(R Z6744 u68 68),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2769,(R Z7728 u89 89),Z2769,Z2769⟩,Z3828⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z6012 u68 68),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1992,(R (R Z6986 u70 70) u89 89),Z1992,Z1992⟩,Z3005,Z4927⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z6278,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u112 Z2273 112),(R Z7316 u82 82),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3234,Z5198⟩,⟨⟨(R u96 Z1444 96),(R (R Z6522 u89 89) u122 122),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2479 112),(R (R Z7554 u82 82) u122 122),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3500,Z5394⟩⟩,⟨⟨⟨(R Z403 u70 70),Z5775,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨Z1799,(R (R Z6830 u68 68) u89 89),Z1799,Z1799⟩,⟨Z2795,(R (R Z7767 u98 98) u122 122),Z2795,Z2795⟩,Z3874⟩,⟨⟨Z740,(R (R Z6060 u70 70) u89 89),Z740,Z740⟩,⟨Z2024,(R (R Z7034 u70 70) u122 122),Z2024,Z2024⟩,(R Z3048 u121 121),Z5060⟩,⟨⟨Z1193,Z6334,Z1193,Z1193⟩,⟨(R u105 Z2338 105),Z7375,(R u105 Z2338 105),(R u105 Z2338 105)⟩,Z3318,Z5262⟩,⟨⟨(R u32 Z1521 32),(R Z6568 u98 98),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u113 Z2604 113),(R Z7586 u89 89),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3616,Z5508⟩⟩,⟨⟨⟨Z531,Z5836,Z531,Z531⟩,⟨(R Z1865 u98 98),(R Z6854 u68 68),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2834,Z7817,Z2834,Z2834⟩,Z4760⟩,⟨⟨Z894,Z6118,Z894,Z894⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),(R Z7093 u82 82),(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,(R u57 Z3106 57),Z5097⟩,⟨⟨Z1307,(R Z6388 u82 82),Z1307,Z1307⟩,⟨(R u112 Z2377 112),(R (R Z7441 u89 89) u122 122),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3359,Z5304⟩,⟨⟨(R u32 Z1575 32),Z6621,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2661,(R Z7631 u122 122),Z2661,Z2661⟩,Z3661,Z5585⟩⟩⟩,⟨⟨⟨⟨Z257,Z5681,Z257,Z257⟩,⟨(R u32 Z1640 32),(R Z6702 u122 122),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u113 Z2724 113),(R (R Z7709 u89 89) u122 122),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3763⟩,⟨⟨Z622,(R Z5958 u68 68),Z622,Z622⟩,⟨Z1948,(R (R Z6929 u70 70) u122 122),Z1948,Z1948⟩,(R u57 (R u49 Z2908 49) 57),Z4875⟩,⟨⟨Z1005,Z6236,Z1005,Z1005⟩,⟨(R u105 Z2230 105),(R Z7149 u122 122),(R u105 Z2230 105),(R u105 Z2230 105)⟩,Z3176,Z5164⟩,⟨⟨(R Z1409 u89 89),Z6448,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u48 Z2457 48),(R (R Z7516 u82 82) u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3452,Z5369⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5738,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z6768 u68 68) u89 89),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2774,(R Z7732 u89 89),Z2774,Z2774⟩,Z3832⟩,⟨⟨Z679,(R Z6022 u68 68),Z679,Z679⟩,⟨Z1999,(R (R Z6990 u70 70) u89 89),Z1999,Z1999⟩,Z3018,Z4992⟩,⟨⟨Z1095,Z6286,Z1095,Z1095⟩,⟨(R u112 Z2285 112),(R Z7344 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3261,Z5224⟩,⟨⟨(R u96 Z1452 96),(R Z6528 u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2483 112),(R (R Z7561 u82 82) u122 122),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3514,Z5408⟩⟩,⟨⟨⟨(R u74 (R u66 Z499 66) 74),Z5787,(R u74 (R u66 Z499 66) 74),(R u74 (R u66 Z499 66) 74)⟩,⟨(R (R Z1814 u67 67) u97 97),(R (R Z6835 u68 68) u89 89),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7784 u122 122),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3878⟩,⟨⟨Z773,(R Z6084 u70 70),Z773,Z773⟩,⟨(R u48 Z2039 48),(R Z7058 u98 98),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3055,Z5064⟩,⟨⟨(R u32 Z1216 32),Z6342,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2345,(R Z7395 u122 122),Z2345,Z2345⟩,Z3325,Z5266⟩,⟨⟨(R u32 Z1531 32),Z6584,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u113 Z2614 113),(R (R Z7594 u98 98) u122 122),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3620,Z5537⟩⟩,⟨⟨⟨Z545,Z5857,Z545,Z545⟩,⟨Z1871,(R Z6870 u68 68),Z1871,Z1871⟩,⟨Z2838,Z7842,Z2838,Z2838⟩,Z4773⟩,⟨⟨Z936,(R Z6132 u98 98),Z936,Z936⟩,⟨(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R Z7118 u89 89) u98 98),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121)⟩,Z3115,Z5110⟩,⟨⟨Z1360,(R Z6398 u82 82),Z1360,Z1360⟩,⟨(R u48 Z2402 48),Z7455,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3385,Z5311⟩,⟨⟨(R u32 Z1581 32),Z6628,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2669,(R (R Z7691 u89 89) u98 98),Z2669,Z2669⟩,Z3668,Z5616⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z5651,Z159,Z159⟩,⟨(R u96 Z1604 96),Z6672,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2674,(R (R Z7696 u89 89) u98 98),Z2674,Z2674⟩,Z3684⟩,⟨⟨(R Z563 u67 67),Z5869,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1899,(R (R Z6878 u68 68) u122 122),Z1899,Z1899⟩,⟨Z2865,(R Z7850 u122 122),Z2865,Z2865⟩,Z4780⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6146,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z2189,(R (R Z7125 u89 89) u122 122),Z2189,Z2189⟩,(R Z3154 u121 121),Z5138⟩,⟨⟨Z1376,Z6416,Z1376,Z1376⟩,⟨(R u48 Z2408 48),Z7474,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3399,Z5337⟩⟩,⟨⟨⟨(R Z270 u2 2),Z5702,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u96 Z1646 96),(R (R (R Z6720 u68 68) u70 70) u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2749,(R Z7721 u89 89),Z2749,Z2749⟩,Z3813⟩,⟨⟨Z638,(R (R Z5986 u68 68) u89 89),Z638,Z638⟩,⟨(R Z1974 u70 70),(R (R (R Z6948 u70 70) u82 82) u89 89),(R Z1974 u70 70),(R Z1974 u70 70)⟩,Z2958,Z4903⟩,⟨⟨(R Z1037 u82 82),(R Z6254 u98 98),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u48 Z2249 48),Z7165,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3208,Z5184⟩,⟨⟨(R u32 Z1414 32),(R Z6502 u89 89),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2468 48),(R (R Z7521 u82 82) u89 89),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3462,Z5377⟩⟩,⟨⟨⟨Z354,Z5747,Z354,Z354⟩,⟨(R (R Z1786 u33 33) u51 51),(R (R Z6782 u68 68) u89 89),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2779,(R Z7746 u98 98),Z2779,Z2779⟩,Z3861⟩,⟨⟨(R Z721 u70 70),(R Z6038 u70 70),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z2014,(R Z7001 u70 70),Z2014,Z2014⟩,Z3035,Z5046⟩,⟨⟨Z1167,(R Z6306 u89 89),Z1167,Z1167⟩,⟨Z2311,(R (R Z7350 u89 89) u122 122),Z2311,Z2311⟩,(R u48 (R u32 Z3283 32) 48),Z5242⟩,⟨⟨Z1476,(R Z6546 u98 98),Z1476,Z1476⟩,⟨(R u113 Z2507 113),(R (R Z7578 u89 89) u98 98),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3542,Z5415⟩⟩,⟨⟨⟨(R u74 Z504 74),Z5815,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1822,(R (R Z6840 u68 68) u98 98),Z1822,Z1822⟩,⟨Z2823,(R Z7805 u122 122),Z2823,Z2823⟩,Z3884⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6096 u70 70),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u112 Z2058 112),Z7076,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3078,Z5070⟩,⟨⟨(R u96 Z1236 96),(R (R Z6360 u82 82) u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2359 48),(R Z7420 u122 122),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3333,Z5280⟩,⟨⟨(R u96 Z1547 96),Z6596,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2628,Z7618,Z2628,Z2628⟩,Z3642,Z5562⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5659,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1627 32),Z6684,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u113 Z2708 113),(R Z7701 u89 89),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3724⟩,⟨⟨(R Z588 u10 10),(R Z5879 u70 70),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z6890 u70 70) u89 89),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,Z2890,Z4839⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R Z6158 u122 122),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u105 Z2217 105),(R Z7131 u98 98),(R u105 Z2217 105),(R u105 Z2217 105)⟩,Z3158,Z5143⟩,⟨⟨Z1383,Z6432,Z1383,Z1383⟩,⟨(R u112 Z2428 112),(R Z7486 u122 122),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3433,Z5354⟩⟩,⟨⟨⟨Z310,Z5706,Z310,Z310⟩,⟨(R u96 Z1652 96),(R (R Z6737 u68 68) u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2763,(R Z7725 u89 89),Z2763,Z2763⟩,Z3825⟩,⟨⟨Z647,(R Z5996 u68 68),Z647,Z647⟩,⟨Z1987,(R (R (R Z6982 u70 70) u89 89) u98 98),Z1987,Z1987⟩,Z2999,Z4916⟩,⟨⟨(R (R Z1041 u68 68) u82 82),Z6270,(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,⟨(R u48 Z2260 48),(R (R Z7309 u82 82) u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3226,Z5192⟩,⟨⟨(R u32 Z1426 32),(R Z6514 u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2476 112),(R (R Z7536 u82 82) u122 122),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3495,Z5388⟩⟩,⟨⟨⟨Z377,Z5765,Z377,Z377⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6807 u68 68) u89 89),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2784,(R (R Z7763 u98 98) u122 122),Z2784,Z2784⟩,Z3866⟩,⟨⟨Z737,(R (R Z6048 u70 70) u82 82),Z737,Z737⟩,⟨Z2020,(R Z7025 u70 70),Z2020,Z2020⟩,Z3045,Z5057⟩,⟨⟨(R u85 Z1187 85),Z6318,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u105 Z2328 105),(R Z7358 u98 98),(R u105 Z2328 105),(R u105 Z2328 105)⟩,(R u112 (R u96 Z3309 96) 112),Z5258⟩,⟨⟨(R u85 Z1507 85),(R (R Z6560 u98 98) u122 122),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R (R (R Z2574 u82 82) u98 98) u122 122),(R Z7583 u89 89),(R (R (R Z2574 u82 82) u98 98) u122 122),(R (R (R Z2574 u82 82) u98 98) u122 122)⟩,Z3613,Z5459⟩⟩,⟨⟨⟨Z518,Z5827,Z518,Z518⟩,⟨Z1844,(R Z6851 u68 68),Z1844,Z1844⟩,⟨Z2831,Z7813,Z2831,Z2831⟩,Z4751⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6110,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u112 Z2071 112),Z7081,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3103,Z5077⟩,⟨⟨Z1255,(R Z6378 u82 82),Z1255,Z1255⟩,⟨(R u48 Z2364 48),(R Z7438 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3351,Z5298⟩,⟨⟨(R u96 Z1561 96),Z6616,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2648,Z7625,Z2648,Z2648⟩,Z3651,Z5574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z5669,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1632 32),Z6696,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u113 Z2718 113),(R Z7706 u89 89),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3760⟩,⟨⟨Z618,Z5951,Z618,Z618⟩,⟨Z1930,(R Z6900 u70 70),Z1930,Z1930⟩,(R u57 (R u49 Z2898 49) 57),Z4862⟩,⟨⟨Z992,Z6166,Z992,Z992⟩,⟨(R u105 Z2226 105),(R Z7136 u98 98),(R u105 Z2226 105),(R u105 Z2226 105)⟩,Z3166,Z5147⟩,⟨⟨Z1404,Z6442,Z1404,Z1404⟩,⟨(R u112 Z2435 112),(R (R (R Z7512 u82 82) u89 89) u98 98),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3439,Z5362⟩⟩,⟨⟨⟨(R Z326 u3 3),Z5714,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1656 96),(R (R Z6745 u68 68) u122 122),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2770,(R Z7729 u89 89),Z2770,Z2770⟩,Z3829⟩,⟨⟨(R Z668 u69 69),(R Z6014 u68 68),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1993,(R (R Z6987 u70 70) u89 89),Z1993,Z1993⟩,Z3006,Z4932⟩,⟨⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z6280,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R u112 Z2274 112),(R Z7318 u82 82),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3235,Z5203⟩,⟨⟨(R u96 Z1445 96),(R (R Z6524 u89 89) u122 122),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2480 112),(R Z7557 u82 82),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3501,Z5396⟩⟩,⟨⟨⟨(R Z404 u68 68),Z5776,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨Z1808,(R (R Z6831 u68 68) u89 89),Z1808,Z1808⟩,⟨Z2796,(R Z7768 u98 98),Z2796,Z2796⟩,Z3875⟩,⟨⟨Z749,(R Z6066 u70 70),Z749,Z749⟩,⟨Z2025,(R (R Z7035 u70 70) u122 122),Z2025,Z2025⟩,(R Z3049 u121 121),Z5061⟩,⟨⟨Z1199,Z6336,Z1199,Z1199⟩,⟨(R u105 Z2339 105),Z7376,(R u105 Z2339 105),(R u105 Z2339 105)⟩,Z3319,Z5263⟩,⟨⟨(R u32 Z1522 32),Z6572,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u113 Z2605 113),(R Z7587 u89 89),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3617,Z5524⟩⟩,⟨⟨⟨(R (R Z534 u3 3) u9 9),Z5837,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R (R Z1866 u68 68) u98 98),(R Z6857 u68 68),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨Z2835,(R Z7837 u122 122),Z2835,Z2835⟩,Z4763⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6120,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u105 (R (R Z2131 u73 73) u97 97) 105),(R Z7096 u89 89),(R u105 (R (R Z2131 u73 73) u97 97) 105),(R u105 (R (R Z2131 u73 73) u97 97) 105)⟩,Z3108,Z5100⟩,⟨⟨Z1312,(R (R Z6390 u82 82) u122 122),Z1312,Z1312⟩,⟨(R u112 Z2385 112),(R Z7442 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3375,Z5305⟩,⟨⟨(R u32 Z1576 32),Z6623,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2664,Z7632,Z2664,Z2664⟩,Z3663,Z5586⟩⟩⟩,⟨⟨⟨⟨Z261,Z5683,Z261,Z261⟩,⟨(R u32 Z1642 32),(R Z6704 u122 122),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 (R u85 Z2725 85) 113),(R Z7710 u89 89),(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩,Z3764⟩,⟨⟨Z628,(R Z5960 u68 68),Z628,Z628⟩,⟨Z1953,(R (R Z6935 u70 70) u89 89),Z1953,Z1953⟩,(R u57 (R u49 Z2911 49) 57),Z4878⟩,⟨⟨Z1014,(R Z6238 u82 82),Z1014,Z1014⟩,⟨(R u105 Z2231 105),Z7150,(R u105 Z2231 105),(R u105 Z2231 105)⟩,Z3181,Z5167⟩,⟨⟨(R Z1410 u89 89),(R (R Z6494 u89 89) u98 98),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u48 Z2458 48),(R (R Z7517 u82 82) u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3454,Z5370⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5743,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6770 u68 68),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2775,(R (R Z7738 u98 98) u122 122),Z2775,Z2775⟩,Z3854⟩,⟨⟨Z680,(R Z6024 u68 68),Z680,Z680⟩,⟨Z2002,(R (R Z6991 u70 70) u89 89),Z2002,Z2002⟩,Z3030,Z4996⟩,⟨⟨Z1114,Z6288,Z1114,Z1114⟩,⟨(R u112 Z2287 112),(R Z7345 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3262,Z5227⟩,⟨⟨(R u96 Z1456 96),(R Z6530 u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2484 112),(R Z7562 u82 82),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3528,Z5409⟩⟩,⟨⟨⟨(R u74 (R u66 Z500 66) 74),Z5788,(R u74 (R u66 Z500 66) 74),(R u74 (R u66 Z500 66) 74)⟩,⟨(R (R Z1815 u67 67) u97 97),(R (R (R Z6836 u68 68) u89 89) u122 122),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7788 u122 122),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3879⟩,⟨⟨Z774,(R (R Z6089 u70 70) u122 122),Z774,Z774⟩,⟨(R u48 Z2045 48),(R Z7065 u122 122),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3056,Z5065⟩,⟨⟨(R u32 Z1218 32),Z6346,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2349 48),Z7397,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3326,Z5267⟩,⟨⟨(R u32 Z1532 32),Z6588,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u113 Z2615 113),(R Z7595 u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3632,Z5543⟩⟩,⟨⟨⟨Z548,Z5859,Z548,Z548⟩,⟨Z1875,(R (R Z6871 u68 68) u122 122),Z1875,Z1875⟩,⟨Z2839,Z7844,Z2839,Z2839⟩,Z4774⟩,⟨⟨Z941,Z6134,Z941,Z941⟩,⟨Z2136,(R Z7119 u89 89),Z2136,Z2136⟩,(R u57 Z3118 57),Z5122⟩,⟨⟨Z1370,(R Z6400 u82 82),Z1370,Z1370⟩,⟨(R u48 Z2403 48),Z7456,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3392,Z5312⟩,⟨⟨(R u32 Z1582 32),Z6660,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2670,(R (R Z7692 u89 89) u98 98),Z2670,Z2670⟩,Z3670,Z5617⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z5652,Z160,Z160⟩,⟨(R u96 Z1605 96),Z6676,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2675,(R Z7697 u89 89),Z2675,Z2675⟩,Z3708⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5870,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1900,(R Z6879 u68 68),Z1900,Z1900⟩,⟨Z2866,Z7851,Z2866,Z2866⟩,Z4787⟩,⟨⟨Z967,Z6150,Z967,Z967⟩,⟨Z2209,(R Z7126 u89 89),Z2209,Z2209⟩,Z3155,Z5139⟩,⟨⟨Z1379,Z6420,Z1379,Z1379⟩,⟨(R u48 Z2409 48),(R Z7476 u122 122),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3424,Z5339⟩⟩,⟨⟨⟨Z300,Z5703,Z300,Z300⟩,⟨(R u96 Z1647 96),(R (R Z6723 u68 68) u70 70),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2750,(R Z7722 u89 89),Z2750,Z2750⟩,Z3820⟩,⟨⟨(R Z639 u9 9),(R (R Z5990 u68 68) u98 98),(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R (R Z1975 u70 70) u98 98),(R (R (R Z6956 u70 70) u82 82) u122 122),(R (R Z1975 u70 70) u98 98),(R (R Z1975 u70 70) u98 98)⟩,Z2959,Z4904⟩,⟨⟨(R (R Z1038 u68 68) u82 82),Z6258,(R (R Z1038 u68 68) u82 82),(R (R Z1038 u68 68) u82 82)⟩,⟨(R u48 Z2254 48),(R Z7170 u122 122),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R Z3210 u122 122),Z5185⟩,⟨⟨(R u32 Z1419 32),(R Z6503 u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2471 48),(R (R Z7527 u82 82) u98 98),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3465,Z5378⟩⟩,⟨⟨⟨Z356,Z5749,Z356,Z356⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6784 u68 68),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨Z2780,(R (R Z7756 u98 98) u122 122),Z2780,Z2780⟩,Z3862⟩,⟨⟨Z724,(R Z6040 u70 70),Z724,Z724⟩,⟨Z2015,(R (R Z7006 u70 70) u122 122),Z2015,Z2015⟩,Z3042,Z5053⟩,⟨⟨Z1173,(R Z6308 u89 89),Z1173,Z1173⟩,⟨Z2315,(R Z7351 u89 89),Z2315,Z2315⟩,(R u48 (R u32 Z3284 32) 48),Z5247⟩,⟨⟨Z1482,(R Z6548 u98 98),Z1482,Z1482⟩,⟨(R u113 Z2511 113),(R Z7579 u89 89),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3560,Z5416⟩⟩,⟨⟨⟨(R u74 (R u66 Z505 66) 74),Z5816,(R u74 (R u66 Z505 66) 74),(R u74 (R u66 Z505 66) 74)⟩,⟨Z1828,(R (R (R Z6845 u68 68) u98 98) u122 122),Z1828,Z1828⟩,⟨Z2827,Z7806,Z2827,Z2827⟩,Z3885⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6098 u70 70),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u112 Z2061 112),Z7077,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3086,Z5071⟩,⟨⟨(R u96 Z1238 96),(R Z6366 u82 82),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2360 48),(R (R Z7434 u89 89) u98 98),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3335,Z5287⟩,⟨⟨(R u96 Z1549 96),Z6600,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2645,Z7619,Z2645,Z2645⟩,Z3644,Z5563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z5660,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1628 32),Z6686,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u113 Z2712 113),(R (R Z7702 u89 89) u122 122),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3756⟩,⟨⟨Z590,Z5883,Z590,Z590⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z6893 u70 70),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,Z2891,Z4843⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R Z6160 u122 122),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u105 Z2218 105),(R Z7133 u98 98),(R u105 Z2218 105),(R u105 Z2218 105)⟩,Z3163,Z5144⟩,⟨⟨Z1394,Z6436,Z1394,Z1394⟩,⟨(R u112 Z2429 112),(R Z7487 u122 122),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3434,Z5357⟩⟩,⟨⟨⟨Z320,Z5707,Z320,Z320⟩,⟨(R u96 Z1653 96),(R Z6739 u68 68),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2764,(R Z7726 u89 89),Z2764,Z2764⟩,Z3826⟩,⟨⟨Z648,(R Z6006 u68 68),Z648,Z648⟩,⟨Z1989,(R (R Z6983 u70 70) u89 89),Z1989,Z1989⟩,(R u57 Z3000 57),Z4925⟩,⟨⟨(R u85 Z1070 85),Z6272,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u48 Z2261 48),(R Z7312 u82 82),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3232,Z5196⟩,⟨⟨(R u32 Z1430 32),(R Z6516 u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2477 112),(R (R Z7543 u82 82) u122 122),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3496,Z5389⟩⟩,⟨⟨⟨Z378,Z5767,Z378,Z378⟩,⟨Z1796,(R Z6814 u68 68),Z1796,Z1796⟩,⟨Z2786,(R Z7764 u98 98),Z2786,Z2786⟩,Z3868⟩,⟨⟨Z738,(R Z6050 u70 70),Z738,Z738⟩,⟨Z2021,(R (R Z7028 u70 70) u122 122),Z2021,Z2021⟩,(R Z3046 u121 121),Z5058⟩,⟨⟨(R u85 Z1190 85),Z6326,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u105 Z2332 105),(R (R Z7359 u98 98) u122 122),(R u105 Z2332 105),(R u105 Z2332 105)⟩,(R u112 (R u96 Z3310 96) 112),Z5259⟩,⟨⟨(R u85 Z1512 85),(R Z6564 u98 98),(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u113 Z2602 113),(R Z7584 u89 89),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3614,Z5480⟩⟩,⟨⟨⟨Z519,Z5832,Z519,Z519⟩,⟨Z1850,(R Z6852 u68 68),Z1850,Z1850⟩,⟨Z2832,(R Z7815 u122 122),Z2832,Z2832⟩,Z4756⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6114 u82 82),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u112 Z2073 112),(R (R Z7084 u82 82) u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R Z3104 u122 122),Z5083⟩,⟨⟨(R u57 Z1258 57),(R Z6380 u82 82),(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨(R u112 Z2375 112),(R Z7439 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3352,Z5302⟩,⟨⟨(R u32 Z1573 32),(R Z6618 u122 122),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7627 u122 122),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3656,Z5576⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),Z5671,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1633 32),Z6698,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u113 Z2719 113),(R Z7707 u89 89),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3761⟩,⟨⟨Z620,(R (R Z5954 u68 68) u70 70),Z620,Z620⟩,⟨Z1931,(R (R Z6921 u70 70) u89 89),Z1931,Z1931⟩,(R u57 (R u49 Z2902 49) 57),Z4863⟩,⟨⟨Z993,Z6168,Z993,Z993⟩,⟨(R u105 Z2228 105),Z7137,(R u105 Z2228 105),(R u105 Z2228 105)⟩,Z3167,Z5152⟩,⟨⟨(R Z1407 u89 89),Z6444,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u112 Z2436 112),(R (R Z7513 u82 82) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3443,Z5363⟩⟩,⟨⟨⟨Z346,Z5720,Z346,Z346⟩,⟨(R u96 Z1657 96),(R Z6746 u68 68),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2771,(R (R Z7730 u89 89) u122 122),Z2771,Z2771⟩,Z3830⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R (R Z6018 u68 68) u122 122),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1996,(R (R Z6988 u70 70) u89 89),Z1996,Z1996⟩,Z3009,Z4940⟩,⟨⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R Z6282 u122 122),(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R u112 Z2279 112),Z7324,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3248,Z5211⟩,⟨⟨(R u96 Z1446 96),(R Z6526 u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2481 112),(R (R Z7558 u82 82) u122 122),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3505,Z5404⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),Z5784,(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,⟨(R Z1812 u97 97),(R (R Z6833 u68 68) u89 89),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2797,Z7770,Z2797,Z2797⟩,Z3876⟩,⟨⟨Z761,(R Z6070 u70 70),Z761,Z761⟩,⟨Z2027,(R Z7036 u70 70),Z2027,Z2027⟩,(R Z3051 u121 121),Z5062⟩,⟨⟨(R u32 Z1209 32),(R Z6338 u122 122),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u105 Z2340 105),(R Z7385 u122 122),(R u105 Z2340 105),(R u105 Z2340 105)⟩,Z3321,Z5264⟩,⟨⟨(R u32 Z1523 32),Z6578,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u113 Z2612 113),(R Z7591 u98 98),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3618,Z5526⟩⟩,⟨⟨⟨(R (R Z538 u3 3) u9 9),Z5849,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1869 u68 68),(R (R Z6860 u68 68) u122 122),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2836,Z7838,Z2836,Z2836⟩,Z4768⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z6126 u89 89),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R Z7104 u122 122),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121)⟩,Z3109,Z5103⟩,⟨⟨Z1316,(R (R Z6392 u82 82) u122 122),Z1316,Z1316⟩,⟨(R u112 Z2386 112),(R Z7443 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3380,Z5306⟩,⟨⟨(R u32 Z1578 32),Z6624,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2665,(R (R Z7688 u89 89) u98 98),Z2665,Z2665⟩,Z3665,Z5597⟩⟩⟩,⟨⟨⟨⟨Z262,Z5684,Z262,Z262⟩,⟨(R u96 Z1643 96),(R Z6706 u122 122),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 (R u85 Z2726 85) 113),(R Z7711 u89 89),(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩,Z3793⟩,⟨⟨Z632,(R Z5966 u68 68),Z632,Z632⟩,⟨(R Z1971 u98 98),(R Z6940 u70 70),(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R u57 Z2947 57),Z4882⟩,⟨⟨Z1022,Z6242,Z1022,Z1022⟩,⟨Z2235,(R Z7160 u122 122),Z2235,Z2235⟩,Z3182,Z5173⟩,⟨⟨Z1411,(R Z6498 u89 89),Z1411,Z1411⟩,⟨(R u48 Z2461 48),(R (R Z7518 u82 82) u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3455,Z5373⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5744,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6771 u68 68),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2776,(R Z7742 u98 98),Z2776,Z2776⟩,Z3858⟩,⟨⟨(R Z694 u10 10),(R Z6026 u68 68),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z2004,(R (R Z6993 u70 70) u98 98),Z2004,Z2004⟩,Z3031,Z5001⟩,⟨⟨(R Z1119 u21 21),Z6290,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z2295,(R Z7347 u89 89),Z2295,Z2295⟩,Z3264,Z5230⟩,⟨⟨(R u96 Z1457 96),(R Z6532 u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2485 112),(R (R Z7564 u82 82) u122 122),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3531,Z5412⟩⟩,⟨⟨⟨(R u74 Z501 74),Z5792,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R (R Z1817 u67 67) u97 97),(R (R Z6837 u68 68) u89 89),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨Z2817,Z7792,Z2817,Z2817⟩,Z3880⟩,⟨⟨Z775,(R (R Z6090 u70 70) u122 122),Z775,Z775⟩,⟨(R u48 Z2047 48),(R Z7071 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3067,Z5067⟩,⟨⟨(R u32 Z1221 32),Z6348,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2350 48),(R (R Z7400 u82 82) u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3327,Z5271⟩,⟨⟨(R u32 Z1533 32),(R Z6590 u122 122),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u113 Z2616 113),(R Z7602 u122 122),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3633,Z5547⟩⟩,⟨⟨⟨(R (R Z559 u67 67) u73 73),Z5862,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6872 u68 68),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2840,(R Z7846 u122 122),Z2840,Z2840⟩,Z4775⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z6136,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R Z2159 u10 10) u41 41),(R Z7120 u89 89),(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,Z3121,Z5127⟩,⟨⟨Z1372,(R Z6406 u89 89),Z1372,Z1372⟩,⟨(R u48 Z2404 48),Z7457,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3394,Z5330⟩,⟨⟨(R u96 Z1599 96),(R Z6664 u122 122),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2671,(R (R Z7693 u89 89) u98 98),Z2671,Z2671⟩,Z3675,Z5623⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21311 ok21311)
