import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s36894 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3383707) (lf 1071964470836248644) (lf 1138821)) (node (lf 1053944579064430763) (lf 7822176177757792567324) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 127557845983428) (lf 1157559254988521498) (lf 127557845983428) (lf 127557845983428)) (node (lf 2900074) (lf 8781343811501069385742) (lf 2900074) (lf 2900074))) (node (node (lf 2080514063) (lf 3539273) (lf 2080514063) (lf 2080514063)) (node (lf 3288670225) (lf 8043618180232095678508) (lf 3288670225) (lf 3288670225)) (node (lf 1071978770998050958) (lf 1098993765584617505) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980418765) (lf 7748371182666264117268) (lf 16980418765) (lf 16980418765))) (node (node (lf 10330573028833030774804) (lf 3506553) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 3825639449) (lf 9372080998813587701818) (lf 3825639449) (lf 3825639449)) (node (lf 9003002018649834406036) (lf 765702099425329160) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905641205973) (lf 8781532969282489057306) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1319069) (lf 927851487487967304) (lf 1319069) (lf 1319069)) (node (lf 12819292335) (lf 141297176444936) (lf 12819292335) (lf 12819292335)) (node (lf 138003407790235) (lf 639588117598289932) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067032763) (lf 9002776811174164250662) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 581671) (lf 3473689) (lf 1098989367538040902) (lf 581671)) (node (lf 12684992683) (lf 9372026939125384740892) (lf 12684992683) (lf 12684992683)) (node (lf 8634058124478159274122) (lf 91268122722342) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443547813) (lf 8781397854696597929998) (lf 16443547813) (lf 16443547813))) (node (node (lf 1187857) (lf 3342675) (lf 1187857) (lf 1187857)) (node (lf 16308986039) (lf 9371864819434403758126) (lf 16308986039) (lf 16308986039)) (node (lf 16174948557) (lf 765688905285599240) (lf 16174948557) (lf 16174948557)) (node (lf 69826438324271) (lf 7748398204264028389396) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 102815008792731) (lf 3441023) (lf 102815008792731) (lf 102815008792731)) (node (lf 67623924883483) (lf 9372026963314640552008) (lf 67623924883483) (lf 67623924883483)) (node (lf 1777753) (lf 1071947978161569800) (lf 1777753) (lf 1777753)) (node (lf 1684412239320891446) (lf 9224480007033692536858) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1026919682631073957) (lf 1135024766928781398) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 2105535) (lf 141303216979976) (lf 2105535) (lf 2105535)) (node (lf 6241755165) (lf 6272640659568023879692) (lf 6241755165) (lf 6241755165)) (node (lf 14020102025499227422780) (lf 1125991174495584294) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 13624500363) (lf 3195173) (lf 1126034055449444422) (lf 13624500363)) (node (lf 61026049810447) (lf 9150368779262130241576) (lf 61026049810447) (lf 61026049810447)) (node (lf 112713566560397) (lf 1157555957527330858) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835670185) (lf 9076680867865308987406) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 936845490254913676) (lf 3228003) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 16443220149) (lf 8855364995867386429492) (lf 16443220149) (lf 16443220149)) (node (lf 981902380739748034) (lf 945833992576417800) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 13577380161132323012656) (lf 7748542319452104507412) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 85835946946058649289785356) (lf 878300893853155356) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 138001260044443) (lf 9298140911126400680014) (lf 138001260044443) (lf 138001260044443)) (node (lf 16711885001) (lf 1044942872669356040) (lf 16711885001) (lf 16711885001)) (node (lf 66528306077785) (lf 9224137738959569895460) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 57727112241189) (lf 7822194185559232315408) (lf 57727112241189) (lf 57727112241189)) (node (lf 178126521434181) (lf 1157562552583929868) (lf 178126521434181) (lf 178126521434181)) (node (lf 6376054863) (lf 7748515293456293724172) (lf 6376054863) (lf 6376054863)) (node (lf 115457138711704186097745982) (lf 7748515309948968140842) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 112711552835723) (lf 3359031) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403384938639) (lf 8855364989270316662824) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232104534031) (lf 111059332055110) (lf 52232104534031) (lf 52232104534031)) (node (lf 1925291) (lf 9224317870850037137422) (lf 1925291) (lf 1925291))) (node (node (lf 117110136348821) (lf 3482023) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416639143) (lf 9371927874227233570870) (lf 12416639143) (lf 12416639143)) (node (lf 119311307530437) (lf 1098959680723648520) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577880275) (lf 7453232287984164061210) (lf 16577880275) (lf 16577880275))) (node (node (lf 34636696870927) (lf 1135014319756378152) (lf 34636696870927) (lf 34636696870927)) (node (lf 12684992669) (lf 9298276023513268551766) (lf 12684992669) (lf 12684992669)) (node (lf 67626072629275) (lf 1107996566926999560) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445854497302006923448) (lf 8781559996377811468324) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1044936279962468516) (lf 7527028270378879615000) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1468220762757857351) (lf 882786895388745748) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 778329) (lf 9224317869750525509644) (lf 778329) (lf 778329)) (node (lf 1056889) (lf 9076707904856236048426) (lf 1056889) (lf 1056889))))) (node (node (node (node (lf 10000375941) (lf 3375377) (lf 7748542345840383574084) (lf 10000375941)) (node (lf 1417261) (lf 9371729701549977747484) (lf 1417261) (lf 1417261)) (node (lf 50033081294923) (lf 882795697723179044) (lf 50033081294923) (lf 50033081294923)) (node (lf 1990891) (lf 6125057700878335901710) (lf 1990891) (lf 1990891))) (node (node (lf 3154370575) (lf 3260747) (lf 3154370575) (lf 3154370575)) (node (lf 11879702697) (lf 9371873825534146887724) (lf 11879702697) (lf 11879702697)) (node (lf 5436465169) (lf 1157560359734657128) (lf 5436465169) (lf 5436465169)) (node (lf 1135039063198040236) (lf 9076536755975767752724) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 14563877013) (lf 3277179) (lf 14563877013) (lf 14563877013)) (node (lf 12416639157) (lf 8855365006862502707272) (lf 12416639157) (lf 12416639157)) (node (lf 1761367) (lf 945846087204503560) (lf 1761367) (lf 1761367)) (node (lf 9298276040563618513076) (lf 909811792090808346) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 29140078370853) (lf 1135017070347386952) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325167) (lf 141298250317832) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956933029609626) (lf 666609715362562060) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140204578660539) (lf 7453367402570055188518) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 40133852274697) (lf 3277083) (lf 1071972167417741382) (lf 40133852274697)) (node (lf 11879686285) (lf 8043618172535514284062) (lf 11879686285) (lf 11879686285)) (node (lf 42336231399437) (lf 945847189870624806) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642281) (lf 765690006676520974) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 26939175854089) (lf 3359063) (lf 26939175854089) (lf 26939175854089)) (node (lf 16241868980) (lf 9150512897748741242926) (lf 16241868980) (lf 16241868980)) (node (lf 16174948497) (lf 1044912086343319560) (lf 16174948497) (lf 16174948497)) (node (lf 13503584176538449985582) (lf 882786895523250196) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 120409073885339) (lf 900827137522073616) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916399583387) (lf 9371873843126332932172) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973385289) (lf 882798990016725000) (lf 5973385289) (lf 5973385289)) (node (lf 136905775308983) (lf 7453232293481722200100) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1368103) (lf 1144050657881211000) (lf 1368103) (lf 1368103)) (node (lf 1515697) (lf 747674512614801420) (lf 1515697) (lf 1515697)) (node (lf 16980353243) (lf 7748380185467472363532) (lf 16980353243) (lf 16980353243)) (node (lf 16980599005) (lf 9002920926362240368678) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 42333143965709) (lf 3326245) (lf 9224317903835385970762) (lf 42333143965709)) (node (lf 131403519221931) (lf 7379517376979811090472) (lf 131403519221931) (lf 131403519221931)) (node (lf 114912724033677) (lf 107756837699617) (lf 114912724033677) (lf 114912724033677)) (node (lf 1117020815994978472) (lf 1044913185855422478) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 46732801155093) (lf 3178857) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973625493) (lf 9371927873127721943092) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 1107963581577674760) (lf 1744981) (lf 1744981)) (node (lf 16175194321) (lf 6125057707475405668378) (lf 16175194321) (lf 16175194321))) (node (node (lf 86322065875085) (lf 981891931620196380) (lf 86322065875085) (lf 86322065875085)) (node (lf 8389107771) (lf 9372026966613175435342) (lf 8389107771) (lf 8389107771)) (node (lf 1794139) (lf 1126007667169984520) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445145505848) (lf 8781532974780047196196) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 57728185999397) (lf 7600959357463881646096) (lf 57728185999397) (lf 57728185999397)) (node (lf 117111478853765) (lf 1157518572252381198) (lf 117111478853765) (lf 117111478853765)) (node (lf 6375989279) (lf 945832893065248780) (lf 6375989279) (lf 6375989279)) (node (lf 140204578824383) (lf 9224254835848416624682) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 95118293082253) (lf 3440961) (lf 95118293082253) (lf 95118293082253)) (node (lf 8781442908838841073806) (lf 9150539916047970631720) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405666967755) (lf 141303216980038) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846250187) (lf 9224443971639603740686) (lf 16846250187) (lf 16846250187))) (node (node (lf 954862087519273109) (lf 3277173) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1564855) (lf 9150485882748046737466) (lf 1564855) (lf 1564855)) (node (lf 134705007206611) (lf 747682203089190920) (lf 134705007206611) (lf 134705007206611)) (node (lf 1990867) (lf 9076545766473557393434) (lf 1990867) (lf 1990867))) (node (node (lf 10671579279) (lf 954870334929666092) (lf 10671579279) (lf 10671579279)) (node (lf 4228341815) (lf 9372063002007264231514) (lf 4228341815) (lf 4228341815)) (node (lf 121510733439131) (lf 1098993765584617480) (lf 121510733439131) (lf 121510733439131)) (node (lf 69827377979483) (lf 9076743930354720194596) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1342104577880981547) (lf 9371702677753190219800) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 48933166964745) (lf 1157552657516003348) (lf 48933166964745) (lf 48933166964745)) (node (lf 106390194915959185433296928) (lf 6124985643284297842702) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 2105593) (lf 9002956957358282653738) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 13221666949) (lf 3490065) (lf 9224281871739832057924) (lf 13221666949)) (node (lf 11068316686594672508940) (lf 9371846795140289593372) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 120410416455883) (lf 1157552658589745188) (lf 120410416455883) (lf 120410416455883)) (node (lf 1908965) (lf 7748371179367729233934) (lf 1908965) (lf 1908965))) (node (node (lf 113810124955787) (lf 3457357) (lf 113810124955787) (lf 113810124955787)) (node (lf 11879686289) (lf 7600869301964008489006) (lf 11879686289) (lf 11879686289)) (node (lf 7583965257) (lf 1157562559160598638) (lf 7583965257) (lf 7583965257)) (node (lf 1135039062795190444) (lf 7748380189865518874644) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 32437673631771) (lf 3391869) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416622761) (lf 8855392028460266979400) (lf 12416622761) (lf 12416622761)) (node (lf 12617996333166656897094) (lf 1107975676205760520) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 9298276040562678857908) (lf 1098962979258941466) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 99517413531813) (lf 1144026468625399884) (lf 99517413531813) (lf 99517413531813)) (node (lf 516145) (lf 141298384551944) (lf 516145) (lf 516145)) (node (lf 6241869909) (lf 9224065668171392303116) (lf 6241869909) (lf 6241869909)) (node (lf 9372081034555501134010) (lf 9002893904764476096550) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 10403029131) (lf 3391773) (lf 1071984262045827142) (lf 10403029131)) (node (lf 12684992653) (lf 9372026940224896368670) (lf 12684992653) (lf 12684992653)) (node (lf 12249052440094493458500) (lf 1157559255793827878) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1621361844068098088) (lf 8781415869095107444750) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 82209907429036952849055752) (lf 3408225) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11363716799950966136868) (lf 9150666020136072118318) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1522266157846528083) (lf 666610811518697480) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 131407411798191) (lf 9224254823753788719124) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 981871590655615114) (lf 963877532305375248) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12819325083) (lf 9372026965513663807564) (lf 12819325083) (lf 12819325083)) (node (lf 8120901657) (lf 1044928579017981960) (lf 8120901657) (lf 8120901657)) (node (lf 1144050661371822262) (lf 9076545771971115532324) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 1324087980348211239) (lf 7822122127965194256400) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 9445588753034933305504) (lf 1157532865769537548) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832803997) (lf 9076545758776975998988) (lf 14832803997) (lf 14832803997)) (node (lf 139104664395965) (lf 8781596026274342125606) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1207006483456327693) (lf 3195179) (lf 9224444021117626990696) (lf 1207006483456327693)) (node (lf 105015105904807) (lf 9150422822457658785832) (lf 105015105904807) (lf 105015105904807)) (node (lf 13758931085) (lf 1157540566109143108) (lf 13758931085) (lf 13758931085)) (node (lf 7449960523) (lf 1125977980356050958) (lf 7449960523) (lf 7449960523))) (node (node (lf 86321931657349) (lf 3211631) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702322458773) (lf 9371783759039157452854) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135158341) (lf 747678904554258440) (lf 64327135158341) (lf 64327135158341)) (node (lf 16175145137) (lf 7453223280784909303834) (lf 16175145137) (lf 16175145137))) (node (node (lf 121506572230797) (lf 954870333990141982) (lf 121506572230797) (lf 121506572230797)) (node (lf 8389107741) (lf 9371927890719907987540) (lf 8389107741) (lf 8389107741)) (node (lf 67626341195859) (lf 130849266253832) (lf 67626341195859) (lf 67626341195859)) (node (lf 136905775554745) (lf 909817289648947236) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 128104447402149) (lf 9371864802941729341456) (lf 128104447402149) (lf 128104447402149)) (node (lf 7822338331541218279556) (lf 1157536164438687758) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17114587355) (lf 1107962482066505740) (lf 17114587355) (lf 17114587355)) (node (lf 9445881521099734106334) (lf 1071950177185087530) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 112711552966797) (lf 3178821) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450033) (lf 9150666016837537234984) (lf 1450033) (lf 1450033)) (node (lf 122609439694991) (lf 1157540566511796298) (lf 122609439694991) (lf 122609439694991)) (node (lf 16980467917) (lf 7231817312605183361044) (lf 16980467917) (lf 16980467917))) (node (node (lf 14429708441) (lf 3252619) (lf 14429708441) (lf 14429708441)) (node (lf 2023607) (lf 9298086856935755857978) (lf 2023607) (lf 2023607)) (node (lf 134704470319253) (lf 909811792090447880) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528305913909) (lf 8560054946807259938842) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12819095695) (lf 927848737299611694) (lf 12819095695) (lf 12819095695)) (node (lf 4228309023) (lf 9372081032898448162936) (lf 4228309023) (lf 4228309023)) (node (lf 122610245066955) (lf 1108013059601661960) (lf 122610245066955) (lf 122610245066955)) (node (lf 13946306041455445885018) (lf 9076897052742051069988) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 1342130966965370923) (lf 9371846792941266337816) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 48933166948361) (lf 1157516374034399258) (lf 48933166948361) (lf 48933166948361)) (node (lf 2105567) (lf 9002677718788222386190) (lf 2105567) (lf 2105567)) (node (lf 3252619) (lf 9224416965435002257450) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 319497) (lf 3293461) (lf 9224480030123436720196) (lf 319497)) (node (lf 11879686315) (lf 8043735265026314502172) (lf 11879686315) (lf 11879686315)) (node (lf 8634058124478226456770) (lf 1157518573862993958) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 2007269) (lf 7231871352502177021966) (lf 2007269) (lf 2007269))) (node (node (lf 927828394321764490) (lf 3195219) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16174686353) (lf 7600959373956556062766) (lf 16174686353) (lf 16174686353)) (node (lf 14027448521) (lf 639588113840177160) (lf 14027448521) (lf 14027448521)) (node (lf 69826572574799) (lf 9076545763175022510100) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1270046982769180699) (lf 3506557) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 16711622825) (lf 9150548940839411433544) (lf 16711622825) (lf 16711622825)) (node (lf 135804653068499) (lf 91264163037192) (lf 135804653068499) (lf 135804653068499)) (node (lf 66528440148023) (lf 9003083049351756234778) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 125905424130181) (lf 1117009268907638868) (lf 125905424130181) (lf 125905424130181)) (node (lf 96718788214909369626001440) (lf 10805100552) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241820749) (lf 7453223273088327909388) (lf 6241820749) (lf 6241820749)) (node (lf 2072701) (lf 1044926379994955814) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11476787339) (lf 3522845) (lf 1099009158747635782) (lf 11476787339)) (node (lf 34637770743847) (lf 7895981175048344272936) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912724082885) (lf 141298653249578) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108474212521) (lf 882783596988366862) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 114910844559501) (lf 3514795) (lf 114910844559501) (lf 114910844559501)) (node (lf 12416622741) (lf 9372080992216517935150) (lf 12416622741) (lf 12416622741)) (node (lf 120410953392339) (lf 765690004797243400) (lf 120410953392339) (lf 120410953392339)) (node (lf 1080995317913600174) (lf 1071938082557181972) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1286173) (lf 954870333587488792) (lf 1286173) (lf 1286173)) (node (lf 138001528610971) (lf 8855401038958056620110) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384921) (lf 1125993373518610440) (lf 14564384921) (lf 14564384921)) (node (lf 2039929) (lf 7453250307880231714852) (lf 2039929) (lf 2039929))) (node (node (lf 12215189671) (lf 7822176171160722800656) (lf 12215189671) (lf 12215189671)) (node (lf 1613893) (lf 1157552656979132428) (lf 1613893) (lf 1613893)) (node (lf 6376087639) (lf 9076563773175485513740) (lf 6376087639) (lf 6376087639)) (node (lf 69827243729007) (lf 9076843010646034153510) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 95117487743115) (lf 3326251) (lf 95117487743115) (lf 95117487743115)) (node (lf 131404458746027) (lf 9298059825442386935848) (lf 131404458746027) (lf 131404458746027)) (node (lf 44535523139599) (lf 1157559257807093828) (lf 44535523139599) (lf 44535523139599)) (node (lf 7181262891) (lf 9224281842053018107918) (lf 7181262891) (lf 7181262891))) (node (node (lf 117108257235077) (lf 3375473) (lf 117108257235077) (lf 117108257235077)) (node (lf 11437512784544570728486) (lf 7896134305132256542774) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 64327135043605) (lf 909808493555515400) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846332147) (lf 9224110711864247484442) (lf 16846332147) (lf 16846332147))) (node (node (lf 8117414157133615939732) (lf 878301994170105896) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16980091067) (lf 9150566962934502342742) (lf 16980091067) (lf 16980091067)) (node (lf 67626341195803) (lf 945866977925742600) (lf 67626341195803) (lf 67626341195803)) (node (lf 136905641107641) (lf 1098968476817080356) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 128105521160357) (lf 9372026932528314974224) (lf 128105521160357) (lf 128105521160357)) (node (lf 47834058006599) (lf 1157559254183215118) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967038111) (lf 9224281840953506480140) (lf 14967038111) (lf 14967038111)) (node (lf 9445881518900173848766) (lf 7748542331546732412970) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 7527046286980976582794) (lf 3293509) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7583703087) (lf 7600842279266732589100) (lf 7583703087) (lf 7583703087)) (node (lf 999913480378728590) (lf 1157560357721391178) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 16175112365) (lf 9224065672569438814228) (lf 16175112365) (lf 16175112365))) (node (node (lf 14362591384) (lf 3408249) (lf 14362591384) (lf 14362591384)) (node (lf 16577388711) (lf 9298122885732774887482) (lf 16577388711) (lf 16577388711)) (node (lf 121510330671253) (lf 1098962979258581000) (lf 121510330671253) (lf 121510330671253)) (node (lf 1675407238955171892) (lf 9224137733462011756570) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 270365) (lf 981891933230809140) (lf 270365) (lf 270365)) (node (lf 12819325111) (lf 141303216980001) (lf 12819325111) (lf 12819325111)) (node (lf 138003676356763) (lf 1108019656671526920) (lf 138003676356763) (lf 138003676356763)) (node (lf 140204713140443) (lf 7453250308979743342630) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 102816082649227) (lf 9371900836136794882072) (lf 102816082649227) (lf 102816082649227)) (node (lf 128107668906181) (lf 1157536165243994138) (lf 128107668906181) (lf 128107668906181)) (node (lf 1777873) (lf 6272586617472006963214) (lf 1777873) (lf 1777873)) (node (lf 3449251) (lf 9224480015829785559082) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 1597573) (lf 3178765) (lf 1098986069003124804) (lf 1597573)) (node (lf 1053937981860438154) (lf 7379472334386467536924) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 127557846040777) (lf 1157562553523453978) (lf 127557846040777) (lf 127557846040777)) (node (lf 1925349) (lf 9002704740385986658318) (lf 1925349) (lf 1925349))) (node (node (lf 25840603766799) (lf 3162443) (lf 25840603766799) (lf 25840603766799)) (node (lf 7583703081) (lf 9371846803936382615596) (lf 7583703081) (lf 7583703081)) (node (lf 5436465229) (lf 1157562557281550418) (lf 5436465229) (lf 5436465229)) (node (lf 15369609389) (lf 8560027921910960783380) (lf 15369609389) (lf 15369609389))) (node (node (lf 10330573028833030774792) (lf 3187075) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8120639541) (lf 9150503904843137646664) (lf 8120639541) (lf 8120639541)) (node (lf 9002984002601856041108) (lf 882795691481792520) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905641074869) (lf 9002893898167406329882) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1319065) (lf 954873085252239432) (lf 1319065) (lf 1319065)) (node (lf 12819292319) (lf 84664610144264) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956933029675210) (lf 9076437672385918910476) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140204578857179) (lf 9076563787469136674854) (lf 140204578857179) (lf 140204578857179)))) (node (node (node (lf 4899151881) (lf 3490073) (lf 1107996566926999622) (lf 4899151881)) (node (lf 11611234445) (lf 9372062967922403770396) (lf 11611234445) (lf 11611234445)) (node (lf 1679437) (lf 141298384814118) (lf 1679437) (lf 1679437)) (node (lf 15369543845) (lf 9002758783581515202574) (lf 15369543845) (lf 15369543845))) (node (node (lf 9346855575561) (lf 3391829) (lf 9346855575561) (lf 9346855575561)) (node (lf 12483739828) (lf 7896134300734210031662) (lf 12483739828) (lf 12483739828)) (node (lf 14027432081) (lf 76970511663112) (lf 14027432081) (lf 14027432081)) (node (lf 69826438094895) (lf 8781415872393642328084) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 120407194837147) (lf 3506559) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685107371) (lf 9298276015816687157320) (lf 12685107371) (lf 12685107371)) (node (lf 5973401685) (lf 1098969576328445960) (lf 5973401685) (lf 5973401685)) (node (lf 1684415537855774774) (lf 6272640672762163413028) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1026915284316102788) (lf 1144031966183538774) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1548473) (lf 141303619682312) (lf 1548473) (lf 1548473)) (node (lf 8389369885) (lf 7231871351402665394188) (lf 8389369885) (lf 8389369885)) (node (lf 14020102025498824769596) (lf 7748542329347709157414) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 7453250302387237781643) (lf 3227941) (lf 1126035154961088582) (lf 7453250302387237781643)) (node (lf 61026049777679) (lf 9297942731852075089960) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832738507) (lf 1157559256062263338) (lf 14832738507) (lf 14832738507)) (node (lf 1117024664621449416) (lf 9224254820455253835790) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1220629) (lf 3260771) (lf 1220629) (lf 1220629)) (node (lf 12148056213) (lf 9371873829932193398836) (lf 12148056213) (lf 12148056213)) (node (lf 1089988771796639938) (lf 1044913185854963720) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 111225898279995991730552880) (lf 9002920916466635718676) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 85837127663781805736280084) (lf 900827138327379996) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9224227824150619963546) (lf 9371927887421373104206) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564270233) (lf 1071964470836232200) (lf 14564270233) (lf 14564270233)) (node (lf 66528306077753) (lf 882795691616272420) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 57727112241161) (lf 9371720687753653223440) (lf 57727112241161) (lf 57727112241161)) (node (lf 178126521466949) (lf 1157506477624295438) (lf 178126521466949) (lf 178126521466949)) (node (lf 8523604055) (lf 8781532961585907662860) (lf 8523604055) (lf 8523604055)) (node (lf 115457138711701987074490430) (lf 8781532978078582079530) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 86321394720901) (lf 3424567) (lf 86321394720901) (lf 86321394720901)) (node (lf 131404458745999) (lf 9150512894450206359592) (lf 131404458745999) (lf 131404458745999)) (node (lf 61028197556239) (lf 141300800766022) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846282987) (lf 8781695092272004923406) (lf 16846282987) (lf 16846282987))) (node (node (lf 117110136283269) (lf 3506545) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802102669479) (lf 9372026953419035902006) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704738771155) (lf 1107966880112607240) (lf 134704738771155) (lf 134704738771155)) (node (lf 2023667) (lf 7748380193164053757978) (lf 2023667) (lf 2023667))) (node (node (lf 10551960982613844549658) (lf 878300894926897196) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 16980091053) (lf 9372062999808240975958) (lf 16980091053) (lf 16980091053)) (node (lf 104576584825608357357895706) (lf 1126010965704917000) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445854496202495295672) (lf 9224281854147646013476) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1044936280432255142) (lf 7600815246673852039192) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1646665) (lf 882786899482673172) (lf 1646665) (lf 1646665)) (node (lf 778321) (lf 9076870017950147264524) (lf 778321) (lf 778321)) (node (lf 1056881) (lf 9224281857446180896810) (lf 1056881) (lf 1056881))))) (node (node (node (node (lf 11074117765) (lf 3408145) (lf 8781560013969997512772) (lf 11074117765)) (node (lf 26941055131685) (lf 9371765730346996776988) (lf 26941055131685) (lf 26941055131685)) (node (lf 1486246156383649867) (lf 1157532867380150308) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1925315) (lf 6272631653468280750094) (lf 1925315) (lf 1925315))) (node (node (lf 43433863667727) (lf 3293515) (lf 43433863667727) (lf 43433863667727)) (node (lf 11879702673) (lf 9372026947921477763116) (lf 11879702673) (lf 11879702673)) (node (lf 5436448841) (lf 1157562558757945448) (lf 5436448841) (lf 5436448841)) (node (lf 1080992568731861164) (lf 9224110708565712601108) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 14564139161) (lf 3309947) (lf 14564139161) (lf 14564139161)) (node (lf 12416639145) (lf 9150512912042392404040) (lf 12416639145) (lf 12416639145)) (node (lf 65426915254355) (lf 1044925280483049480) (lf 65426915254355) (lf 65426915254355)) (node (lf 9298276040563618382004) (lf 945840589646643226) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 160531650773029) (lf 1144024269602144328) (lf 160531650773029) (lf 160531650773029)) (node (lf 17114325151) (lf 91262015512584) (lf 17114325151) (lf 17114325151)) (node (lf 9224362949183415074970) (lf 6125012663782550487052) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 138005018534075) (lf 7748515307749944885286) (lf 138005018534075) (lf 138005018534075)))) (node (node (node (lf 40134926016521) (lf 3293467) (lf 1098993765584617542) (lf 40134926016521)) (node (lf 103915460010125) (lf 8855364983772758523934) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132458688525) (lf 1157540564095877158) (lf 51132458688525) (lf 51132458688525)) (node (lf 62129453998121) (lf 7453250295785603809294) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 44531361898505) (lf 3391835) (lf 44531361898505) (lf 44531361898505)) (node (lf 16241868982) (lf 9298086850338686091310) (lf 16241868982) (lf 16241868982)) (node (lf 8855378520966094717072) (lf 1098955282677071880) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140203907735759) (lf 7453367392674450538516) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 120407194820747) (lf 918841536031588368) (lf 120407194820747) (lf 120407194820747)) (node (lf 138001394393259) (lf 8043735291414593568844) (lf 138001394393259) (lf 138001394393259)) (node (lf 8120901717) (lf 93463186325512) (lf 8120901717) (lf 8120901717)) (node (lf 140204310421687) (lf 7748380198661611896868) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 3154452519) (lf 1144052856904466556) (lf 3154452519) (lf 3154452519)) (node (lf 2105529) (lf 1157516373094875148) (lf 2105529) (lf 2105529)) (node (lf 14832853149) (lf 8560036924712169029644) (lf 14832853149) (lf 14832853149)) (node (lf 16980598973) (lf 9076707902657212792870) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 42334217707533) (lf 3211559) (lf 8781695125257353756746) (lf 42334217707533)) (node (lf 97318524477583) (lf 9371765736944066543656) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432077) (lf 141300398080068) (lf 14027432077) (lf 14027432077)) (node (lf 1117024664621220008) (lf 1071934784022298638) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 46732801187861) (lf 3211625) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025317) (lf 9372026952319524274228) (lf 134702591025317) (lf 134702591025317)) (node (lf 48933972369477) (lf 1125977980355592200) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175194289) (lf 6272631660065350516762) (lf 16175194289) (lf 16175194289))) (node (node (lf 103914386186389) (lf 1135014318951071772) (lf 103914386186389) (lf 103914386186389)) (node (lf 8389107765) (lf 9372062995410194464846) (lf 8389107765) (lf 8389107765)) (node (lf 67626206978131) (lf 111055641034760) (lf 67626206978131) (lf 67626206978131)) (node (lf 113643749955257345633878072) (lf 9002893903664964468772) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 57727112224777) (lf 7822320286348798918672) (lf 57727112224777) (lf 57727112224777)) (node (lf 125908377247941) (lf 882794047180668942) (lf 125908377247941) (lf 125908377247941)) (node (lf 8523603999) (lf 1044912086343794700) (lf 8523603999) (lf 8523603999)) (node (lf 140204578693311) (lf 909820588183830570) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 112711552868493) (lf 3473729) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959783715651726) (lf 9298113868637915480104) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912858300559) (lf 141303619682374) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846250155) (lf 9076897040647423164430) (lf 16846250155) (lf 16846250155))) (node (node (lf 954862087250813060) (lf 3309941) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16577454263) (lf 9371864826031473524794) (lf 16577454263) (lf 16577454263)) (node (lf 121510330785941) (lf 765696601867108360) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007157) (lf 9224119719063502241818) (lf 2007157) (lf 2007157))) (node (node (lf 12819095707) (lf 963877534184423468) (lf 12819095707) (lf 12819095707)) (node (lf 4228341807) (lf 9372081016405773746266) (lf 4228341807) (lf 4228341807)) (node (lf 138003542139083) (lf 1108000964973576200) (lf 138003542139083) (lf 138003542139083)) (node (lf 69827377979451) (lf 9224317882944665042980) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10994736881380318609451) (lf 7527046284777389129752) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 57729259986953) (lf 1157555956050935828) (lf 57729259986953) (lf 57729259986953)) (node (lf 1827037) (lf 666610814874189838) (lf 1827037) (lf 1827037)) (node (lf 2105585) (lf 9076743933653255077930) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 13221798021) (lf 3522833) (lf 8560235113882099269700) (lf 13221798021)) (node (lf 11068316686594672459788) (lf 7822338307344378200092) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 113813212455051) (lf 1157555957124677668) (lf 113813212455051) (lf 113813212455051)) (node (lf 16443580645) (lf 9076536752677232869390) (lf 16443580645) (lf 16443580645))) (node (node (lf 113811198697611) (lf 3490125) (lf 113811198697611) (lf 113811198697611)) (node (lf 16174686381) (lf 9371765740242601426990) (lf 16174686381) (lf 16174686381)) (node (lf 5436416017) (lf 1157560360539963508) (lf 5436416017) (lf 5436416017)) (node (lf 1957999) (lf 8560036929110215540756) (lf 1957999) (lf 1957999))) (node (node (lf 50029859676187) (lf 3416479) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416622745) (lf 9150539933640156676168) (lf 12416622745) (lf 12416622745)) (node (lf 135804250415315) (lf 1125990074983677960) (lf 135804250415315) (lf 135804250415315)) (node (lf 2023543) (lf 1107970178647900186) (lf 2023543) (lf 2023543))) (node (node (lf 95119098552453) (lf 981897981551394894) (lf 95119098552453) (lf 95119098552453)) (node (lf 499769) (lf 141298653020168) (lf 499769) (lf 499769)) (node (lf 6241869901) (lf 6125057699778824273932) (lf 6241869901) (lf 6241869901)) (node (lf 9372081034554964132026) (lf 9076680881059448520742) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 11476770955) (lf 3440925) (lf 1099005860212703302) (lf 11476770955)) (node (lf 6936768500368374268044) (lf 9372062969021915398174) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344237589254090412032012) (lf 1157560355305472038) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1621357445551554600) (lf 9002776797980024717326) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 97316511015053) (lf 3440993) (lf 97316511015053) (lf 97316511015053)) (node (lf 11363716799950966136852) (lf 9298239972726016966702) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 185823237144659) (lf 693632409685573640) (lf 185823237144659) (lf 185823237144659)) (node (lf 140203773255855) (lf 909808493555925012) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 981886983952629915) (lf 1135014318145765392) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16845889723) (lf 9372062994310682837068) (lf 16845889723) (lf 16845889723)) (node (lf 14564384981) (lf 1071950177184858120) (lf 14564384981) (lf 14564384981)) (node (lf 1117028513516011702) (lf 9224119724561060380708) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 100617059377319) (lf 9371648630159615164432) (lf 100617059377319) (lf 100617059377319)) (node (lf 1614019) (lf 76970511835148) (lf 1614019) (lf 1614019)) (node (lf 16980353229) (lf 9224119711366920847372) (lf 16980353229) (lf 16980353229)) (node (lf 16980353213) (lf 9002956955159259398182) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 1207006484530069517) (lf 3244331) (lf 9224471046013926146158) (lf 1207006484530069517)) (node (lf 96218744414351) (lf 7600959370658021179432) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832738445) (lf 1157552660737228868) (lf 14832738445) (lf 14832738445)) (node (lf 7449960491) (lf 7748542316153569624078) (lf 7449960491) (lf 7449960491))) (node (node (lf 99516339658901) (lf 3244399) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424645268) (lf 7822320307239519846454) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 46734814781461) (lf 765693303332175880) (lf 46734814781461) (lf 46734814781461)) (node (lf 16174948529) (lf 7748371185964799000602) (lf 16174948529) (lf 16174948529))) (node (node (lf 103914386137229) (lf 981891931754414110) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685107381) (lf 9372026969911710318676) (lf 12685107381) (lf 12685107381)) (node (lf 52232909905947) (lf 134148203790344) (lf 52232909905947) (lf 52232909905947)) (node (lf 136905775456441) (lf 945846087204782116) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 128104984289447) (lf 9371873810140984098832) (lf 128104984289447) (lf 128104984289447)) (node (lf 8412634141899923931268) (lf 1157540562485264398) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14967070879) (lf 1125976880844423180) (lf 14967070879) (lf 14967070879)) (node (lf 9445881521099734106302) (lf 1098971775351963690) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 6346382602072256233604) (lf 3195205) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719405) (lf 9372026945722454507560) (lf 3288719405) (lf 3288719405)) (node (lf 131405532717199) (lf 1157552661139882058) (lf 131405532717199) (lf 131405532717199)) (node (lf 15772262573) (lf 693635711173345300) (lf 15772262573) (lf 15772262573))) (node (node (lf 14429905049) (lf 3277175) (lf 14429905049) (lf 14429905049)) (node (lf 12819292327) (lf 9371873833230728282170) (lf 12819292327) (lf 12819292327)) (node (lf 134704738771141) (lf 945840589646282760) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727329169461) (lf 8781415875692177211418) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14966579343) (lf 900827139937992756) (lf 14966579343) (lf 14966579343)) (node (lf 8523341879) (lf 17247551521) (lf 8523341879) (lf 8523341879)) (node (lf 138003676356819) (lf 1126027458379579400) (lf 138003676356819) (lf 138003676356819)) (node (lf 13946306041455445884986) (lf 9224480012531250675748) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 102816082665643) (lf 9371864807339775852568) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729259970569) (lf 1157518573057687578) (lf 57729259970569) (lf 57729259970569)) (node (lf 1810649) (lf 9076464695083194810382) (lf 1810649) (lf 1810649)) (node (lf 3285391) (lf 9003083058147849257002) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 581641) (lf 3326229) (lf 945866977925742662) (lf 581641)) (node (lf 103915460059301) (lf 9371900838335818137628) (lf 103915460059301) (lf 103915460059301)) (node (lf 8043708269824413548682) (lf 1157532867514368038) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1876165) (lf 747675608167006222) (lf 1876165) (lf 1876165))) (node (node (lf 927837190414786698) (lf 3227987) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8855234388183685070992) (lf 8855337970971087274030) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16174948559) (lf 666609712007053320) (lf 16174948559) (lf 16174948559)) (node (lf 69826572574767) (lf 7231889370199221420052) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1270064574955225115) (lf 3359103) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 16711622809) (lf 9298122893429356281928) (lf 16711622809) (lf 16711622809)) (node (lf 14967038163) (lf 909818389160312840) (lf 14967038163) (lf 14967038163)) (node (lf 69826975031351) (lf 9076870025646728658970) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99517413499013) (lf 1135023667417153620) (lf 99517413499013) (lf 99517413499013)) (node (lf 1564861) (lf 17247551496) (lf 1564861) (lf 1564861)) (node (lf 8389369941) (lf 7748371178268217606156) (lf 8389369941) (lf 8389369941)) (node (lf 68727732084829) (lf 1071947978161831974) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 13624270987) (lf 3359007) (lf 1108016358136594502) (lf 13624270987)) (node (lf 25841409253391) (lf 7379481348182792060968) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027432139) (lf 1157536166317735978) (lf 14027432139) (lf 14027432139)) (node (lf 136905372803273) (lf 7453367389375915655182) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 936836693155233932) (lf 3539297) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 16443187381) (lf 9371765743541136310324) (lf 16443187381) (lf 16443187381)) (node (lf 133605361361107) (lf 882783596853706760) (lf 133605361361107) (lf 133605361361107)) (node (lf 1144046262788145326) (lf 1098959680724058132) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 15944730714125) (lf 1144021517937393688) (lf 15944730714125) (lf 15944730714125)) (node (lf 12550758555) (lf 9150548944137946316878) (lf 12550758555) (lf 12550758555)) (node (lf 14564368585) (lf 107756837699592) (lf 14564368585) (lf 14564368585)) (node (lf 66528440393833) (lf 7748398213060121411620) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12215238823) (lf 7895963147455695224848) (lf 12215238823) (lf 12215238823)) (node (lf 46734412161093) (lf 1157555955514064908) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087631) (lf 9224137725765430362124) (lf 6376087631) (lf 6376087631)) (node (lf 69827243728959) (lf 9224443984833743274022) (lf 69827243728959) (lf 69827243728959)))) (node (node (node (lf 112709673787531) (lf 3457325) (lf 112709673787531) (lf 112709673787531)) (node (lf 131403384971407) (lf 9371846801737359360040) (lf 131403384971407) (lf 131403384971407)) (node (lf 52232104534087) (lf 1157560357318737988) (lf 52232104534087) (lf 52232104534087)) (node (lf 1958123) (lf 8781596013080202592270) (lf 1958123) (lf 1958123))) (node (node (lf 117110136316053) (lf 3408241) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416639143) (lf 9150512902146787754038) (lf 12416639143) (lf 12416639143)) (node (lf 102762089264516544363790356) (lf 945837291111350280) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662547) (lf 6272640667264605274138) (lf 16443662547) (lf 16443662547))) (node (node (lf 8117414157133615939724) (lf 900827139132686376) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685058221) (lf 9298140915524447191126) (lf 12685058221) (lf 12685058221)) (node (lf 67626072694859) (lf 1044946171204288520) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445854497302812360920) (lf 1107975676206039076) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 828759099802173604) (lf 9372062961325334003728) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5302198343) (lf 1157562552718147598) (lf 5302198343) (lf 5302198343)) (node (lf 17114587343) (lf 8560235083095773691916) (lf 17114587343) (lf 17114587343)) (node (lf 2105473) (lf 8560199070791429079082) (lf 2105473) (lf 2105473)))) (node (node (node (lf 7527046286980775231620) (lf 3342661) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288703017) (lf 8855220876281263800364) (lf 3288703017) (lf 3288703017)) (node (lf 1071971074416656526) (lf 1157562556744679498) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16980517069) (lf 6125057704176870785044) (lf 16980517069) (lf 16980517069))) (node (node (lf 14362787992) (lf 3424633) (lf 14362787992) (lf 14362787992)) (node (lf 3825655861) (lf 9371909862027747311674) (lf 3825655861) (lf 3825655861)) (node (lf 134704470204565) (lf 1107970178647539720) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104933028083) (lf 882790194058133530) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 270361) (lf 1144021519816441908) (lf 270361) (lf 270361)) (node (lf 12819325103) (lf 141303619682337) (lf 12819325103) (lf 12819325103)) (node (lf 138003407855819) (lf 1126034055449444360) (lf 138003407855819) (lf 138003407855819)) (node (lf 140204713140411) (lf 7748398214159633039398) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 129205167055019) (lf 9372026936926361485336) (lf 129205167055019) (lf 129205167055019)) (node (lf 1044953874766045380) (lf 1157540563290570778) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 2105561) (lf 693632412638461966) (lf 2105561) (lf 2105561)) (node (lf 3482023) (lf 909834881834991684) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 1597579) (lf 3244301) (lf 1107993268392083524) (lf 1597579)) (node (lf 1053944578930204810) (lf 7822194192156302082076) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1044953874766045380) (lf 1157516374705487908) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1990885) (lf 9076491716680959082510) (lf 1990885) (lf 1990885))) (node (node (lf 43432789811215) (lf 3195211) (lf 43432789811215) (lf 43432789811215)) (node (lf 7583703057) (lf 7822338316140471222316) (lf 7583703057) (lf 7583703057)) (node (lf 5436465225) (lf 1157555961688080488) (lf 5436465225) (lf 5436465225)) (node (lf 16980222125) (lf 8781388850795878055956) (lf 16980222125) (lf 16980222125))) (node (node (lf 84628054252200188107194376) (lf 3219847) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8120639529) (lf 9371864833728054919240) (lf 8120639529) (lf 8120639529)) (node (lf 9003002017000365523092) (lf 90164651393032) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664330421) (lf 9076680874462378754074) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1319057) (lf 981894683016511560) (lf 1319057) (lf 1319057)) (node (lf 17114325175) (lf 84671052595208) (lf 17114325175) (lf 17114325175)) (node (lf 8191345281055680184474) (lf 6124985642184786214924) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 140204578857147) (lf 9224137740059081523238) (lf 140204578857147) (lf 140204578857147)))) (node (node (node (lf 4899282953) (lf 3162395) (lf 1126010965704917062) (lf 4899282953)) (node (lf 97318390243469) (lf 9372080982320913285148) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921925) (lf 1157536166049300518) (lf 44535388921925) (lf 44535388921925)) (node (lf 1908841) (lf 9224119712466432475150) (lf 1908841) (lf 1908841))) (node (node (lf 26939175854093) (lf 3424597) (lf 26939175854093) (lf 26939175854093)) (node (lf 133053390700724) (lf 8043708253324154880046) (lf 133053390700724) (lf 133053390700724)) (node (lf 16174948553) (lf 909804095508938760) (lf 16174948553) (lf 16174948553)) (node (lf 13503584177088541573166) (lf 9002776801278559600660) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 102814874558603) (lf 878285499884830736) (lf 102814874558603) (lf 102814874558603)) (node (lf 12685107355) (lf 9372062992111659581512) (lf 12685107355) (lf 12685107355)) (node (lf 5973401673) (lf 1107976775717404680) (lf 5973401673) (lf 5973401673)) (node (lf 140204444672215) (lf 7231871364596804927524) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1026919682362613892) (lf 1144034165206794330) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1548465) (lf 141304022384648) (lf 1548465) (lf 1548465)) (node (lf 14832853205) (lf 747674508655378444) (lf 14832853205) (lf 14832853205)) (node (lf 16980599029) (lf 8560199068592405823526) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 1155085) (lf 3260709) (lf 8781596046065551425610) (lf 1155085)) (node (lf 97318524510375) (lf 9371729708147047514152) (lf 97318524510375) (lf 97318524510375)) (node (lf 13758980237) (lf 1157560355573907498) (lf 13758980237) (lf 13758980237)) (node (lf 1117024664621449384) (lf 909805195021041678) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 29139004497941) (lf 3309923) (lf 29139004497941) (lf 29139004497941)) (node (lf 16443154597) (lf 9371900851529957670964) (lf 16443154597) (lf 16443154597)) (node (lf 1089990970819895490) (lf 1071934784021839880) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 13577380161131920359472) (lf 9224281845351552991252) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 85837127663781805736280076) (lf 954870333855924252) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094124085) (lf 9150666037728258162766) (lf 4094124085) (lf 4094124085)) (node (lf 16711884953) (lf 1098986069003108360) (lf 16711884953) (lf 16711884953)) (node (lf 66528305946681) (lf 7748515306650433257508) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 26940786647049) (lf 9371756716550672252944) (lf 26940786647049) (lf 26940786647049)) (node (lf 117111747322053) (lf 1157509776159227918) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376054815) (lf 9076680866765797359628) (lf 6376054815) (lf 6376054815)) (node (lf 140204578889967) (lf 9002893906963499352106) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 95117487743109) (lf 3350935) (lf 95117487743109) (lf 95117487743109)) (node (lf 7010555477762724118670) (lf 9371873823335123632168) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 61028197523471) (lf 141301337702470) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040943819) (lf 9076842997451894620174) (lf 16040943819) (lf 16040943819))) (node (node (lf 810733705035423876) (lf 3539313) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 16577405111) (lf 9372062982216054931510) (lf 16577405111) (lf 16577405111)) (node (lf 119311307530389) (lf 1125981278890524680) (lf 119311307530389) (lf 119311307530389)) (node (lf 16846315731) (lf 8560036932408750424090) (lf 16846315731) (lf 16846315731))) (node (node (lf 86441664369572614550798350) (lf 900827139401121836) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 16980091037) (lf 9372081014206750490710) (lf 16980091037) (lf 16980091037)) (node (lf 121510733439179) (lf 1044950569250865160) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056315) (lf 8781596025174830497828) (lf 2056315) (lf 2056315))) (node (node (lf 1044936280432255140) (lf 7822176175558769311768) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 57729259987013) (lf 141297176854548) (lf 57729259987013) (lf 57729259987013)) (node (lf 761945) (lf 9224443970540092112908) (lf 761945) (lf 761945)) (node (lf 2105599) (lf 8560235099588448108586) (lf 2105599) (lf 2105599))))) (node (node (node (node (lf 13221601413) (lf 3440913) (lf 9002920942854914785348) (lf 13221601413)) (node (lf 33538124898341) (lf 8043618171436002656284) (lf 33538124898341) (lf 33538124898341)) (node (lf 1486246157188956235) (lf 141298250596388) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1990851) (lf 738668408912248846) (lf 1990851) (lf 1990851))) (node (node (lf 113810124972175) (lf 3342667) (lf 113810124972175) (lf 113810124972175)) (node (lf 16174686383) (lf 9372062976718496792620) (lf 16174686383) (lf 16174686383)) (node (lf 7583965261) (lf 1157559260625666158) (lf 7583965261) (lf 7583965261)) (node (lf 1135039063197843628) (lf 7231871355800711905300) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 972878685320454292) (lf 3342715) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12416639129) (lf 9371873840927309676616) (lf 12416639129) (lf 12416639129)) (node (lf 65427317907539) (lf 1071946878649925640) (lf 65427317907539) (lf 65427317907539)) (node (lf 9150688575524852891828) (lf 1044919782925189146) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 160532187643941) (lf 954875284275494988) (lf 160532187643941) (lf 160532187643941)) (node (lf 516157) (lf 91270269943816) (lf 516157) (lf 516157)) (node (lf 9224371956382669815962) (lf 693631313126834188) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 138004481663163) (lf 8560172046994641551398) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 40134926082057) (lf 3326235) (lf 1108000964973576262) (lf 40134926082057)) (node (lf 12684992677) (lf 9371873817837565493278) (lf 12684992677) (lf 12684992677)) (node (lf 44535388872717) (lf 1157552658723962918) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500509225) (lf 7748398200965493506062) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 82209907429036952849072140) (lf 3318163) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1482805) (lf 9371873826633658515502) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 1107962482066030600) (lf 1728595) (lf 1728595)) (node (lf 140203907735727) (lf 7748515297854340235284) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 120409073901723) (lf 927848735286345744) (lf 120409073901723) (lf 120409073901723)) (node (lf 138001394393243) (lf 9371900864724097204300) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973385241) (lf 909820588183601160) (lf 5973385241) (lf 5973385241)) (node (lf 140204310192311) (lf 8560036937906308562980) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 3691323431) (lf 7822104113566684741648) (lf 3691323431) (lf 3691323431)) (node (lf 2105521) (lf 882794047046451212) (lf 2105521) (lf 2105521)) (node (lf 14832804045) (lf 8781397853597086302220) (lf 14832804045) (lf 14832804045)) (node (lf 16980549853) (lf 9224281855247157641254) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 42334217805837) (lf 3326247) (lf 9224444004624952574026) (lf 42334217805837)) (node (lf 131403519221927) (lf 7379535391378320605224) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832738501) (lf 1157536168062566468) (lf 14832738501) (lf 14832738501)) (node (lf 1925227) (lf 1098956382189174798) (lf 1925227) (lf 1925227))) (node (node (lf 1243039680132481045) (lf 3260777) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 103915996881045) (lf 9372062981116543303732) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327403610195) (lf 693635708220506120) (lf 64327403610195) (lf 64327403610195)) (node (lf 132507191877809) (lf 7231862351899992031258) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 121506572230805) (lf 878304192522305566) (lf 121506572230805) (lf 121506572230805)) (node (lf 4094009373) (lf 9372081009808703979598) (lf 4094009373) (lf 4094009373)) (node (lf 67626206978123) (lf 115454224416776) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905775554793) (lf 9076680879959936892964) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 97318121824421) (lf 9371846788543219826704) (lf 97318121824421) (lf 97318121824421)) (node (lf 117111747289221) (lf 1157532865903755278) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967070935) (lf 1071933684510670860) (lf 14967070935) (lf 14967070935)) (node (lf 140204310388959) (lf 945849385739665450) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 95118293049477) (lf 3522881) (lf 95118293049477) (lf 95118293049477)) (node (lf 8781505959783715618958) (lf 9371900844932887904296) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405666967695) (lf 141303753916486) (lf 131405666967695) (lf 131405666967695)) (node (lf 15772246187) (lf 9224470993237368012814) (lf 15772246187) (lf 15772246187))) (node (node (lf 954862087519248516) (lf 3342709) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1499303) (lf 7896134307331279798330) (lf 1499303) (lf 1499303)) (node (lf 134704470319301) (lf 882790193923571720) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727597867093) (lf 765696603746287642) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14966579355) (lf 981891932693938220) (lf 14966579355) (lf 14966579355)) (node (lf 4228341791) (lf 9372063014101892137072) (lf 4228341791) (lf 4228341791)) (node (lf 121510733373595) (lf 1126015363751493640) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727731871803) (lf 9076870031144286797860) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1342130966160048171) (lf 9371765728147973521432) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 44535120437257) (lf 1098959680723755028) (lf 44535120437257) (lf 44535120437257)) (node (lf 1827033) (lf 7748299121773691174926) (lf 1827033) (lf 1827033)) (node (lf 3187075) (lf 9224317886243199926314) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 882795696851353733) (lf 3178773) (lf 9224317900536851087428) (lf 882795696851353733)) (node (lf 97318390292645) (lf 8043699236229295472668) (lf 97318390292645) (lf 97318390292645)) (node (lf 129207314784459) (lf 1157559255659610148) (lf 129207314784459) (lf 129207314784459)) (node (lf 15638241477) (lf 9224110705267177717774) (lf 15638241477) (lf 15638241477))) (node (node (lf 113811198828687) (lf 3457359) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879653521) (lf 7600896323561772761134) (lf 11879653521) (lf 11879653521)) (node (lf 7583965201) (lf 1157562559563251828) (lf 7583965201) (lf 7583965201)) (node (lf 69826572574827) (lf 8781397857995132813332) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 50031738724379) (lf 3441021) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711622837) (lf 9371900862525073948744) (lf 16711622837) (lf 16711622837)) (node (lf 14564384979) (lf 765703198936973320) (lf 14564384979) (lf 14564384979)) (node (lf 69827109511255) (lf 1125984577425817626) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 125905692598437) (lf 1135020368882270286) (lf 125905692598437) (lf 125905692598437)) (node (lf 466993) (lf 141300398063624) (lf 466993) (lf 466993)) (node (lf 8389369947) (lf 6272631652368769122316) (lf 8389369947) (lf 8389369947)) (node (lf 9298289549712696230074) (lf 909818389160575014) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 13624254603) (lf 3473693) (lf 1108013059601662022) (lf 13624254603)) (node (lf 1433647) (lf 9372080983420424912926) (lf 1433647) (lf 1433647)) (node (lf 12249052440094493458444) (lf 1157562554328760358) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1621361843598065704) (lf 9076563774274997141518) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 114908697059469) (lf 3473761) (lf 114908697059469) (lf 114908697059469)) (node (lf 93091568025198314593222676) (lf 9372026949020989390894) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 185823505580115) (lf 738668406630367240) (lf 185823505580115) (lf 185823505580115)) (node (lf 1144046262788374734) (lf 945837291111759892) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 981886983818403978) (lf 878294296514854936) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 105015911211163) (lf 9372081008709192351820) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564384969) (lf 1098971775351734280) (lf 14564384969) (lf 14564384969)) (node (lf 1144050661371592886) (lf 7231889378995314442276) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 100067236446375) (lf 6346391609265000529936) (lf 100067236446375) (lf 100067236446375)) (node (lf 1663171) (lf 141296639983628) (lf 1663171) (lf 1663171)) (node (lf 14832738461) (lf 765688907164893196) (lf 14832738461) (lf 14832738461)) (node (lf 9445872513900345000124) (lf 9224317884044176670758) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1207006484530167821) (lf 3260715) (lf 9224480053213180903534) (lf 1207006484530167821)) (node (lf 131403384971431) (lf 7822320299542938452008) (lf 131403384971431) (lf 131403384971431)) (node (lf 8117504253868195217548) (lf 1157555959272161348) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8255266891) (lf 8560199055398266290190) (lf 8255266891) (lf 8255266891))) (node (node (lf 117108525703317) (lf 3260783) (lf 117108525703317) (lf 117108525703317)) (node (lf 1499191) (lf 9371846809433940754486) (lf 1499191) (lf 1499191)) (node (lf 64327135158293) (lf 882786895388639240) (lf 64327135158293) (lf 64327135158293)) (node (lf 9445818464106941382832) (lf 8781388854094412939290) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 6936696433977169445004) (lf 878296496611885096) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12685107373) (lf 9372062998708729348180) (lf 12685107373) (lf 12685107373)) (node (lf 67626341195851) (lf 135247849635848) (lf 67626341195851) (lf 67626341195851)) (node (lf 136905775325369) (lf 1044925280483328036) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 128105521160359) (lf 7896161305839299887120) (lf 128105521160359) (lf 128105521160359)) (node (lf 8412670170696942895236) (lf 1157552657113350158) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14967038159) (lf 7748542315054057996300) (lf 14967038159) (lf 14967038159)) (node (lf 9445881521099733975230) (lf 1107978974740922410) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 7526974222789667537028) (lf 3227973) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719401) (lf 9372062974519473537064) (lf 3288719401) (lf 3288719401)) (node (lf 131406606491791) (lf 1157555959674814538) (lf 131406606491791) (lf 131406606491791)) (node (lf 16980517093) (lf 8781343814799604269076) (lf 16980517093) (lf 16980517093))) (node (node (lf 14429905055) (lf 3309943) (lf 14429905055) (lf 14429905055)) (node (lf 135802505322663) (lf 8043744288718243676218) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311307415701) (lf 1044919782924828680) (lf 119311307415701) (lf 119311307415701)) (node (lf 1675407239156768820) (lf 9002776804577094483994) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 8191210140627843104910) (lf 918841538447507508) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523341871) (lf 141300800765985) (lf 8523341871) (lf 8523341871)) (node (lf 122610245066907) (lf 1108016358136594440) (lf 122610245066907) (lf 122610245066907)) (node (lf 13946297033705294348346) (lf 7231889380094826070054) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 96218878664843) (lf 9371873814539030609944) (lf 96218878664843) (lf 96218878664843)) (node (lf 99135754527527676485861384) (lf 1157532866709061658) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1810641) (lf 6051225688587089690638) (lf 1810641) (lf 1810641)) (node (lf 3350935) (lf 9076870034442821681194) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 319503) (lf 3408153) (lf 1044946171204288582) (lf 319503)) (node (lf 95119232770189) (lf 9371909845535072895004) (lf 95119232770189) (lf 95119232770189)) (node (lf 8634004080183119200394) (lf 91264163037217) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1876133) (lf 7453232281387094294542) (lf 1876133) (lf 1876133))) (node (node (lf 927837191354318991) (lf 3277139) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12550856885) (lf 9150485876150976970798) (lf 12550856885) (lf 12550856885)) (node (lf 14027448465) (lf 693631310173929480) (lf 14027448465) (lf 14027448465)) (node (lf 62129856700463) (lf 765693305211404308) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1270064576834273307) (lf 3383707) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1531963) (lf 9371909869724328706120) (lf 1531963) (lf 1531963)) (node (lf 16577650899) (lf 945847186716147720) (lf 16577650899) (lf 16577650899)) (node (lf 1684415537923154006) (lf 9076897047244492931098) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 125906229502117) (lf 1144030866671910996) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564857) (lf 141300800765960) (lf 1564857) (lf 1564857)) (node (lf 6241820701) (lf 8781388846397831544844) (lf 6241820701) (lf 6241820701)) (node (lf 68727732084797) (lf 1098969576328708134) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 11476885643) (lf 3408159) (lf 1126030756914511942) (lf 11476885643)) (node (lf 61026049810471) (lf 7822203205952626606120) (lf 61026049810471) (lf 61026049810471)) (node (lf 121509793849541) (lf 1157540564364312618) (lf 121509793849541) (lf 121509793849541)) (node (lf 136905372803241) (lf 8560172033800502018062) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7674638256168252850316) (lf 3162467) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685058213) (lf 9371846808334429126708) (lf 12685058213) (lf 12685058213)) (node (lf 133605361377491) (lf 78070023307272) (lf 133605361377491) (lf 133605361377491)) (node (lf 1144045712696787118) (lf 1107966880113016852) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 33537051025429) (lf 878294296783290396) (lf 33537051025429) (lf 33537051025429)) (node (lf 16845856939) (lf 9298122896727891165262) (lf 16845856939) (lf 16845856939)) (node (lf 16711885013) (lf 909834881834975240) (lf 16711885013) (lf 16711885013)) (node (lf 66528440393817) (lf 8781415881189735350308) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1384489) (lf 7379472327789397770256) (lf 1384489) (lf 1384489)) (node (lf 1459212463857270853) (lf 1157559254048997388) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8523604059) (lf 882782497476739084) (lf 8523604059) (lf 8523604059)) (node (lf 115457138711704186634747998) (lf 882798990151155754) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 95118293049483) (lf 3506477) (lf 95118293049483) (lf 95118293049483)) (node (lf 105015105872015) (lf 9371864816135868874792) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028197556295) (lf 1157562556342026308) (lf 61028197556295) (lf 61028197556295)) (node (lf 2056427) (lf 9002956941965119864846) (lf 2056427) (lf 2056427))) (node (node (lf 99516339626117) (lf 3441009) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515703) (lf 9371873831031705026614) (lf 1515703) (lf 1515703)) (node (lf 102762974726248130400632852) (lf 1044916484389896200) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007283) (lf 7231871359099246788634) (lf 2007283) (lf 2007283))) (node (node (lf 8117414157133615890572) (lf 918841537642201128) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12685058205) (lf 9371927891819419615318) (lf 12685058205) (lf 12685058205)) (node (lf 50033349713947) (lf 1071967769371164680) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445854497302812360888) (lf 1125990074983956516) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8560118009301034123428) (lf 9372080975723843518480) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5839069255) (lf 765700457271476244) (lf 5839069255) (lf 5839069255)) (node (lf 14966972575) (lf 8781596011980690964492) (lf 14966972575) (lf 14966972575)) (node (lf 1056895) (lf 8781559999676346351658) (lf 1056895) (lf 1056895)))) (node (node (node (lf 7527046286980976582788) (lf 3211591) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3288702993) (lf 9371729710346070769708) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092566125297806) (lf 1157552661676752978) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980517037) (lf 7231862348601457147924) (lf 16980517037) (lf 16980517037))) (node (node (lf 117659959279768) (lf 3449251) (lf 117659959279768) (lf 117659959279768)) (node (lf 8120639543) (lf 9372026955618059157562) (lf 8120639543) (lf 8120639543)) (node (lf 9003002018649834406084) (lf 1125984577425457160) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104933028053) (lf 7453367395972985421850) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 270353) (lf 1144021519950659638) (lf 270353) (lf 270353)) (node (lf 12819325087) (lf 141296639508488) (lf 12819325087) (lf 12819325087)) (node (lf 120410684874907) (lf 1126035154961088520) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067229403) (lf 8560054953404329705510) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 129204361715851) (lf 9372062965723380514840) (lf 129204361715851) (lf 129204361715851)) (node (lf 118761216090308) (lf 1157552657918656538) (lf 118761216090308) (lf 118761216090308)) (node (lf 2105553) (lf 7748326143371455447054) (lf 2105553) (lf 2105553)) (node (lf 3514795) (lf 945863679390826564) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 13020250244) (lf 3293453) (lf 1126007667170000964) (lf 13020250244)) (node (lf 1053944579064422538) (lf 9371720694350722990108) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1663051) (lf 1157518573728776228) (lf 1663051) (lf 1663051)) (node (lf 1876163) (lf 9224065669270903930894) (lf 1876163) (lf 1876163))) (node (node (lf 43433863553039) (lf 3244363) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879702701) (lf 8855364991469339918380) (lf 11879702701) (lf 11879702701)) (node (lf 7583965263) (lf 1157559260223012968) (lf 7583965263) (lf 7583965263)) (node (lf 1135039063198040268) (lf 9002749779680795328532) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 12416393365) (lf 3244411) (lf 12416393365) (lf 12416393365)) (node (lf 8120639513) (lf 7896134315027861192776) (lf 8120639513) (lf 8120639513)) (node (lf 9003002018649834291348) (lf 909817289648668680) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9298276040563618513108) (lf 9224254827052323602458) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1351717) (lf 1117002671837872200) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 141297579147272) (lf 12819226783) (lf 12819226783)) (node (lf 9224371956933029675162) (lf 7231790286609372577804) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140204578791643) (lf 882796791127900198) (lf 140204578791643) (lf 140204578791643)))) (node (node (node (lf 22541666230281) (lf 3244315) (lf 1044950569250865222) (lf 22541666230281)) (node (lf 11879686309) (lf 7600842271570151194654) (lf 11879686309) (lf 11879686309)) (node (lf 51132458688581) (lf 945847186716147745) (lf 51132458688581) (lf 51132458688581)) (node (lf 66528037642313) (lf 7231889366900686536718) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 44531361898509) (lf 3473749) (lf 44531361898509) (lf 44531361898509)) (node (lf 16241836212) (lf 8855364992568851546158) (lf 16241836212) (lf 16241836212)) (node (lf 14027399313) (lf 945832893064773640) (lf 14027399313) (lf 14027399313)) (node (lf 13503521126143666798638) (lf 9224137730163476873236) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 120407060603019) (lf 878294295977984016) (lf 120407060603019) (lf 120407060603019)) (node (lf 16845873339) (lf 9372081006510169096264) (lf 16845873339) (lf 16845873339)) (node (lf 8120901719) (lf 1125991174495322120) (lf 8120901719) (lf 8120901719)) (node (lf 140204444672183) (lf 747687702794911780) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1026919682631049348) (lf 1144046259834699888) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 2105533) (lf 1157506477490077708) (lf 2105533) (lf 2105533)) (node (lf 14832853197) (lf 7453232280287582666764) (lf 14832853197) (lf 14832853197)) (node (lf 139105067245789) (lf 8781559997477323096102) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 24740957921293) (lf 3309861) (lf 9002956974950468698186) (lf 24740957921293)) (node (lf 97318524510351) (lf 7896017203845363302440) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027432133) (lf 1157562554597195818) (lf 14027432133) (lf 14027432133)) (node (lf 1080992018976014504) (lf 945833992576876558) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 46731190542357) (lf 3342691) (lf 46731190542357) (lf 46731190542357)) (node (lf 16443154581) (lf 9371909858729212428340) (lf 16443154581) (lf 16443154581)) (node (lf 1089990970954113218) (lf 1098956382188716040) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16175194345) (lf 9224443974938138624020) (lf 16175194345) (lf 16175194345))) (node (node (lf 85837127663781805736230924) (lf 963877533110681628) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4094124061) (lf 9298239990318203011150) (lf 4094124061) (lf 4094124061)) (node (lf 9150562459341049888920) (lf 1107993268392067080) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 113643749955258445950812216) (lf 8560172045895129923620) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 57727649128485) (lf 9371765723749927010320) (lf 57727649128485) (lf 57727649128485)) (node (lf 112713432342661) (lf 1157516373229092878) (lf 112713432342661) (lf 112713432342661)) (node (lf 8523604047) (lf 909804095509413900) (lf 8523604047) (lf 8523604047)) (node (lf 140204578889919) (lf 9076680883258471776298) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 112709673787525) (lf 3408193) (lf 112709673787525) (lf 112709673787525)) (node (lf 8781505959783715651750) (lf 7896161319033439420456) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364644900102929465358) (lf 141302814277702) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943787) (lf 9076870019049658892302) (lf 16040943787) (lf 16040943787))) (node (node (lf 954848893111279748) (lf 3178869) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12819292327) (lf 9372080996614564446262) (lf 12819292327) (lf 12819292327)) (node (lf 121510330785989) (lf 738675003700232200) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056435) (lf 8781397861293667696666) (lf 2056435) (lf 2056435))) (node (node (lf 10551960982613844549646) (lf 918841537910636588) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1564735) (lf 9372026973210245202010) (lf 1564735) (lf 1564735)) (node (lf 138003542139091) (lf 1071972167417741320) (lf 138003542139091) (lf 138003542139091)) (node (lf 69827377979499) (lf 9002956954059747770404) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1400875) (lf 7895963151853741735960) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 945837291111456788) (lf 40136939708425) (lf 40136939708425)) (node (lf 729169) (lf 5682263785514463297550) (lf 729169) (lf 729169)) (node (lf 2105597) (lf 8781596028473365381162) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 11074183301) (lf 3457297) (lf 9076707919149887209540) (lf 11074183301)) (node (lf 24741897609229) (lf 7822320292945868685340) (lf 24741897609229) (lf 24741897609229)) (node (lf 1486246157188972619) (lf 1157536165915082788) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 133056612303042) (lf 7453223274187839537166) (lf 133056612303042) (lf 133056612303042))) (node (node (lf 113811198713999) (lf 3391821) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879686313) (lf 9372080991117006307372) (lf 11879686313) (lf 11879686313)) (node (lf 5436448785) (lf 1157560360137310318) (lf 5436448785) (lf 5436448785)) (node (lf 1135035764260307116) (lf 747678906701889556) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 1269787) (lf 3375485) (lf 1269787) (lf 1269787)) (node (lf 16711622839) (lf 7896161336625625464904) (lf 16711622839) (lf 16711622839)) (node (lf 65426781003847) (lf 1098968476816801800) (lf 65426781003847) (lf 65426781003847)) (node (lf 9298262528114529304756) (lf 1071941381092065306) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 160532187676709) (lf 1135019269370642508) (lf 160532187676709) (lf 160532187676709)) (node (lf 516153) (lf 91268122460168) (lf 516153) (lf 516153)) (node (lf 1810525) (lf 7748326142271943819276) (lf 1810525) (lf 1810525)) (node (lf 9372081034555501134042) (lf 8781532975879558823974) (lf 9372081034555501134042) (lf 9372081034555501134042)))) (node (node (node (lf 9597722763) (lf 3375389) (lf 1126015363751493702) (lf 9597722763)) (node (lf 11611185293) (lf 9371900839435329765406) (lf 11611185293) (lf 11611185293)) (node (lf 51132458639373) (lf 1157555957258895398) (lf 51132458639373) (lf 51132458639373)) (node (lf 1621361844068098120) (lf 8560054940210190172174) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 82209907429036952849072136) (lf 3375457) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 64324987297813) (lf 9371927869829187059758) (lf 64324987297813) (lf 64324987297813)) (node (lf 50033618231379) (lf 1125976880843948040) (lf 50033618231379) (lf 50033618231379)) (node (lf 132507191861423) (lf 9002893894868871446548) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 837756402579759242) (lf 954870333050617872) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12819325099) (lf 9371927886321861476428) (lf 12819325099) (lf 12819325099)) (node (lf 8120901705) (lf 945849385739436040) (lf 8120901705) (lf 8120901705)) (node (lf 1144050661371822294) (lf 8781397866791225835556) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 3691372583) (lf 7379400270195359711248) (lf 3691372583) (lf 3691372583)) (node (lf 2105505) (lf 882782501436162060) (lf 2105505) (lf 2105505)) (node (lf 16980353237) (lf 9002758782482003574796) (lf 16980353237) (lf 16980353237)) (node (lf 16980549821) (lf 8560235097389424853030) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1206988891270283277) (lf 3162411) (lf 9224444009022999085138) (lf 1206988891270283277)) (node (lf 131403519221903) (lf 8855274917277769089064) (lf 131403519221903) (lf 131403519221903)) (node (lf 121509793800333) (lf 945863679390810145) (lf 121509793800333) (lf 121509793800333)) (node (lf 8255299691) (lf 1107963581578133518) (lf 8255299691) (lf 8255299691))) (node (node (lf 1243039680132513813) (lf 3309929) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 134702859460773) (lf 9372080995515052818484) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327672045651) (lf 738671705165299720) (lf 64327672045651) (lf 64327672045651)) (node (lf 16175145169) (lf 738675005982015514) (lf 16175145169) (lf 16175145169))) (node (node (lf 103914386186381) (lf 927848736225869854) (lf 103914386186381) (lf 103914386186381)) (node (lf 8389107757) (lf 9371909876321398472788) (lf 8389107757) (lf 8389107757)) (node (lf 52232909905995) (lf 127550328717320) (lf 52232909905995) (lf 52232909905995)) (node (lf 136905775554777) (lf 9224254832549881741348) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 101716168335525) (lf 7822338300747308433424) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412670172896167502018) (lf 141296774201358) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14967070927) (lf 1098955282677547020) (lf 14967070927) (lf 14967070927)) (node (lf 140204310388927) (lf 1044928579018211370) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 112710479093893) (lf 3547567) (lf 112710479093893) (lf 112710479093893)) (node (lf 8781505959233624260750) (lf 9371909852132142661672) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131406606491851) (lf 141304022384710) (lf 131406606491851) (lf 131406606491851)) (node (lf 16980517099) (lf 9224480000436622770190) (lf 16980517099) (lf 16980517099))) (node (node (lf 12282224793) (lf 3211639) (lf 12282224793) (lf 12282224793)) (node (lf 16577388711) (lf 8043708259921224646714) (lf 16577388711) (lf 16577388711)) (node (lf 117112149942421) (lf 84667093172232) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727597867061) (lf 7748398207562563272730) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 122606218076303) (lf 1135014320024813612) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523341883) (lf 9372081028500401651824) (lf 8523341883) (lf 8523341883)) (node (lf 138003542139035) (lf 1071984262045827080) (lf 138003542139035) (lf 138003542139035)) (node (lf 69827243499579) (lf 9224443983734231646244) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1342130966965354539) (lf 7822320290746845429784) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 57730333745221) (lf 1157559254585868308) (lf 57730333745221) (lf 57730333745221)) (node (lf 1827025) (lf 8559955861018387841038) (lf 1827025) (lf 1827025)) (node (lf 3219847) (lf 8781695107665167712298) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 122889) (lf 3277077) (lf 9224444001326417690692) (lf 122889)) (node (lf 97318390292621) (lf 9371864809538799108124) (lf 97318390292621) (lf 97318390292621)) (node (lf 120410282221707) (lf 765703206922960934) (lf 120410282221707) (lf 120410282221707)) (node (lf 15638241445) (lf 6272640660667535507470) (lf 15638241445) (lf 15638241445))) (node (node (lf 783713206245908618) (lf 3162451) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16174686377) (lf 8043618181331607306286) (lf 16174686377) (lf 16174686377)) (node (lf 14027448525) (lf 1157562559697469558) (lf 14027448525) (lf 14027448525)) (node (lf 62129856929871) (lf 9002758786880050085908) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 50031738740763) (lf 3473789) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416524441) (lf 8043744296414825070664) (lf 12416524441) (lf 12416524441)) (node (lf 16577667287) (lf 882796790993436680) (lf 16577667287) (lf 16577667287)) (node (lf 69827109511223) (lf 9076707896060143026202) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 99517145063557) (lf 981901280086278228) (lf 99517145063557) (lf 99517145063557)) (node (lf 401441) (lf 4697890824) (lf 401441) (lf 401441)) (node (lf 6241869853) (lf 738667309400621068) (lf 6241869853) (lf 6241869853)) (node (lf 9372076526007534436538) (lf 945847186716409894) (lf 9372076526007534436538) (lf 9372076526007534436538)))) (node (node (node (lf 10403045515) (lf 3490077) (lf 1126027458379579462) (lf 10403045515)) (node (lf 61026184060971) (lf 7527046293573482151976) (lf 61026184060971) (lf 61026184060971)) (node (lf 12249052440094493409292) (lf 1157532867782803498) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 136904835899561) (lf 9224137726864941989902) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 114910844559503) (lf 3490145) (lf 114910844559503) (lf 114910844559503)) (node (lf 12416622757) (lf 9372062977818008420398) (lf 12416622757) (lf 12416622757)) (node (lf 185823505596499) (lf 747675606019325960) (lf 185823505596499) (lf 185823505596499)) (node (lf 1144046262788374702) (lf 1044916484390305812) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 981886983952621706) (lf 900827138058944536) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 138001528610987) (lf 8043744299713359953998) (lf 138001528610987) (lf 138001528610987)) (node (lf 16711885015) (lf 1107978974740693000) (lf 16711885015) (lf 16711885015)) (node (lf 1144050111280234678) (lf 765702101304426532) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 11678318759) (lf 7379454313390888255504) (lf 11678318759) (lf 11678318759)) (node (lf 1728707) (lf 1157536164304470028) (lf 1728707) (lf 1728707)) (node (lf 16980353181) (lf 7748398199865981878284) (lf 16980353181) (lf 16980353181)) (node (lf 2089087) (lf 8781695105466144456742) (lf 2089087) (lf 2089087)))) (node (node (node (lf 86321394720907) (lf 3309867) (lf 86321394720907) (lf 86321394720907)) (node (lf 105015105904783) (lf 8855337967672552390696) (lf 105015105904783) (lf 105015105904783)) (node (lf 1695823) (lf 1098986069003108385) (lf 1695823) (lf 1695823)) (node (lf 8255266859) (lf 8781559984283183562766) (lf 8255266859) (lf 8255266859))) (node (node (lf 99516071190661) (lf 3285391) (lf 99516071190661) (lf 99516071190661)) (node (lf 1396149973103861798) (lf 9371864823832450269238) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 48933972254741) (lf 81368558239752) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577896691) (lf 9076536759274302636058) (lf 16577896691) (lf 16577896691))) (node (node (lf 8117288054694580748428) (lf 878300894658461736) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12685107357) (lf 9372081013107238862932) (lf 12685107357) (lf 12685107357)) (node (lf 52232909840411) (lf 137447141326856) (lf 52232909840411) (lf 52232909840411)) (node (lf 136905641238745) (lf 1071946878650204196) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 128104984289445) (lf 9371900831738748370960) (lf 128104984289445) (lf 128104984289445)) (node (lf 8412670172895966150788) (lf 1157555955648282638) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17114587351) (lf 9076707888363561631756) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099197104318) (lf 1125993373518839850) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 7527046280383705464964) (lf 3260741) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719377) (lf 9372080988917983051816) (lf 3288719377) (lf 3288719377)) (node (lf 1071978771065200842) (lf 1157559258209747018) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 16175112397) (lf 9076491719979493965844) (lf 16175112397) (lf 16175112397))) (node (node (lf 12215107736) (lf 3375481) (lf 12215107736) (lf 12215107736)) (node (lf 16577454263) (lf 9150548933142830039098) (lf 16577454263) (lf 16577454263)) (node (lf 134705007206597) (lf 1071941381091704840) (lf 134705007206597) (lf 134705007206597)) (node (lf 1675405039931916340) (lf 9076563780872066908186) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 270367) (lf 954870335466537012) (lf 270367) (lf 270367)) (node (lf 8523341855) (lf 141302814277665) (lf 8523341855) (lf 8523341855)) (node (lf 138003676356811) (lf 1126030756914511880) (lf 138003676356811) (lf 138003676356811)) (node (lf 13946306040904549089338) (lf 765703200816054310) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 102815948431499) (lf 7896161310237346398232) (lf 102815948431499) (lf 102815948431499)) (node (lf 128107132035269) (lf 141297579507738) (lf 128107132035269) (lf 128107132035269)) (node (lf 2105565) (lf 6125012664882062114830) (lf 2105565) (lf 2105565)) (node (lf 3416479) (lf 9224443987032766529578) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 581647) (lf 3424537) (lf 1071967769371164742) (lf 581647)) (node (lf 11611234469) (lf 9371927859933582409756) (lf 11611234469) (lf 11611234469)) (node (lf 8634058123378647646346) (lf 91270270205990) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16443547845) (lf 8560036925811680657422) (lf 16443547845) (lf 16443547845))) (node (node (lf 927837191354310794) (lf 3293523) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 16308953269) (lf 9371846805035894243374) (lf 16308953269) (lf 16308953269)) (node (lf 14027432137) (lf 747674506507681800) (lf 14027432137) (lf 14027432137)) (node (lf 69826438324303) (lf 7453250299084138692628) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1270064576834289691) (lf 3408255) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 67624193450027) (lf 9150566955237920948296) (lf 67624193450027) (lf 67624193450027)) (node (lf 1108007568621101266) (lf 1044926379994693640) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1684415537923153974) (lf 9224470999834437779482) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 810742502202318980) (lf 981902379597906006) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1564849) (lf 141302814277640) (lf 1564849) (lf 1564849)) (node (lf 8389369933) (lf 9224110704167666089996) (lf 8389369933) (lf 8389369933)) (node (lf 114852675792889672658288700) (lf 1107976775717666854) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13624369291) (lf 3178789) (lf 1108019656671526982) (lf 13624369291)) (node (lf 61027123585067) (lf 8855220874082240544808) (lf 61027123585067) (lf 61027123585067)) (node (lf 13758980293) (lf 1157552658992398378) (lf 13758980293) (lf 13758980293)) (node (lf 132506789159081) (lf 8781532962685419290638) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 936845490254913678) (lf 3195235) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12685058197) (lf 9371864822732938641460) (lf 12685058197) (lf 12685058197)) (node (lf 8929206034056162730178) (lf 909805195020582920) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1974385) (lf 1125981278890934292) (lf 1974385) (lf 1974385))) (node (node (lf 51129237069845) (lf 878296495806578716) (lf 51129237069845) (lf 51129237069845)) (node (lf 16845856923) (lf 9371909873022863589454) (lf 16845856923) (lf 16845856923)) (node (lf 14564368537) (lf 945863679390810120) (lf 14564368537) (lf 14564368537)) (node (lf 66528440393785) (lf 9002776810074652622884) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 22542605918217) (lf 7527046280379342618640) (lf 22542605918217) (lf 22542605918217)) (node (lf 178125984563269) (lf 1157560353560641548) (lf 178125984563269) (lf 178125984563269)) (node (lf 6376087583) (lf 7453367388276404027404) (lf 6376087583) (lf 6376087583)) (node (lf 115457138711704186634616894) (lf 7453367404769078444074) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 112710479093899) (lf 3424565) (lf 112710479093899) (lf 112710479093899)) (node (lf 131404458746023) (lf 7896134297435675148328) (lf 131404458746023) (lf 131404458746023)) (node (lf 43435743043599) (lf 111055641034785) (lf 43435743043599) (lf 43435743043599)) (node (lf 1925323) (lf 9076743918260092289038) (lf 1925323) (lf 1925323))) (node (node (lf 117108525670533) (lf 3457393) (lf 117108525670533) (lf 117108525670533)) (node (lf 16577405111) (lf 9371900852629469298742) (lf 16577405111) (lf 16577405111)) (node (lf 102762974726248130400518164) (lf 1071938082556772360) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16846348531) (lf 747682205236772890) (lf 16846348531) (lf 16846348531))) (node (node (lf 1302559) (lf 954870334661230632) (lf 1302559) (lf 1302559)) (node (lf 16980091061) (lf 9372026971011221946454) (lf 16980091061) (lf 16980091061)) (node (lf 67626072694811) (lf 1098989367538040840) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445854497302812229816) (lf 7748542328248197529636) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1044931881915957412) (lf 7379400274593406222360) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 5839118407) (lf 1157518572655034388) (lf 5839118407) (lf 5839118407)) (node (lf 17114587295) (lf 9076743917160580661260) (lf 17114587295) (lf 17114587295)) (node (lf 1056893) (lf 9002920928561263624234) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1171471) (lf 3293511) (lf 1171471) (lf 1171471)) (node (lf 7583703085) (lf 9371765739143089799212) (lf 7583703085) (lf 7583703085)) (node (lf 1071978771065200782) (lf 1157555960211685458) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 16174915757) (lf 738671707447132180) (lf 16174915757) (lf 16174915757))) (node (node (lf 14362787998) (lf 3473785) (lf 14362787998) (lf 14362787998)) (node (lf 3825639465) (lf 9372062984415078187066) (lf 3825639465) (lf 3825639465)) (node (lf 8117540287063797563540) (lf 747687700647411720) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104933028021) (lf 7748515301152875118618) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1319071) (lf 981891933633462330) (lf 1319071) (lf 1319071)) (node (lf 17114325179) (lf 141296773742600) (lf 17114325179) (lf 17114325179)) (node (lf 138003407855771) (lf 6124958620587021942796) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067229371) (lf 8781415882289246978086) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 837765199746654346) (lf 9372080980121890029592) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 127557309112516) (lf 1157555956453589018) (lf 127557309112516) (lf 127557309112516)) (node (lf 9445732885817342951584) (lf 8559982882616152113166) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3547567) (lf 1044942872669372484) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p36894 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49e3f28149024e034489589ec824f1f9c3f28ae712fa0eb41d08007024a45a401e8037024e2b4457081bb0eda09ac64a86630f2544ae5de87e50bfa0ebc1d683ab074e003c5d180c122ce30544e380271496076c8958253188645ae119820f14fd45a661887e5075a0e8401e803718862f64132823b1525459e5ec87e50bfa0ebc1d68ba3017e028c4e351558dca45528b2c6e7067e0aaa8b1cc6f08ba3242849c6210dba424a8b0c037026d457e3f587e70cb61a1a8aec33f025d456e0b48130a2b341dc44d51578bfa17ec0068404a2ab1f9c3f2878f0afe1a828a9c037000d4546157818ea29f0824834514d8fd61f9c3308686a29718f43b151498fc2149c2dc85e8a273127c89c5147a236051a892c5f10fca44928a2c3a10be205d2092c125000d450e30a83d6923700c403b47bf8bd2246c3df51418bd21f0c48dc91b115d44fe0c0835706f20ec289ec617034944ee36c860ea2730f141fe51378062001a89ac53b0a0144be1d984990b9e44c489785ff082214ec1eb4bad975a2ec41d85133878a16b422a51318b4a169c1eb50698c0241a40f6512f893211e2896c4c109861b942c4512b8376076a894c3b307a9449e0c881e4a24b11e423f86650d6d448e37182a8a2431834003511f806201ca3ffc7ff117544763fc88faa23717a441889131161445e2c885b9222d44660c085b500e2056a88bc523095e17a426d88b1222b244c45148b78ffa22dc2f448938b3e084c21b885d90ba22e4449491b923a246a889c4110b0944467b5855d1ec5443e2a08760a21b047c885c89b104f23c44134c09981630241d851098c2a0f52152c3330dce0b9c15251078cba1a3a882c33305ce440e37382aaa20319043b150dba1b6216a87fc65d0d1543f6147835b032208ca87dc147056a20cc87cc8fd10bd43de36f860ea1eb19ac30750f38c22183a878c35b051e0ec2877c3c5080943b632e860e98331f2435b4c17982e30641d850d58592073c0d24bdf876643525eecbdd17be0ec2875c887113543a641590e7915a242a6dfc3b3076a36fa872c6670c1d438e1da866d084143863e28736a1bf19ac19e8206a1bb198c30750db91c220d23e1c7dd0f8543661cc88df11c221aa86ac4ef0989433e44d908391e2241a5a3c6e30c1d22a648e88a894a30b440d348bf917e1802527c7eb0fce1f945a6869b168d29363f587e914a229343138a4ea0bb1b84841487f915a21fa82dc7e90bf617dc375850709b22c4a581c4291605415e0af811e8feb1fd442c46a180421a8433187e70fca1b9c3c8833d063a1e3c2a481a90fd60eb41d086b50d6e115c11a826508e6318c61c8a6d8cb229ae207908f03e121363fa884c94d317f42f8857b08f128f60078006913b1fac3f286b4910f23c444346a18fce1f9432e86a10dce1e3a3f7c1f30d111a8632e87e70fca15243f790cf21aa18143c8833d0d422272429c85303161fc442148c389a242f244ecc7f18aa06a43f487e70bf617dc1d683ab0c32187430884fd191a304c0ee8c8509a207045358a69096a1bbc450818d10931fd442446a183520c743508c3d20ae1fce32990788d430c742fb85fb0c3213f430e81a907420eb413385490fca0eac30881dd113a310c61b905b09a21fcc53686a11479227632987f38c02230446187f10fe6214c44e905d096a310c2688c36a1af108c1e150d58bee17c43f7858521a70ed432e90d18dce183a867c5f70be21fbc2c2865d219b186c859c7eb0fce42ca865c7ed107e063a864c7eb0fce110434350c789a2431625a90c3878642de8428896904b1fac3f390b6902b04ec08e80cf104a240c40a50c18276047285fc0e3000d227e456889ea17742ec30050bd8c0212d485dc8c32173235c44e50b7843e1a22425c1b10c02212c48288bea16b004400350b3887e1a1a858c1c103191fbe32e87e70fca1b942bd8791067a1fba857cc8f08ba31b2856c0c917dd42ae00780eca15317ec2fb800f0026141a853c13b019d429600e8021179d428e4618600a143240c41f509f9206200a84ed067110d426e83581eea133108c53850978ca2194c61d50958e322d2a849c7e90fce0b14384508ba116103a848c60108ba2314846d06d081d1fbe18e83b70c1e1fbc846508f90ae41b6456888a94e3422c2064a45801a41fa3f7c1a907420eb413386190c36187430890830fde416c521c65320d91fbe1d583ad0352077453887ef18b6423c62c47ef87560eb40d481dd14e21fac3f387ef188a324c6448653047a417451f8a43109e189c37687ed10e20f023f7ca710fca423c6218653047a417452288510e2e1fbc42581b0a11f1cec6398c3f0ca241b2538c7eb0fd21f9453a8a710d362902846c3b70c1e15243f587e7188231d432c861d0c22304c64281c10c0222f446087ed0fe220fc443818b081a0824211868ca11741d4443508990fa2212843c40d0786220c842c90310e1420e3f487e50a3a1cba840c13b00a941fe0178006a0fb008461c487d920a21f283dc85303dd41e6300906903e141de4788852a0eb1fc4839c8c10c012a463f487e715222aa43778aaaa0e30084635506f98d631dc22e8c8ca0db4174835c60120d3214c833c8f111814196482884aa0c71fac3f282550d6d418611e905f8ca607c282ec23d03e1416e61f81c1180d416661f823d1909415e63f823d1855) (ReplayFast.packedGroup 6 0x1fac3f486130c851cfe3f487e70c3e1b74383473d8012001a297c035000d0ac601f8006824f1f943f48ae50fce2b9c4be87eb0fb617f42fd85f7074e0e8409382b10a5e181430d86110c321cc45bb8c89190e1cfc37686ef0e7a2b7c55d850701c6038406180db14160aac4f685a306a2271c082881d0fee20c4488814702861e84022810f0eca0d0c00381f70082115434649c78fca1f9c57387e915ca14bc30882b10c32321c3768adf0dde2aec30d85fb0bee141c06d89ed0c3a17f41d683ab22fd14be15881270fca1fa457287eb15c61f9c57387db0bf617dc344868715262b842f285e70a5614bc2988adf15aa27b41e284fd09fe1bac06a8a0b06a21e8c48887f722d6236c4e39177850a1b12570ca930fd61f9c09386870fca1fa45728ae70fb617ec2fb85f122ee030c8be86eb0dda1bbc56f8abb09fa036c070843f13da282c0bd85a306a246143fb88311222050c3d0810f0b0a2b842af91878ac231c28c2c7e50fd22b94183817b103a04028bed17701860ac43f287e915ca1fac57187e715ce1f6c2fe83af075a45f450581790b460d448bd87a3072a244448c87f70ffa236c41b86c5028e125402280c1138d45f68bb87eb0fce049c343868905621f943f48ae515c61f6c8be874b11f61fe446e916b138e460e14284950d8946061a587a2a2fb0c1c18189ed01a62aea8bbca930fd61f9c09386870d121f942fb83af074e45f48bb8a0b00e205728bbc2b10fca1fa457287e715ce1f6c2fd83af075645ec1839176a2fb1f943f48ae50fce2b9c2fd85f70dd61bb42808adea2f70d442d1874b0f4623e48bcc913122145de08689eca2e7036c086516b8bfa0ebc1d6806b018144ce376852b0b361d2c26e911511f142a685483c2a197180486588bca15321ec424818ea0e3211c56ec8ad10f12b468388c309527049c3f2897d14971ba430742b18fca1fac57187e915ca189c56a86291496189409387e715ce1f6c1d683ab15a21a243438a93078a2b7c376859b03ca061c0c88abb06960c0c15887a310be2b5e47e891495a31f943f58ae30fd22b943138ad50c4a17f42fd861b080919ce2fe867295271f943f48ae50fd62b8c3138ad510b717f431286738bf61012093c7e50fd22b943f58ae3075a0eac09386730c4a18a40f28a4a8ce7216c09386730c061fa430487e70cc219748bc87070dd61f9432f87eb0bf617dc549864315a213fc228869122ee2b5a568c4ed0bfa17ec1fe4a938756180c3f486090fce45e438387e50bfa17ec1d783ad152613b408681e5080a2e7c8be89ec952731cc64587e50bee17c42c18c7d0ab62b8242dc6030fd218243f386610cba19cc09391790e0e197c3f28ae50fd62b8c2fe85f70be20eb41d3823315ba1a4422a913309da2b542c1862715c2322c639855b18f9049e3f287e90c12197432f865b0cc22b943f38ae712fa0e9c1d08ad1024e1bac376917b15be42a4155834322ce216c64291531525216e3f287e715ce1fa457281270dda2b7c375917b15a2197c30187eb15c617f431486271496216c56a51678cbe180c3f587e90fce17f4322864310b706448998690824f049c339909310b5049e3399093024d2b4633986090c061f943f48ae50fce2b9c55d87090dde45ec09346738c061f943f48ae50fce2b9c3ed80c315a2061c00791671576069c377834b060619cc15a8ad710be167c3fc89150f45459e1618ad181861f943f48ae50fce2b9c3ed916b15a22aec377834b0606459c3398ad70b3e1e8c48a87f910be0aca8b3c7e50fd22b943f38ae722d62b4455d86ef0c06182438480090cc219343f58ae30d22459c2118451190e189c8b9516b8cbe198430486030fd61fa43f385fd0bee0eb41d382330d2211548b584fb0e0d45ae330918322d52b4632f865b0cc2182430187e512fa1fa43f3800915a21c1c8c18c8d20fe2a4a568c0090cba197c33087e70fca2b9c2fb85f1074e0e840708a0b23020d0c2c48ad115c204543b68c02a307030c32e86610c12180c3f287e915ca1f9c57385fd075e0eb41d583a707421bb43778adf1576036c07080e3055627b4505834302f60c1c29885a306a2043c0a188310fee2074082918115ba03040f289c7004e292a8c0c7e512fa44da8bfc40503ca45f656a802d149545ee42d80090c0608bc53fc2c3034d216e3048603008a1f943f48ae50fd62b8c3f38ae70fb617ec2fb9179030e08bc53f869104fe0d3c109845110b6141c3fd8adf122e1bb42cd87a2a2f30eac1d382d3054d45de3f287e715ce01144be9177141601740368006a2ef167c3ed83a7074205e41a887a312321ff441b8145021e45d61a182aaa2cf2b743f387eb0d12182432e9166a2e731648b8c3bf10e31804438916d920622f28b3c7e512fa0e9c1d082ab226e0d0a56ec7e50fd22b943f38ae70fd617f42fb83ad074e08cc34486910c12197c3218455078a1c1c56f86ed22d52a4e3f287eb15c617f42f883ad07421a4c135847d15261a7456e41278fca0e9c2fb83af02ba282c5de8bef027630043f2897d0bee0ebc1d583a7024e2fbc0ae8a0b22ce001c8b682d322d645be19d82a2a2db1f942fd83af075642a456f810d018e27b28b5cc43177a1f941d683a722d630528b3cbbd006e459a093c10f0fca1f9c5738b7b0fb6030c0938a0b22d3168c1a88143225720dc3fe89190f45)) (q (ReplayFast.packedGroup 6 0x17dc1d783a70bc602440ad911681231fa43f285fd0be202445b491a5146617245a5915308f14696095800681231fa43f285fd0be216ec2df8b4b146611e40488006a22f166c06187e90fca1f6c2fb85f1222e2da42c28589095a1d9426d87a115af2b5c45251178992030c3f487e50fb6445c2df8b63146603c407351a1890e12545a589db08ee11e404788a38cb61ada2a8c59b01861fa43f287db0bee17c445788b1116620043fb87f9107620c44518911103e137c26d87a10de612b43b28acd0b062da43b6855f0ab6154457f814317f2288c09080d3146627f40b1838f02012a363f487e5074e0d441a4834f14462bfc54681252231200e00883b30992186c1ea83b90b36030c3ed85fd0bf61bb429584df114622943fb87f911f224543d183930e96189420147ed91061fb44018054a33313248cc919f876646728ccd19f154201a43f285fd0bf60eb41d591a10c3a18441fd91990dda316464383bb0c52079452d51a38082001a8ccc5fd0bf60fec3f487e523322c945cacc4b18a60fac5ca51a195421f9c3f580690fd21f942fe85f10d0e457c32f847723421bb45a590632332312c62a845d189946862fe85f108ee1f942fd8c6b18b2323463b83bb08ba0ff4586519f954201a426487eb0fd21f942fe85fb134e2db4376919d18b20eec1fe8b20a33b186c8cdc01107ad450e0089142a3331fa43f285fd0bf60ee41dd83fb164923be48288eea32f1fb441f818aa32b1b74163919385da0a9a8c8c6210e11463e0189144a31b0be40ee43dd87ba0f0284ec71107e642724bec5fb0bfa0ff44be518b8fd21f9c36e82c70e112a861638aa0a31341c41e05185818227628bfc62d14e545f631081a4a2e718a452d50ad8fd21f9c06a80d30e1527c62fe85fb080a1fac3f487e513f627f485689f0a2cf00ac5cf4b658fd21f9c3f28b710e322d9287dc7eb0fce0eb41d3868d0c32453411950ad8c4e1c44629909d87ce319a83dc7eb0fd2192c3f28b6d13f629cc590862d005a2e7a831c7eb0fd217f42fd8c1587fa190a599c6ef21592cc63098644965f2ca41df4b2d87862ca6838818c960b009c5cf4aeb875a0eac0f247f18fe241ea572c7e90fce17ec2fb87090e161b6c27f4ae382f243ea55fc66720c52aee2fe8a93875e0eb40604a5d8f220d0435049f38c2e1fac3f481d10c89274643883c28d2322f4300419d8c02427420540698fd61f9c1d683a70d1a01a40ce8619229a424c119419d8d220ab403487e70fd61a3410487e50fd22ccc59a8b310bfa17ec1d683a715261bb40ce8233229a184430d8abb182242a4629419d8fca1fa459987e7166a1bb459680690d221fac3f3868d033a1a1c8b387e90fca2ccc598819114ba18a42fe85fb075e0eb41d580c1173e2744013917313e52a4e34880690fce1fac34687e50fd22ccc5988ae30322067452e86290c8a321a348c0690d221f9c3f5868d0fca26443f48b33166a2cc42fe83af075a2afc55086ef177a2b8c10f861d0d0e197432f8c95152603045d189d10146454c5ec4ae38fce1fac3468209075a0e9c1198c15229a184430d8c8718b2189c3148ae1877e2b56838818a95431fac3f487e70c321c243048686942f20c4489881c80d31fa43f28b330fce2cd403486ef15aa2afa034c7e70fd61a34111822f0fd21f945998b31075a0eac03481e514ba18a464386190d0e182432e865f0e12322c5708031152501a63f387eb0d1a088c02287e516621f6c2fe85f1075a0e8431286110d0e457c32e865f15c6285c03489d102fa0a1424a86c511c61ff440880ad00fe09ac23e8aa1010e2ca2571c7e50fce2cd43ed85f70be20e9c1d081790b460d443d189190ffa20dc0a2810f068616245758115165d2b863f387eb0d1a1fa43f28b33166a2cc43ed8305050618a45708069142e168c1a8917b0f46179c48b86c50ff6237a570c7e90fca2ccc3f58b310c520a0c18286910fb617ec1d783ab13a201d424a86c511ba1fe447d874b0a5614c459689f301c2043256ac7e70fd61a3411780450d221f944c887e916662cd41d583a70dd61bb41698b2d0186038406d8a1713e605e42d18351028e14c418388310fee20740828ad514ba009c4e88adf80b2001a56ac7e50fce2cd43f48b330dda2cb41d587eb0d1a08bc1d386eb05a6038450b83510b461f6c0bc80c3008a051c41b87fd12321e84111869113220eb40f286110d0e197c89b8a938eca1f943f38b350bee17c41d383a106861624575876d165d1a463f387eb0d1a1fa43f28b33166a1f6c2fd83af07560e9c549806d0012285c348810d15aa27cc55f8531060e45ec375800b05a51a463f487e516661fac59886250c4e455c582468d8d22180c3464ad58fd21f9459983030fce2cd437787db0bf60ebc1d58a9300da002450b810d22f614c44f94a938fd21f9459987e7166a1fac59887db0bf617dc1d783ab074e2a4c0cd8193001e2afc52e810d02ba1bbc181862913e6285c298917a95271fa43f28b330fce2cd43f58b310bfa17ec1d683a70466453430886190c362a4c55f86ef190e2aee313840516092a4e3f487e516661f9c59a87eb16621f6c2fe85fb07560e9c16980d701c603744f98b2d080a285c29883070dda2a4c582471197362e541f28b9e8e171c44302870a9527189c8bd4a0b8c22190a4f6c00b000d271e019800692fb) (q (ReplayFast.packedGroup 6 0x36c06a8831116a001c5668a23006e0d2c2d181430b0a17a42a98b68872f18ac8b340938c3600441d985fd0bf60e4c20183d3087e17c41cb847908ee196c04945e58fd61f9413086b681271fac3f286b70126001a1cbc7eb0fca0e5c243c65b0d690e5e04883930bfa17ec201861b00220ecc1ea83ad075e0f4c22880c10bca10fc3f587e90fce1f941d5839703ca078c3a28891164227340be8285090e1a7454f81b30e82117463586ef0e762af43608c6c8e831fac3f487e70fca31dc377873b157a31e4360c19111b21cc2243c7e50fd62c8424387db191a31a463a86c10dde1d0422d88df157a1fec07088b51422168c2f448918fd61f9431389d911220fac4358ba091231fac3f28c6b17361bbc0148acb01b627ea435c3eb08ba2e723a2cc6718e6117464245e58fd61f945868b4913a6189c5cf8c8700521bbc4fa80db15850e5e2fe85fb08061f944018c67173e31cc642845d161a299401589d28727186c3f587e90c86186c00883b300c21fac3f487e70fca17f42fd85f70be20e4c5aa913909de01a4343915f0cba197c23b858316962da42048c6318f631c463a855f08ca2fe48a98bd08727189403087eb0fca1f6c2fe85fb075e0eb45bd8ac9072e01a4228913901822d4c5a789d702fa125414286c511b6237446f87f70ff21fec488881f11f621ac2188ac507261d142f2830705fa27e407981268bcb030c3f287db020217923a2c7e50fb614c43a285e593f2034c07880f3143628bc093835106e20e621c9c7e50fb610c456285e50f460e4c1a8874b143614c444845e58fca1f6c2f285a30e96286c183889181a627e2218c6ef06062e1c2f2874a872f189430d83b9076602443f587e90fce17f42fb85f1075e0eb41d384230d1a450c343915f229a13bc32e865f08ee19142c18b9508621fdc46d83971122030411990fd13e6245c3778ad0922f1fac3f287db138a45dc56548918fce1fac211868d0b3e030c3f487e50fb617ec2f883ad07560114117843703b622443fd8835122e2e1c56f8a1d0a3e0be43984a1d958e038450e4adf86a2051a1cbc5fd0be211dc3f587e50fb60e5c5b98b7516f21b1422e8b48959301845bd86250c3600441dc83b30fd61fa43f385fd0bf617dc2f883af075a2d4489c84ef00d21a34343915f229a167c32e865f08ee19142c18b9508621fdc45888db15922b7c0604ac98a4e1fac3f287db159217042f4817d072e1b144ec4ac99686274c0be8b0488632e542cf87e50fb6223c4888b87159210dc2188045081243f45614b958fd61f94246848316912b263f587e516ce2b2424690fd008a10da5a8c5090766030c3f587e70fca1f6c2fe85f70be20ebc1d68b53233a10fc22880c113ae05f424a82850d8a236c46f87f70ff620c445a8b0516a2130c2c185850cba1e4408781291436168c1a8814296f7189430d87eb0fce1f943ed85fb0c121a1c34490b3227245ac5a989d702fa125414286c511be1fec45a8b95169e1b9c5bd4b958bf617c437486e30a3d2e1e377918096f71f942fb85f1160a2d443748582960b16548a44a33a13a2e52048c619231501863f487e70fca17f42fd85f10992466404880610dda0ff451986190e161c1c4be89a90dae1b6c388851f1006319c6298b9f191231f41f3850f163928ce2fd85fd07fa1fac3f283ad07562e8c62c8c6b07ce2c845198b0514b6178c0f24b058fd61fa40de86290c96321a519c7e51316003c30e8007058617f42fb83a701da069c0388b7b223126a63f587e90fce186438388d98c121a22401c7eb0fca200c313917e90071fac3f2917316411c461d683ab224d179e3148b04897b1fac3f48a0a80c3024403087e50fd227f42fe85fb075e0eb41fe8b25097a03044ed80290e22178e3089062897b1fa43f289a92332002425e805f000d12f626480e680c312f43f487e5135202448cc859b018617f42fb83af0bc6288c1a885e70de62b3406b800711b228cc401845500c2016c88f802f22892dee01f8454951b1fec40748d98fca1fa43f58b6d0fb617f42fd85f70be20ff459285290922200c22a8045005e451c23c85c91695200e3f487e50bf617f41fe8b25007e200c5fa8bf707ce2e1a2f3c7e90fca466404885e314460d4425e89a90b36132406187db0bfa17dc3d189190ffa20dc0a38143008a11542f380d7000e200e08787e90fca0ebc20b803b16d245140898a328bcf1fa43f387e50bfa17ec3858c5918d60ff45d183e71649178e3f487e5135217f42fb83af074e0344003805f08aa00fc0ad44bd8fd21f940bc817b144627f485680d316f61bcc5664091a3321fa43f285fd075e0eb42288803012205f406089da81231fa43f2880300220ecc264861b07aa466422880910bc2179c291852d16c627f425e810f0fca1fa43f58b6d0fb617f42fd83af075a03cc07880c10806049c51989db0c4a0dc42f144bd8fca200c3f480910a462d8c29689fd0bce178400883b30992186c1ea919908a210fc2fb85f1075e0e9c0ad8a2311b216142c484bd21d923663f487e516d21f943f487eb16da1f6c2fe85fb075e0eb407980f10182100c0938a3313b618941b881130bc70a14362816311b2154648e883a81231fa43f288030fd62db48cc843f00220ee41d9859b0fb617f42f88a8d0aa202448d085e8812346641d983b9002210fc4018a8d08a2) (ReplayFast.packedGroup 6 0xc1c02b8acb13f21f943f58273134e154c00340578fca1fac1d380570bee0ebc13989a700b20584003803102b2288401a86eb04ee28c402285bf05da049a0b0c05704e61f943f589a70d82001c3f287eb0bee0ebc1d3802f006200d40ac816114411b0602b82730fca1fac3f38b6f134e1fa45b685fb0bee0ebc1d386ed16a6141c0038a45006200d40ac86c1144120063f487e505de1b8c398405790c209cc3f287e90fd62db40b189fb060e14c40bd80450fce2dbc4d380c305862004003802f10d2041440e881f0fee1fe4418880d15be288402e805700be2a2c4ec806904fa123c05848698fd61f942fe83af075a0eac0f280bf14e6009c4ec486184e601643f287e90fd62db40b189fb060e269c1d583a70c4a27cc43082d30186001c018803511ee21a45a948f78fce1f943f58b6f0fd22db43ed85f70be21bb48998c0118ee12b42ae858516cd21a63f487eb00b21f944f9886107560e9c169880101862db40b189fb060e14c40bd80450fce2dbc07089f11441218637582c70c4a09cc3f287e90fd62db40b189fb060e14c43f38b6f134e1f6c2fb83af074e001c018815922f62882400c7e70fca1fac5b785a30b3628840708b5286931fa43f384ed0db61c1a139c7e50fd21fac5b6816313f6002c004800d06921bac18385310fb60eb41d589fd03ca18943a588fb0ff221a447b880110c2184c5728277146201640d48273024e0dc416b43498fce1f943f58b6f0fd22db42fd85f707560e9c4eb42778fd61f944d389cd000e00244e687e50fd6269c003800d0016058c4fd87e716de1fa45b685fb0bee0eac1d389d721260eb41d5800d13fa25f40f2427380b21f943f487eb16da058c4fd830702f61f9c5b787db053a06cc57e8ab506920dac1cc827704e627640328a8a93fb058c3f587e920f62cc48ab4213842631aa4fcca210b4603144f8cadf142e04024edc869073127361d7802f231d01663f587e5134e276c02c800680b71d942c38b6680b31fac3f387e5075e0eb41d08033005e00c44e68265228a2ad4518808313b2016c02c868c93b71f943f5816313f61f9c5b787e916da17ec2fb83ad07560e9c0058009001a076c83d91570c8a184c4ebc50705a62d4c5998aca939b1f9c3f287eb16de17dc2f883a7074200cc0178031006a2f1c35083430b122f6c4e2cafd122f1db45b348d98fd61f942fe91250d7522460bd8105016221ae40f88fd101920be5a980e115951ff62b08b668ff7185c3214163808a179c3f587e50fce2dbc4d387db000e058c2a980c3144205e42d1835115be20dc3fe89190f461d063f387e50fd62dbc3f48b6d0dda1bbc5a980db1595058e2f380450fd61f944d385f70be20ebc1d683ab074e0e840038033005e00c401a8553228a288451886c10b7e049c0798b5f0b8a058c089811116ce2bf42c486a10f1a0bb41328bc7182e2ad435b8241185d058e3f387e50fd62dbc1a885a302f21f6c1d383a1028a20bc41b88010ffa20ec48c81630f3e0db43b2834315f916fe3f387e50fd62dbc1a885a302f21f6c2fb85f106e21d040a2882f106e20043fe883b1232058c3cf85bf0eca16245b3474186e21f943f487eb16da0bf43f38b6f06a2168c3ed85f70be2044c5b385890eca1a843cf82d7121e247443041618fce1f943f58b6f06a2168c1d7914514621fa45b687db0bee17c46008bd9022605845b385890eca1a843cf8c31121e0bb4400812710c20bf416b46c18fca1fac1d7914514621f9c5b789a70fd22db42fd85f70be21bac37686ef16a62b2c28086e90d8203fc26382ed053a162457e86a102222fc2360c7e50fd60ebc8a28a310bfa17c425c8b6708f2044c5a48bc517f2117c5fb45e78bf60ebc1d580090219154e3f387eb00be01743464417a2360512209c7eb0fca17f42fb83af075a0e9c22a8417007600fc2098b67017a056c8a28b4913b22884518808502262f121f4c9011172208a13cc2790d890e4e1c980d507ca416461640d5984630e411e8c6881271fac3f485fd0bf6024c1fe8a0b01a90e4e61b8c55047a306a109cba307ce316206ac5fb0bfa024c1fe809100c21fac3f487e5075e0eb4519898b16422c9458a80d5190e1bbc55e80db01c627c41098a5b0bce2734060907f017d084e0498a330bf617f41fe87e50fd22c9404880d5190e1bbc55e87eb0fce0eb41d581e50e221874109868881ab17dc04980910bf61f942fe83fd14661fa4592898b0fd61f9c1d683ab10060794007861d01aa084c343868922d61c4411789cd157a11543778bbd01462f6413fc03b000d084e3f280610bf617f404983fd162a1fa459280910be2196c32f8477161a084c55e86ef20dd084e0c387e50fd62c8406187e70bfa17dc070819114221a3454181790b460d4422a827f008a084c86d8ade81ab1fa43f28b2517461bbc1618abc81271fac3f487e50bfa17ec2f883af075a0eac1d980110c360e4c20183d307aa10fc22884ef0182024c5b68b2513b60e5c53a81e301aa0fa45cd85531742196c2f284790d69154e3f487e50bfa17c4349886b08ee2d2a1f4c7e90fca17dc2f883eb176a319463180a3179e001c01b858517ee15745b440d5875a1fa43f287eb16da17f42fd8403164a0ebc06089db050a05f424880c30fb617dc2f88c67173e31f45dc86c507d2028c01488db11be2f544fe87f70ff6)))) (q (q (ReplayFast.packedGroup 6 0x1f943f5805b14420e9c02b85f7075e05740b1815b134e0eb407082d1000e00f411989a882c71fa43f380dd01be1c2a053c7e50fd617f41d683af00ae03044ec81f70bee0e9c02d8a2102b605742fd8ba301462f6401b816313f600a459080a700220ff2053c7e50fd60ebc02b85f7074e016c510815b006e029a0b1c0570fca1fac02d8a21074e17dc1d7815d134e058a071c7e50fd617f41d683af00ae03044ec81f70bee0e9c02d8a2102b605744d38aa117462ef40518bd901c600dc539802713f6058e068800681c70e9c02b85f7075e1f943f5805b1442057455081f7177a038c0b18b2083ef0e9c02b85f7075e1f943f5805b144205743f38b6f0fd22db437686ef105d058e3f287eb0bfa0eb41d78057018227642fb83a700b628840ad815d134e2e8c01480a313f62f64068915281c71f943f585fd075a0ebc02b80c113b201a41d385f700b628840ae8aa102b61f9c5b789a70fd22db42fd80f115961bbc5d18bbd01462f6401b80070022003c20280e3046503c638890fd01c718e48a640a7934e001a052c3a7075a08cc034c7eb0fce1a3202dc7e70fca1fac5b783510b4605e402b89a70fd22db43ed83ad07560e9c02d87f7106224440528b870f461e8456586eb0dda0b4c5a980c301c6050c0878069151608cc00387650fce1f943f58b6f0bee17c402081f701e101a63f387e50fd62dbc2d1817900b61fdc41883ab014a1f6c3f48b6d12222e1c56583a706a21e8c37582d301862b7c3768b5301c601a402b89a70bfa0ebc1d68209008e276405e8007014e0f2c209406980d2029402d87f7122220c43f387e50fd62dbc1a885a302f2015c4d387e916da1f6c2fe83af075a0eac1d390fb0d1a2e1c3d1823315961bb41698b530186038c56f804913b202ac05e40f195fa162448b40ab8072001a054c62307a9029e3f387e50fd62dbc1a885a30fb617dc2f883a7074200e401b803b0d121e8432e858906862712052c05b0fee20c43f387e50fd62dbc2d1817900ae1fa45b685fd075e0eb406089d901522d4c07886eb0dde2b2c0538adf008e2a2c0c880a5164241ec06d80aa814b015c3f287eb0bfa0eb41d780c113b21f9c5b785a302f2016c3fb883101e21bac0538adf009201a40548b530bf6029487740a78fd61f940548b530bfa0eb41d780570182276444788310fce2dbc2d185fb0bee030c053850707720f140348049091e10da078c7eb0fca016c3fb89110fce2dbc1a885a30fb61e8a053c7e50fd60ebc1d585fb018604344fd80c5159617f41d6805701822764590907b014e06440238a8a81571f943f585fd075a0ebc02b80c113b217ec1d5810d170200a44fd40a98fca1fac48887e716de0d442d187e916da1f6c37687a2814f1f943f585fd075a0ebc02b80c113b21f9c5b783510b4605e42fd83ab028e2df40618029021a27ea052c9f30fca1fac2fe83ad075e015c06089d900b61fdc44788310fce2dbc1a885a302f217dc2f880a507720f140348049091e05145d58433021e1a842038bc10b121ff2052c6170fca1fac2fe83ad075e015c06089d900b61fdc48888310fce2dbc1a885a30fd22db43ed8645014a011c5458191170e2b2a052c1790bf617dc0a380c32126141a02dc7e70fca1fac5b7835102f2015c3f48b6d0fb617f42fd85f7075e0eb440e88f900b62b2c05289fb0a620c1c08181010186031c0608b5313b2009c0148a73164202a40c381911516011c0558405014e141a055c27d07720f14034848f112502a63ed83ad07560e9c16981e5014f1bac312874a814b015c3f287eb0bfa0ebc1d691850fca1fa43f58b6d01e22d7c29388b1107a1f9c5b785a302f2015c3ed80a5071e0bf409380ef146217142f481670156029c5be40a591f21f943f5805b15961fa45b680f116be149c05488670fce2dbc1a881790fb60e6405287410e8e1c6409380ef14620db414e8afc81531fac3f285fb075e0eac1ca828104fa29cc545810d0fca1fa43f58b6d0fb61d04054874a81e31f943f5805b159623e443387e716de0d440bc80570fd22db43ed85fd075e0eb407880f31462049c17e8371073202943a080db01822d4c4ec852b050209f43a58a73151602a63128710814b17ec1d783ab0219016e433883d103a1f9c3f287eb16de0d440bc80570fd22db43ed85fd075e0eb4181805913f6016c2f0852716be03c40798a31024e0dc41cc816700fe02f44ec80a50151058627d8162814b1fac3f28391014a059c0788a3081531f943f587e916da016c2938b5f0bc2207402c89fb0606219c41e87e716de0d440bc80570fb603c40798a31024e0dc41cc816701522df202dc7e50fd61fa45b6881d00b227ec2fd83af0756016c061810c80b71f943f487eb16da0c0c3f38b6f0dde1f6c47c874b103a01644fd88b10bf60ebc1d5810d00b605820b1c413000d016e31287e50fd21fac5b683030fce2dbc37782ad06a2168c0bc813900ae269c3ed85fd0bee17c41d783ad075603044ec804900d2058c5908803092607942f48187001e42ac00382b50826217c27787f9106624540a1879f021e156402d41638bfa17ec2028011078a03b20b0c6250fca1fa43f58b6d06061f9c5b786ef06a2168c02b83ad07562b8c0c38b7d03ca072c5394059860605e429880c50201015e3f387e50fd62dbc3f48b6d008a058c4fd817b0a62) (ReplayFast.packedGroup 6 0x2dc42fe85fb075a0eac060810d170227744ff8027005201240238a77164e2cd4547913921fa0e320fec0590fce1f943f48b71075e17f42fd85f7075a0eac1d3800d002600440ae80c105a6043451289dd159e27fc0628bef17021bc40148b5707922c9a02fc0d30c2a017a069c1fd0fce1f944d58273071e034c1c8c013000d0e3e0fe87e70fca26ac85a42738fce1f943f48b7100ae17f42fd827283fb1f9c3f287e916e2015c2fe85fb03fa09ce3138403164d07f63f387e50bee021401783a7075e00dc0ad8a25007200041d68bb9187e09cc1c784ef01da0b0c608823303f90e3e042803b18e600dc5fe87e70fca17dc2f88c7d0b0a172217ec61b07a9084e129820683fb083c547411395aa0f02088c23308aa1a32080c009138d03c602c87e70fca0ebc2fd85f707560e9c169810d071e141c56789ff17de03245ab40d380b2321c60887e70fca0eac1d38404814b1984048c61d104902163f387e5075e17f42fd85f7075a0eac1d380bf13ba02141098091021a05744ff8a250222031c2ab8b570c460e4489c840313e6457c078409184261f943f385fd075a0ebc05f89dd0fd61fa41fa83970c2a0244052864281230fd41d683a10fca1f9c2fe83af017e27742f8847f012209ac10983970c2a044c4d587eb000e07d40fe8688814b1fac3f287e70bfa0eb41d780bf13ba0fd41cb82130c2a1fa421986450c4a030c1dc808500ae1254142817d16e21f6c2fd85f10d26236455f86c30366237c57388e105fa029447f8821114e44e45ab852b0e921d2c3898b650de2147c56784ad0202136c4ff859d01a62892219c2130fca1f9c2fe83ad075e02fc4ee83970c2a1fac3f483ab03b619121fac1130fca1f9c2fe83ad075e02fc4ee89ab0fd617ec2f883a10722100c4f980f111b2099433386b5234611e21c8c0850fca1f9c2fe83ad075e02fc4ee87e916e2015c593862707222f545cf80a317710e46109862300bd084e3f287e70bfa0eb41d780bf13ba05063f587e90bf60ff40a08b270ff628ca089c7e50fce17f41d683af017e27740898011001e05062f18396822702143f287e70bfa0eb41d780bf13ba17ec2fb83ab074e04340ae89ff144a154c009855702232e9c5c080a3178502163f387e513560ebc2f883a1010a28d40ba89cd226e1cf410940858fce1f944d58391001214bc1c880c30fce1f942198a25008a015c2fe83ad075e02fc4ee8495050a1fac2fb85f108f22d34042814117a2043c089811116d62c042c48bcf08ba1e3435a8bd687231f9c3f28433144a01142fe83ad075e02fc4ee87e916e2015c2fd85f1075604344ff82130aa60ee41fa8b270806185431c802714ee17845e18be5010602141c88ab9169a2fac23c86b1219118e63f287e70bfa0eb41d780bf13ba10cc51285530bf6015c3f48b71008a0eac08689ff07720fd459384030c2a084c3f58b810bc219121fac531092a0a140be8627005202c41fa881310de22022a9c7e50fce0ebc1d585fb021a27fc02c85fd0bee0ff42838b2716ae00a40638b80842701643f387e50bfa17ec006800b07fa0e3c1098b2688671f9c3f289ab0aa6001c037806d08662a3a2f0c0c300b21f9c3f283ab074e289406380c516ae2b3c1e282d3032201f22abc0590fce1f941d785f707560e9c061815d05a628940628ace88671f9c3f582090d1910165f482d3055e2b3a1c8c7e70fca17f42f8869308ca11fc5a640f18bfa17c41d683a101e10e3e02c87e70fca1fa45b885fb0bee0eac1d382d30a0e0e3656786f116ad03c623f826d01231f9c3f28b4d00ae2ae434e8090815b2e6c0518bb481231f9c3f28b4d0fd62ae435d808717ad01a614284950159017e3f4840480b317f42fd85e107fa1f9c3f287e916e20ebc1d580910bf604344ff8531060e1bac1c686250fb61d2c48088b9104605ec08185e111f623f445988f91226223c2fe85f7075a0e9c1dc83490c72017c1e28b35071e05740608a2513ba01640138acf14ee03c4034438f80ae12343f387e513561f6c1d785f70be20e9c022913702b228942d085e90866101c2c28b6b0a9e155c5fd405f8fce1f944d585e10c721f6c375838d0c4a0ebc1d580910bf604344ff87e916e20e3c30c85f7074e2d5c1eb80c7144a057402f83908c730f2439f45e18fd20e3430c84058fd6190a1c6c7e50fce17f42fd838d080a28cc593438d8fca1f9c048838d164e015c3f387e50fd22dc431389ab075e17f42fd83ad075604345cf89ff005227740608a45017d17262ae8b6a871b17f42fd840282cb035c003414182fa02142e480ad1012203c48e88e1107620d40b2838d028117163f387e50b7f26ac003439780ae1f9c3f285fd0bf60eb41d581e5080629dc1cb8b268a4f1884528441382f20d44209448f8c121c22209c5a322562b7a1f4c0310e790e560bc91688723187c3f487e70dba1c1c1e680068693187c1a4438f82f60c1c298810107d21d2a1b8c919117220da1b6c6d70c1d0c1636e860e860705a413642b58c3e183a13bc6190c1d09ce5dc8bfd02762fa208bc117180507de3f387e500b5058e30c868882c318a418290d90d89038e19081ee814f029c4d9804d1385029e024804b140d016e32e879280af07dc02b805b014e2ef202dc0e300ae1f943f5805b14420e9c2fb83af02ba1f9c4d387e902c609cc0b0870a84e7)) (q (ReplayFast.packedGroup 6 0x1cec64686dd0c321e844fec3b50c1d267e3b287e90fce1f942fb85f116c22d8c3b5876915ee2d644c9c33b0b0d1e864118c7f0eca17dc2f8858318ea1e8448c855b17ae267c4c2c2530c1e0a840dd43038fce1f9418186030c0a26140108a5d18dd26163f483030c0a1f9401089fd18ce208c63483030c0606a42fe85fb075a0eac63687b90122186c0ee83fb10052406327865518e91bb641188128d8b1bb43a586c486070c0c3a4c7e90fca27fa362c7e70fca1d22181c66106060edc52543038cc20c0a0aec03d075e17dc1d683a707420cec1548137026a05a4003826d01ba07fc036815c860706a42fe85fb142e0ecc1fd8005076a208c2fb85f1075a0e844be85830d8a0cec09b8303040d1b162fb85f1076a160c3f286c518d231b463787b912022692362c5f70be20ed42c185fd08ee17ec28f86c5120226144c983d9133d285e30788230fd21f942fb85f112fa1b7450b8a1b0bf617c428f81a910460eb41d0803d040e09b4510c169025e03e42f38006943b05a48b04a1b8c1e208c3f487e50bee17c44be833b0dba285e2c3802118d231b46338c6f17ee319463587b90e76157c5b44a11878e0ff2505c3ad0756076a503c6170c2a1fac3f485fd0bf60eb41d581db07fa192a4ffc6e313fb0bc439849b38fd61fa42fe85fb0c96191430a83fc90472afc3f287eb0cce1adc12d8823003a26ca4bec7e70fca1b9c4be471b987230fc1f28c36824f1fa43f2871b212a049a38dc7150e362b6a4fdc7e90fce2c8c3b48b1e90231cec390462b8fd62044315862d0c522c22315c7eb0fd22d143158b0a93f31f9c3f2857b0f1d23ce46b88f29213235c48449f18fd61fa43f387e515da2ce459f8b3b167a297c314876b19151c5e38b8b3e922f245c64749cd8ffa273464848598fd22162408c7eb0fd220424eec9c3188922063f4888114992476637891d192d27164e28c3293b3319c644850f18f9275e6118465185d24561d383a10d420d0a42fc9a7122a31a242cc85910be29043138a3a939b1f9c3f285f70be22cfc59e88fb0ed6161c19d8aec938b308c2878c2a938730f42878c389367007c61149a788c61194631497d867a1e4248ec50f190524662f885fd00fe11fc6488c6918ea245c22f88fa922f31a42878c7e922b117c63a49118ca24242487c60122da20fa486c2ad0e112406480918717f524062af855b17f11c663f487e50f721c645b448ff8a9212da2a9c7eb0fca154a47dc7e70fca2cf459f8769166d23e63f387e5163a2c5c3b48b1a8f431f9c3f287a10e962bec3b48af891ef23c446948e38aba2cda46fc64f0f72157c41b48d98c9e1ee441b48d18f721dda463c33b0b1122e62b0908a914f19542b0840e8f431f9c3f287a115e920de3bb9075120d179e2f383af0bee0e9c41b48938abe20ba42cc7eb0fd22162440c62915d11ff63f587e50ffa2a8a434c20f03dd1c5e56c87171675219e17680fe901f08d483c48038fd21f9402b8803101e18ac59248618eee433c25b485f8c5218ac54e4859956228fc3168a9a907b05a407f483b8fd21f9402b8b630c5229ba41bc0d102b920ce42c877710ca2432418c50f105f42ec25b48258042319a411d0a5178d20864098c68903f19643f387e5155a2aac3b5876914d5204e0108c2e90232984531862714a5203e3f487e5100629d2406c7b90d5120263f587e915522a9c3138a988ffb2cfc34d8b388ff705a404f47f984121a223fbc90511a11e865ad876b16b91e4e18e90788f1b231c300474b8ede1db402c47498dda2d0c3b58b408e8f41f460b4741864241e239fd14f0d111bb63f387e515de2bcc3b48af08d8b008461a45c994f61a6453c4117847641a2045c3ad00fe0e8413584070bee17c41d383430b12045c0458a9515de0904358408b880e17dc2f88589075e01fc8a284630d6228a40458a96822f101c2fb85f10b120ebc03f91450fce1f9431c824108c617245568aab154a1dac08b46c388460672360c3e5077d1a76351869d00ad1ac65ff8561192118e65ff83211921178602b869d155d17263f587e5145a28ac34d8a268b8b0b0c85545bf8ac21ee45a1459b8ac2155e32a8a708aa72a64586869b161115462e887d88a57175c28f44db85d20aac1be80f6880312a414c80be87ff0ffc2fc8400892b127c2d385fe88671c142d787b4880b06040ae43f587620adc11943d58dc6131a1cbc3510f410e3e2a8890e871b186c1e943478c360f5a142c5350baa12642ff42738cb61af20a1c3bb091610da08ac179068e04540a141fd8d0a46720a3c00f227905060bc834d008e051a078c7df0b361bcc3d140858db60edc27884c480bf00d420d405980be1f943f38059010a00bc2df405980b2002c00480f081a7321411e8c2c80bf1f943f385fd075a0ebc06089dd02820166042807f0fce1f9402b87db075e17f42fd85f7075a0eac1d380d30c4a07f42e2802f006e056c51281790182277414284952306238c45c8811015e01a40248b3500be016408689ff0052031c593913916ad017e3f287e70bee02140fe85c5006e0e9c1d7802f02b628942fe83ad0fd21fac06980390182277402b817900fe1f6c312918311c622e44088069008e2a3c0248b350c2a17ec02f8645227243f40764059810a07f42e2802f174e01645f787e70fca17dc01b83a7075e056c51280390fd2) (q (ReplayFast.packedGroup 6 0x16fe0b480988903152450e447b83da06ac0c543c9806e1fea1d7c50f0ab6103c87584b684df180483388d284d3090c1208f76824f12042f7847a815b09a41cf826e80c3049c82e806081230edc2fd85f70be20eac1d3850705a6131446382a880c3049c1db8061012219ac37290f28123018441187eb0fce1f941d785fd0be20eb4048847f07922f3c6348c6f18da1ee43089063017e198434390b308a2217c05689d2879302444f8415d8c9e2032048ca1b024e0edc03088230fca17f42f883ad074202446348c6f18da308c3dc86e90c22183c33683c908ee2f3c136885f04862ab2048c15d0cda02420aec7e900c21fac04886030c8a182441185f70be20eb41d083c904da05742c4803d06760aa40ff81911415057604883c9024e18242fe88230be211dc1db87e502ba00846198c35185e30945f88bc713ae16fa1e4c1270fd201843f586030c8a18241db85f70be20eb41d580390792162419d82a9000e065c0ed43c980721fa403087eb0c06190c3048127076e17f42fd84c5000e0f241fe430380362e82093c7170e92208c03085fd0be20c0c09383b5008219b450d847f0bcd049e181812718de208c6348c6d0f7231943f285fd0bee17c423b8c630b0625f42ad8bcf1686094c2f04303904617f42fb85f1075a0e8418183b5008219b434f847f04da1bb234fc3030cda01041da85fb0be2147c03087eb0fd217dc00388bd0b0e20fc20f4303824e308c4118c6f18d231b43dc85fb0be2147c632864f0fca17f42fb847718c6160c2ad8b5d16861c6434e8303037a212a181c9b300c1049e3a4869f060619b409388230d3e0c0c33688c1144a17ec2f8851f0bfa11dc1d683a104da21e43fe469f8bfa208c2f883030cda11dc3f480610fd6180c321860b0c121f942fd80390d3e1cbc39880f50132001c1fe800d15751a7e01c85fd104617c4181866d08ee0184301860b0d3e094c831809b148a2aea34fc3030cda1a7a181c7490605024603089b3075a0eac04881da8607018418185f10bfa208c41d847f024e0ed402085e7883a1fac3f485fd0bf6184421f8c14824f17c42fe882308fe17ec28f88c10bce289464b82ed024d23062fb85f10b0617ec28f8c8f12322f5a181c83b10460e841d6826d0be217f423f85f706060ed402086ed8842264c10343039076208c1d083ad04da17c42fe847f0bf6147c1818c91123a28943fe430386061bb241dca1b107521e601089c4907720ec2fd85f10a3e21e445ec3b500720cec510487990760ed401c80610fd61fa42fb85f10b0e107c003883f907e281c321483f8bfa17ec508483b94361a7e2fb85f10b06208c376830311c60cec50e43038be217f44118477004220ea0cccc790a1e31c2030c7170cc206641818c231002066443c8bcf0be217f4411847f18d231bc3278061076e319c2fd8c6d0f720244606869f10be010420e8421087e15241fd88030c0206f446088bd11e2240c483883f0eee062c18e820904091a7e63387e90fca17f42fd8b4b14561cec34f83fa90f30c0c0cc8c2304a606dc0de8039040608244118c6918de193c0488c0d0f43243c0c5469f869231aa34bc69f0d2e015a030c19918ca208c6348303184617f42f88717100231bc636864f0f72198402c8601118a22b443c87a108fe2f3c4be83b500821074211843f18960f0c269806117c925f66378c650fca17dc2f88c630b06217c2ad8b428f4306641818a1b1845084e01c821283331d240cc42a180362e420ccc7a10cda0ed415083030e2e30d44be86e90c1e0bb40cc82aa92fb0c0c1508717186a208c64885fd0be2286c23f8bdb08ca25f24f8c01b003e2dfa0ccc3ad075606ec0dc81f90332001a4e6c01f17b525f62fd85f10a3e1fac3f48c97191624740938b3b0ffa2ce431481b314bd238e2fe85f108ee31ec8b188e28f430c0c15087a10e2e285c1508717192e25f418187a10bfa208c2f884770bf6147c5118a25123a2734471812703660cec4f848e38be217dc2c285fb0a3e31ec641891d11c6300a511c5fb0be2147c2fe882308ee00e412990df18f624748b189cc92fb0a84411871719211e8661a87178cd625f2093c1270fd21f9438b42a18f42288c514866d00820a841db83ad07561ba430782ed000e06e40ccc19903c928ae3f487e500ae2d2c3138b0c945319b418185fd0bf60eb41d58c2d18661ee404881dd100643341fd488b8eee439c4454a2386060a843d085fd104617c423b8a230eca285e3748a16944f19841118204944b217c22e8bd094471fa43f285fd0bf630b46198c250f72117402b8b4b0e76189c6188b0d06920fea3d0c823060630bc3d08a1b85da267a50bc9ff0dd20edc1d785fb0bee17c41d583a10676162426282ed133e06ec153817503f242fc08680f6907717dc2f887650b0617ec28f89c5184a117447d47a1803e2f5a150c6610bf617c428f83af07561e8441d85e7076a010415082ed01f60a9c0b2810c93ff0bb415542a18f4220ec2f380410eca0a8410282ed03721c4415142a18082208c2fe85f70be20cec150858721c611fc4cfc2530375179e2fd85f10a3e1d941d785f70b060bb40dd80ff01f6094c8a2803d067604d415585e7224120ee2fd85f10a3e0c0c1d683ab185a30cc4e287b9133e20ec39d81dd212630c23d0c5fb0be2147c1818823185e32146478917133e) (ReplayFast.packedGroup 6 0x70c61740658be217f4034847f0cbe01843f587e70bf6108c343861d0c360fec0328aeb036e12346028c111826301c11e8858891b12345cf81c1172112360df81cb185901a63f587e51145019603087eb0fce108c34683ad074e0ed4203803b0cbe1a1c30e823315d601a4032800680d301142fd85fd07f601fc51987eb0fce295c52c89b7091a167c0348435111e202a5e1c65f08392ef635987d697570c3c3b04ba786ae056a5d1c5a50b112e563738b56970f004c1e94b81815a09ac14481b896ff0e1c0ba4b7b862e04325bccbcb179a17fa51bc6e50afe13124f5cf9d0036348a318c73b0c6126fe4df89eb004e28da5bac09f16e7026414580c096e3006469d4b6f803233b25b6c0f716d714e40864b679dbe006c6744b6580422c2a5b1cd8b005e37da5b0c01919312d7e264854909892d760e881b896b7006c6624b59803235425abc2c305512d5628484c909852d4e2bf8ac696a300846de4b4f876e44da5a6c0191aa52d2600c8ca896870d6c14383b0968300848154b3f8cc6097c60c4b3d8e7618d259dc5490ff52cde36c87050f292cd626886f88deb1cec37a4b3389a23a5a522c6e7057a2912598c01b1a412c9e00d8d1696430cfc50e4b1f8d7e18ca58ec20903dd2c6e00c8d4c962f117c2054b0d87ce33d253fc20914fd2c2e00c8cee961307440db4b058622078a580c2c5054d2bf616481a495f704e402a4af9802e346257bc00b20fd2a2e545888c95eb29cc7934af388461032578c01f19692abe00d8aae95df08d40f8407d80fa000403c4aed8f2a1e441c2855095d30c3c3af4ae7803634223f8c7f110852b9616a871e95c7152426284c907852b7e00f8e0895b713ac2624ad986321d7a56ac0211ff92b467cb8acf803634722b9c5670ae617fa566c1cb193d2b2e00683d2959313b42614ac78dca131a562c0b300e52af60ea8ab985c206e255ac01b1a05053e0a7812e955f005c7064aad900e0152555c33f11a52aa62078aa7a1d612d2552c01b1a192a8e331891c954309340e9c1d3036d2a7678184d51ce12a6626a84b2944315745104a97a1d6103a54ac55d21792a3e26484b495171fd40f64a838042354253dc24103d929e600d8c9e94ef11741f04a758dce2982539c0191a09225644a88ae94df3c9c00d8cfe94d7108c26483d694cb14dc3af4a63802e345a530c3b30c2a183a52fc7210e3a1f741b988b70f79293652680a894bb06f40dc4a5b87e633ba529c73b0ded23a6474860094a300dc527c169012d293626484b2948b0c9c1544a3b865a28ea520c2cb039e45f2471c62311c528fe11a906894770ce41d84a358a8a03aa518c2cd034d28be2db8365080928b61268a29839a06da227c44f07ad289e16388f0944b072c0c54a23a0e641dc0f682350d2242840db81bd0315288620790eb1189285e01b81690792026412580c0942307bc463c18f063a231a505c89f108d281e13081b693e306ec0dc8235037a214a4eec2350375214e42981ec8f4f1b643d3879493af134c46b49d385da06ea4e2c31d13871b9c4ff49b385da45924c9c18b03da06f44bec235036d248e018800d0766001a48ec3b30db20ad248cc73b122722fc4778720916f22dc49149078c460f5a482c31d03e1240e16288f091fb188c00983d691e31b9c19f82a891d3227c25948e7a1762312471c013034d2386844840a91af430c25948d38062052409a48cb8dce0aa2464c55d081d231e15682a8918b157425b48c1851602fa141c4fb0c3e20ea0b0c28302c10fd61ad83f48117079c04542fd87660bf21c9c061072522f61db912c915b030c82d44318fc210c238dc0610e351f8e03089dc872f01844e141fd876607f20a1c599028509e63ef839681ab018406a40938fc609e202cc09300b121be3f4914a90cb0c4487847c18fd244020a2c17902891ef63ee87c082fb1f743de40b182fa02c2082c17b0209040e0bd81028f3f1f7c3cf47a38fbe1e8a41cc86f107120b6432882c9037219440d482b915a20aa40cc8ad1031201e4568806912b238444a48a591fa2292431c8fd10c522ae48988aa911f244c44748bb91ae23a2414c8d71051205e46b8816900b23c440248b5920a232a459c90311cd22c648188c88c03231430045e9917617a2457c8b50bd121e645985e890db22c42f4484b915e17a241fc3b3148902be0be80ae82cf05dc0b345518fca1542219c7e708650f563f4910e871b0edc1ea40a9802602a21a5c3b30719017e1da805e81e30d2c078434787660d1a293c00f0a4d01a60be8068822b165c08a483b8766466a411c3b322611ffe1d991088ffb003c86a41818d3a293a060c185018102ee0c280ba817f061405f4159830205621e9c3b307a502f60c280bc82af06040ab4155830205520adc18102b510761da841c8dab1fac36a43d187660f421ebc3b307ad130e1db84c289830edc26044bf876e12fa3fdc65908190f3e1d983ce898b0edc26244c7876e131a20cc3b5083110861da8420821b060c086441b876a106a20fc3b5083d1f6632f90b28ec71fa43b147d78fca1f623b0c7e90ec11d7e3f4875e8ebb1fa43ae475b8fd21d6a0bac17f02e91f563f287d68fa71f943ea47d18fca1f4a3dac7e50fa11c663f387b48ddb00cc5134401830a100234fc04121c5179e0308c3887330e642f487ff10d917861cc886f10d9))))) (q (q (q (ReplayFast.packedGroup 6 0x23743028791063a07c446d48dd8cbe1fac3f383ad074e1a1c34484450e2e08ca46dc717186d2206327860090bf197c1da8a4a906720cc0f8482192122152401c8030dba197c30c89fc9007197c3f587e500c2310c4018c8d0d6a11cc5ec801f18d5207e02b87eb0fce1f94346868703e618143c841f780ae1fac3f387e50f1e07dc30287ee90070e4c62c819318d6321c1f2865300ae08d43f587e720e6200c83b823e9027034c3464809920a1e423edc4d111d11c5633082230066080a388c03d00d11bbe214819c8d3b1fac3f39077110e103c3fd869d047d1b1630e860e847f08fc0f6419b83360aa211fc209047d1ac61f4811080c700dc0978063012d1a86264869b90e20f02246c48d0e4518e684688568c57108c26488fc8c4f156c25b45c98ab620ba2a9c60120da1e343fa87eb0fce067420784230e962c74346448f8e3e123647990a2886f19444808c7a846f00f41a08206811731f42688c8680d30cec10340658ca2067202cc8bf116a18d202bc05900d231a4409806900ca016463a806118821fac02b86110bfa17c423b87e70bee0eb41d383a113e6304c045885f17ae08dc5dd8abb0466083c04d8689006e197435886390b120d0c540423780b201a4032808b10be2f5c02b8611107e418a045c06900b2015c4f98c130c22418c0328c750fd21fac32281bd0bfa17c423b80610fce0eb41d3823704661144006868707ae20fc32e808a846f018462086590fd61f9c346842308a2102c5dd8883041e465a02cc05700ca17f403485f108ee01841d683a7091a01644f98233046e10dc2f38c0d041e2ed221bc2a100362df41078b888543006c5c9405980b2035601082a080b301a402b86110fd61fa4322843700ca178c2a986510bfa17c423b80d500b2123a2a9c45d0923308c00c8b9a891f179c06a881f18dd123621b87eb00ae18442fe80690be2019423b87e720c61144006868707ae197441f848d0bce2f3c63789a70482207a246c5fd0be211dc030845d0117248c2f883a707422e8c1a186c5188e022c5ed443780ca318c00d8b9c846f1fac3f285c881a708240f6405780ca17f403485f108ee015c0698c74830308f483440d398c631cc2fe85fb173a100c1f5855280af01a402b848f0bfa17c4032847701a6000411b8bd710be0602218c20f144508de11b80d2847f108c346423780d2015c01b8061190a31a42fe85fb075a0eac2018ba107d608dc4e981e2846f321462087eb036e30bc24686a1122a295c31c888083032f5c6428c690bfa17ec1d68403174202fc1a583eb08a227240518bba81a701a402b8c85091e0ecc2fe85f100ca11dc2fd83ad0756034c5eb885f000e004c20181e50c55034e247861b0bfa17ec069800d08a2100c1e940d38bfa01a42f8806508ee2a4c04d405780ca17f403485f108ee17ec02b84030aa5024e447843680b317f403485f100ca11dc30d80610fd61f9c32e8a7d0d0e1a2448e8c4308a243f454840578ca2123c30d80650bfa01a42f8847700c20f8c313845d00ae202461f881f14fa322a02bc62708ba123c2fe80690be2019423b806103021c5461f80d3036e016402b86ef104101660308c3f046e08fc5bb81810fd21f943ed85fb0756124434d80931696239446d88dd22f244742188ac300b21c440868a8913ea0d3c18385e09043322c02b87b91002322238ac5fd00d217c403284770302189c22e83e30ca2123c41083eb14561a6c3778ba50ed2422a377c7e90fd62d1430d83b300c21f9c2fd85f10cba1a1c344891d0c1e114437286df21fa147c5608b390dde1c54649462787c6123c30d83b30bfa01a42f8806508ee1fac3f48c670c4e202451580d50d362d1452c865d123a183c63586df0e7631b252ccc6f0f72200463646278bce19443f587e70d3a29643138057156629f4637876b20f129f63f587e70cba1cfa52cc69d0fd61fa43f28ab10d322ada247c48f0bf617f41fd80690be2019423b8a330aa526de30e8686904b31bc62e83e51915123e032806100d2310462a8c7518d232141f2848f182626dc3f587e7084610a4346822f1775123e0348c5518d20f940308c4100ca31d432c81870222296453e8c8d104a243c3f587e90fce062c0c68209055a123c3444a7d90e21fac3f385f70be20efc1e0842309921364268868717d631fc304860b0cba13141f4858894b319643038619191a21c41e084d917d6002400f907f17ad26de32c917082231fac3f385fd0bee0eb41d38110904b07040de81b7185d172641285c914f9228e1d683ab074e0e846088c0907ca303242cc3ad07560e9c1d08bb9176a0f945d648258d3a1fac3f28a870d362a22181c65f006a111420e4065832601941c980690605208642c869d0c550c0e2fd85fd07f628cc18185538fd61f942a9869d15361a6454f480b80c241cc300907715ba07b461b871b077d064e1c985e280cb0e4c03281930c3a2baa3d0c20f0f410c0e1818c6883270ed41d380610fd61f9c32f8689075a1a1c22282330be217f4034847f00760e4c0328193000d200e32991708fb3319c00d8b9e8727186c3ec406580d206dc405882100ca20942fd85fd07f61fac42c880307261a6c52b480b836e01a44108065104a17ec2fe83fb03562162032c061036e01941d683ab074e0e8460d8c17185a308c329859f87ca45c2246cba1190a) (ReplayFast.packedGroup 6 0x41dc45a88ef03da18d43178209037a1a34211819d08ae029464884110d322b92052c7eb0fca121a048c0d30222325c39d86eb19060edc1cb86250116198405286e90c1e186c0488673020231743f485fd0bee2f0422a8b0282230e5c08883930e2e30f21c9c65d00ae08d43f387e50cb229f4839860520ee2022088c65d072e015c11a87e70fca0edc37291550d2e1e443c7831d0a920e4c0888c310d62310c40f8abf084632343288a7082231f943f3865d0dca1e4418e8057046a1cec38b86b10cba1b941db87e50fce0e9c1d0878f0c1e186c088854922aa1fac1d683ab182e1cfc62086b50bca29a239fc6250116015c3f487e5075a0e84349909704d641cc45f802f110e22d4003840f0c5e455c34c8b2487270e5c02b82351866183c30d8c5b0d62311455f83930ca2323a358c65920f11a5e1db8276872f022c1cb8c4d01a631ec32e8c7900ae08d43f587e70fca17dc2f8869718e20edc37287910f1e1b1418e857f181e183c30c8c770e761ac456e83bf0782108c264868d103e22f41048c3b0a1207a4428884f11de4284390818f05aa0ab415346b18e76022c467863503962e7234bc08b0cba1f9c3f285f70be212b437386958f221e3c19f858483ef197404585fd0bee17c440f81f708aa16141a086ec872f034c045817d18f506b6373879082fb0ecc32e861b21a1034e0be81ad072e034c18e865720d617ee57780568aa7196c30740d38cae186c0458057046a1fac3f380d3032631e439d85530f7231d432d873e878b2a2c20540d38cae022c02b82350f1a064c3fa8c7701a61fac3f3868d078a26a22a9c5530bee022c3b285f10bf6160c32b88bf11de1c7c37482d50555154e045819318f10e5e42d817c835b01840be8625011630ec62281ad1886154c1cb8c408c5309bc0ae45fb8fd21f945b4874b15fd0e5e3b285fd0bf617dc2f883fb0bce11dc1a4845d0b06147c1cb88fa8aa718648af84230fca196c3f586b508ae022c61d8655033906b60458c3b0caa015c3f587e50bfa17c40d687b91882196c35a855304c211e22a9c3ad07560e9c1d08746835b1cec1d683ab074e0e8485188bf11e622d438f863505aa06f40dc81ad182d10461d683a10372099a1c9c7eb0fce180456e83bf084610a43468223177d044604587eb0fce17f42fb8455136e04421b9c61b0fd61f9c1d683a70d1a2e1c1a5800d04650b668a9826a83d71984362417d80c205f430d83b301161d943f487e50bee17c416c81eb188a1cec59287b913f631042c1865b149507ae0be82d90c36022c02b82350fd61fa43f387e50cae064c3c68c790fea1cec5918b250f721dac63a81eb0cb61fe216cc08b0eca17ec2fb85f105b2064c63b83490b06147c0cc88f88327195c300878d20da1fd40c941998332318a16cc0610eca17ec2fb85f118860d242c1851f0fc623e20bec08b00c205f416c8c3b186e310c32a86190fd21f9c36e86a10e0d0b6632b808b00ae08d434886010f1a421483687f50326313463b80d30fd61f9c34689a9084613241de41938cae015c11a87eb0fce07b40f882090e962bcc346417d80c2022c3f587e502fa31e462286550aa6115c24390ae82fb022c3b28057046a1fa43f387e50bee17c439d8b23164a1ee43b3876b13f61e342c485830fea1ba40f887e9130e018404583ad07560e9c1d08c37188222b432d8bdd0d8a1ac2045c7e90fce1f942fe85fb0726200c030819307f6200404587651016209432b8c3f188a1cec59187671649022e40084110bf617f41c9819307f6200c375865f0bee17c442c817d1916237427e851f13b2022c587417d8cbe0e4c40181930822200442c889d10161a5c030817d11ba240423989cc82fb2164405880100ae197c03088db035217ec2fe839303260fec40186eb0fd61fa43f285f70be213f428f88a3161e2c545898b110b861cec3a186950c5205f452a89210366218c569837305b1228e40083931006197c0c9841110b22274405869700c2134461e865318fe11cc00f8bd2913b17ec2fe83fb0dd61fa42fb8c6f18ce31b446e873b09fa228c632485983260e4c51946978bf617f41fd889d0d2e1c6c3298c8507ca31a234bc89d00c21bac2fd85f70be2240446e84fd0a3e1a5c63f891710b11a5e2f885fb0a3e194c34b87e3160d240662386531921200602b865f00c2200446d48258e36195c41248db8fd61f941d683a104ce099423986b491471344589485989a22c3a405c3930326197c02b82350fd61f9c42c861d0d0e1a2421182091015216620883930326015c11a87eb0fce236c3468423088a24043489085077e2164451820f1015240638d917091b70184150c05711b60a842f348db841228fa208c39300c2015c11a87eb0fce0eb41d38c3712021044346820904660c0c8348061186e312c2fe85fb0bee17c43298c5508e6007c5bc44119202241430283931816064c0308c370cbe015c11a87e70fca108c2228bb1041e245462e878f0822236c44e865318a924560308c370cae202a482c0610cbe1fac3f383ad074e1a1c34484450465240640183930326314c0308c37189617ec2fe83fb0cbe0ed402b82350fd61fa43f385f10c3a1b14343868908460824405865718ba237436f8c510a3e316c287873b14662c62472c73b0e39237637289f891b70e4c32f8057046a1f9c3f2878d0fea)) (q (ReplayFast.packedGroup 6 0x296005821d014a295c54381a6953f0d4c1d84a9b8ab62aa2549c03d04092a462ad84b4950f0d4c5434a8b8cce080a544c66d047e080c1bd8a8785120ec2540c5b5080929f62d8840494d3069c18881a28ce719cc5294a5987e60efa52bc21d0016029418881a6949b20b44464a4b894a1b5251fc261037528ee2d685fe91d71874330821b074a0e6c1008205000200e40d381a304da0d7c0e888ea9467010420e447d892e11f2515c7310e6e14dc3b14a238bb61f5250bc5db1779280e18b80f693fb173c2ea84c693f700e41298667136f26dc10949f98a1e28824fac57b158d27ce10383550405276612a8202892b14d424a49cd8cc2183a46ac8f311a92726110832b040926be2d38454877b06dc4d7820680f3088c3768079077a0d5c094800902b126f6020866d03d226de0db89af84060de44d4c30b130d269e1038987040508fe336823e930f0a3c1aa83b092430c2c1d8491d8ac21dda48bc4d9078119260e88648878b12d440d88a083071294201417f82fe060c1e24185830a05fc1298096922b1ba4261490f80260d7c33d8433120d2416344868b06be16cc38c49018036008468d48fb91f2126c36a8477024e0a642ee809691f3126c357828d0da923ae34788dd8d12236e25086d4917b09540dd48ad8a66228e2ea85fe913b15ec20f48918dce0a9a1d5c0c101760a2c1d54865807619a420f485b8a6e1d8242cc51d0dc2130a3e0c3190f81213e21f8bc2906b151418d810c904b2094024804d13792096501804b135d207e14c80c08e6b151429c8734902714d42a180fa9017002407248098a8a1d8a401c617034120062bd86e509891fe612a87148fd7114456547e98066080c1bd82048fcf1b1c3f283890d691f9636386b88fc7169c2d684c48fb301ec03a8291017d1efe308865b08a61ef6363868a8f271974879405780ae2d0a2b9c0570ae51d9e02b8a3a892b015c24a428580ae0a121fac05707e91d2e02b912e8e93015c432474780ae44fa2ffc0570bfd0ec602b83b08e8b143c1f047438daa0a3439fc21904051c6e22b841c8e2f0ed400346b18cda183a137c26f0d511a761e1869795ba23aa34ac6f9096a19ce44f88ea8bfb282c25a45fb96520f022fbc0bf00e517c626a90bc8bcf172c1bb87be8bcb0ddc3de45e38dca43d22dfc66b0682081225eca8d1069124600981a2886f0c840f84417806e16fa11bc66b046d104601e8136878b0bb407b43bd806601da1d6c90f03190eae01c8202874f157425a43a189a20f021cbc031029201ea1c9c009029203b21b9c03b013d0d363dc886085b300fc2be841e854342141e1423f808208120f4c041040d06b601a844108390666014889083272b741e04111916a22fa06ac50f11d1034e3c989c2814b087400581a2812300441e9408b82f20d34026841680cb1ee438e406191661a4202bc061011601943f387e5014a31ec32e81ad063a022c03280a518f619743f587e701a6181430686e50d0e1a2406a820900ca022c6388c3b01220f8c02b82350bfa17dc1d683a703d2044442b84550466227c52640d58e920194045819881a7019404580a518f6197406983b30c36183a069c0650116034c63980d50121029604580651876195c02b82350fd61f9c83990771026022c0328c3b0cae41cc83b8057046a1fac3f385fd0bee0eb41d082a1014a0c740f6811108aa2edc30d820f0d12303c304865b00260aac13381b30345044604580d300ca31cc048845101ab31341f98b9c814b022c03285fb18750196069809100ca186c519406580ae08d403285e70cb2029453e8c6e814b01940c985e680cb035408880a501a6024404580650e8a11741f58ba080cb08fc06a8111014a0184069809107c61c6c1b9842300ca3102088c08b0bfa17c423b84790cb6179206ac06100ae08d43f587e7075a0eac1d383a104ce196c052915f0d12115c211820902221d1a069c09107c612f2048c7eb0fce0eb41d380d30c36024403082d90d121a1c228823313e603542484349855e063216cc7e90c121fac069861b0122191402b83ad00c20e8432d82670366022c2fe85f108ee09ac32e80610bfa0e9c1d0883f142e45d2048c0910fb107de107915081a7024406985e3187e022c639823f0116115c052874481a7022c3f587e70bfa17dc33080d30c221a24343822308a9034e0488c5303ee0efc84280d30d2107de0458c730fd61f9c21184290d1a088c5dc40d3811631cc33086510caa32146458abf03ee455461640918e92022c3f387e50bee17c404884ad01a6197416c86d90d290b660698717072e0244069839305b21944620805706922f2400b8b9286930eb41d583a7074209843a342d99886197402b87eb0fce0eb41d383a106921a243438423077a0ecc22882330026067453884570aba029416c8bf2877b310c61b84d110e20ef21a4c61b186e134434d41118cb20f12069c111014a115c069839700ae08fc6238abf04b630d400e8bda847f015c11a87eb0fce19643c6819d0fea08fa088c0d302220184623411181a602441cb8057075a0e840f3826b0116324421b85f7095a17c42c182350f1a41cc3fa869d03e2157418e8a1d1805024606987e90fce04446418091192a18641a486db18ba1c1c34b84c90c9a1a6a048c0d30222325c1cb8057046a1fac3f3873b0122311c32c9073117e) (q (ReplayFast.packedGroup 6 0x1bda645c423191538262ae840c94bb29740c64c8785de0a9a557caaf196931d60108c8c98bb317463a803509b200646434c5d806a181c71184d918b937c60108e509bdb0c848304de9863a310a64bc0211c89316e2a48c5a992b16942d6841e992731fc6468e1a992300646604c8f8cb2103a646c0191979322e2a48c0a991300240754c878c0e1cf46584c858a2a130a641c3e5167931fe0108c7898fb0cf46214c7b839632da63cc01b196d31de2bd889d115a108263ac019198d31ce2a481e08a0b0cec15445038a0a17cc2814c71954e1032422c18d0de218d237cc8450df131be2ad90bc98db195432c8e3698d70cf4376484591762112634c0211c11319e1f2869a98cb156c32a90bc98c70c7411a820698bb1cf46f44c5ba1ae107a62ccded09b2397262ac5ed0b0d314e20e8421084615248624c5189a2134c6f84c418af612f2470d0bd13a220ce2a48423083d14b632888e0818f14b406345e782ee179a045c5a101151f8632b883282c31f840b049a98c3a31020fdc621135107ce0fd81f2951301045444079806601e2052c37b01492ace1d98ab2877b0ef40dd4907920e1072618c49718612b2636d8ac88a630c2c2984b9b887e2e6a626c66321ed0eae5ed83aa937b26f40dd4c4b848a28a21cac7df0729303e3308c0e984b1bfc6124bd98cbe2f62623c61f002213ec89441e18dd2131a0efc1e10752077a58ec01f16392ed61fc8bb4872f00241cb47e58cb61f924fdc9fb147d1f9e32d87e6939319ac4e4489d8cd222720c2c0390309192630b86488dbf1b7c8704411867610425abc6e916ad102e32c840a84f3168c13c486f863221ba61cc66d1871306630e8c18820b0dfc08247038a7a1c0a5ebc03917ad0c1e2ed830696ef18745bb4bc387162f0a3e0c5410f81202618d8808903f12a440f47eb8c361faa2dfc03d0b7d07a633681e896f7150c5bd4c458dd20aaa5c3c623170d310e37482a88d630ed43584b018dba2c02620c661043e06840d38001187f080c59182a6987b0fcc1e04c3b834600041024c398082107a61bc6c70c8930d631082cf034130ce5be82a6986317d42fc849907a60f4430f85008b1b0c8c5dd458b8b1a17ac2c5424d849a06ea617c2f9037530b637182f1054d30ae36e870c984b0d7c18a87190be61d8a611c5a90e31306e1ac877f0e313066005822f034520767248e6308ba395226fc289070206cc13241058f1217443ea40c7818e041426f91151039305e363847e982b19d430747a38b461e8a609c6e50c1d3046436888f08692f4e32d8bd2981f087c1004c0d88fe1062605c035083d302610790ca942f1e5402d86df142d060632981808c53193c3144c078dc214742634c058cb61b1c35b4c038dc643ca600c65b21e52e962398ba497ff19bc3074bfd8dba27fa5fdc65f0c1d1c8e3dc8722897b197c01a8445083d02c625e80b097f3156c53845e58b961792396c6e305561cb41c64bf78a1e2a62470c45d22520f5c1f1842311c229da3d3c5a70f4d2fd65fa8e8709a63d2a5fac4d109aa39f25f9c32505512fc619182a897df083c0c54beb8626036c5f4c53f02192f9612981b697bb16ac0ad4a338cda28ca381c3150e061d8a5edc291018113de27984f70bfd2f6621f841e97af199c12d820697ab0be451f4bd38dae09da5e8c363050e08ca5e7c41f092e10825e6c65d0db21e943ca4bcb874a0e7c09683429243126c36a490f845e18745bb84510d16243c3474069867600f400782c305460aa4304860500d208140d282870702086c4904bc9899203b25e3c00122b52f1619d823e9787177c3e94bc18ca618025dfc6dd0e1d2ef630484c69777095c12383b0889f00342274bb98e0e0c543874bb785520c2415549a986f2069c4d4917c915b125c37287e30dca2b1c45684c4976b13843ff4bb189a612d25d6c4e50a2a13025d2c665084102a61d980a89743083c853818f102e21125cfc6550ab62e7625a90cf0ee92e6e42785cf083d26e64dc802913c92e4e162917c869b193c1a64b91853a03da5c4c6dd054d2df6188830903712de6302860906b60d7c34740cd89b22bfa011c81915ba033401183c095ff0fcc39d83c115fe18d25bbc00b045e069a5b4c2c3028d2d2e2af84b6968b00dc0b48a1d168704bc59cc5ab08092ca607f80f70a72147c374886b854e0d4c1554531861218740d24307876a1aac24d847682070c1c298810310d602ba591c30b051206cc0f14b1d803a2be258cc6e9163a0aac1be81750a362c6258ec6e9070603d40ba8b198ba6131a58ac55f09692c4e3048b11837606e415382ab06f60a2418882c1076108ae116822707610896112822b07612c3e2598b07a16e0f02581c3850bae1cb43eb443386be10ca57fcadd119d07f60fe870a95e71994239841c95df0bcc0dd4aeb8b9e11fa572c1b907020c2402b4ad38c46069254fc49d018107d618681b883e707d412281f3153d2b2e10282070436085412883b083eb074430b8001034607d45844a9f83a2080c1028b5d100609441848a9e8fd308743f44ac3843e187434547e9840608143f480a4958319b41c4837f03d12afe336838106f207a255dc5db156f0e143e94ab3850a175405485330bfd241e0098623120e107c5c3853b0b9e169424c85fe892b173424a4ab188520efa554c21f0c3a1a3a543c5d916fd) (ReplayFast.packedGroup 6 0x94c0c282e317c9493e10f8526a49b087c11f49b7830a26da925c4a50a6a0ff2572c61715c9075633581d48fd300cc3f45249807208124dbc039136d48760018ae497cb2f94129921d134d491e020821f040a1a2c3448443183549161da827ea487143c53bc65108ba1804474887f14ee0eec0ce51078f4a441a861c4572185490600f923f80363322321c6c70c8530263298c08a47b1964329901ea477006c69b51b38cd246ca91cc0171a5546ce36c91b2a46f006c680523580363442919c31d042548c63288a2093f706144fd522f8ca24522916c3e52457143c587442188421e0c35a41d5830a094c1098be504060cdc0ea898691431e64915487b914221ec419c4d1106548ae104868ea2bf19a48af51198cd24462914cf570ca23d42913cf9b0ca23e52634c2ad18d1275e4eb8e8ea44b134c1ee522389a63192910c6611e45487e0d281a7039e089290ec2f504ba06ea90dd0bd0ab63d42689c01b1a25486600f8e14a42f006c6bb52158a1e12ca81bd037187a355a909c01d1ca148462a484bca41f007c71b520d803634e272cce690ca239621d5c49d07550d36287834ca417157c461474d8dae1d343835209885229c2903c6e30d610f7634888e9210a0f72902c65b0d1d480e90190250cb23f5a901c6570caa3f2a900d201207a194c7eb52018cae193c7e851ff9c52195c72851fd8abe15748124a218a1e117451051fb8abe409285dc655217547e63d286868ee31ee43b84c6f8c9e31ba8fbc66104420ca410251f5841227c28f9c22f0a4d47c614a80bea3df175c3da51ed858a2dda8f5c6c70c8d47a632a878ca3671e948d951e78a9243028f2c4d914a5478e32c8fa2a3c3194432c8fe6a3bf007470951dd87161f5a8d9c70f0e1232548d948d18c9e23428edc7af0e1546a632791a8a3b3108c32f841ea217442c86050c389a6107421084230a92430a8ebc7a50e1d47568d087fd0761474e3be868ea187430c5d851d183a2068a8e7cf850c9e3dfa8e6c64f1a71472e32d89d9843e27623dfc22f0f7d47268e38fed0c9e3f9a8e3c6570ca6413a8e2d1c31fb219547f651c38cae196482451c18b521a1a7eecfe30c9e3f7288ac2ad222a1c328dfc7990d1d46f632a855b118546ee00b8d26960f13445839144a373110c2b68c38a36f15747d651b5920a069a8d9c53d09fd46c62eb87d49447134c25a8a23078546be2af91ad864223628d5c15b01d1288e2a48a22a353428c4798722a34f005c69051a1843628c21dec2550cce0ef28cec66921ed466e11a831d03d1466625b85490835465e10e81a6a31f19ac103518b8dce43728c3c0191a5d461637390f495cb2c240e881a515ca068a8c1cb7d00ad46061bf87d6a2ff1c3c383831510b5304e3348c12a2f700746fd51778c223f3a8bac01d1c8945ce269855d210d214e11e88529447108c61c46b387121acc51144538896114a8b6c4d91d41417e120905ea2d70fbc26b83c0a2d3160425e516788520f0a8b1c65122c3118c845515f8b02107a886d10d096920ce1e18833096922de12081f08bcb22dc2f2515b89aa12d28abc30f0ec5455619b8206a29f115c04f514d89a61a6a8a5c3db077d45262ae86012116227c8a3c3df1189229645284dca28b13441d3514380423ca289fc01f1c2118b626c862ca27b07045f75139841e27c25d0c2af174144ce0aa835722630d841024ea589a63a92897c6111b5544b626a90a698b7316c5d84ea589a23a92895c3810d6d449e16a8a3ea24b006c68a511d8c223bc288dc1e3033d44662c08420a22f008456751158e7218d2887c09f0ba6161a884c60308e62f5c12d84210f121af2880c0211e4943ee00d8d28a1e706ec18581b6a16742cc20f50f18a9242f2171c2e3037543be156818c936f180c4cfc253136e267a685c3e51a15439e0db81bb05c20792422c1cb10892b861f981cb15c1438e00d8cbaa1c30be40dc50db94160d2286cc3e7122d43564248348a1a30cf410244778bd617d423b50cf89b22742866ceb911b23af2864c4d109a63aea85bc423218942ce21186c0a15f14cc27f50ad80e601dc2da815888a7114c2ff50a58b9e2e8a84ec42313a117de2fb82d281cf05240734e5d81ea04ba70fc6050c060cbc1558381040d317672e8e1f18b942561f99094a12f21c461e4c6d98da396432b8e2aa12b072c2fd50698cae1a422fbc35d06b641a41d2835d06b617da849c5330a0d41be2ae88c507be103a82ec41d0b9e161a70fc61116fa0bb482e4c7b8aba31c2634c1bd0319317672e82ad0c0e31a462e8c7f1c1a386c8378e450c2239240e0818d21421a4432c81011c5131a672e82ad18d2383470d86111c92070474b85fa98d339741568c690c22008470f83e518f617ea1d6c1c1075942461789164a11b108c59650898702015a83ec6530f1941ee00d8cc0a0eb097c0dd506f9c9a13646f5506980f6128c0394c5986f20ec2628cc5118b1419e1bc9058a0c70d5c0ac50618f020d6438c505d837206ec14481e4a0b7416c72b86531c55416e32886591c61228e2108bcf1145280e1708a03037141661bd81ba9e9717ac2f685069e0717d42fc85069d2f0fcc65e4e879c9e1cec7244e7d8986131c2d285069ce3181430183650e8e1e42731c23104520ec272ecc930c0a464a711c3e707ca330a316d0a1210a22cc0c683c10c5a)))) (q (q (ReplayFast.packedGroup 6 0x5fc24a518382fe460a12cc17f04b128ee0bf8a3aa5a705fc97052b982fe4ae2939c17f24e549a60bf9268914705fc4514eeb82fe3baa844c17f211131660bf8c58a59705fc96552c982fe4b2290fc17f25a548760bf921ca3ab05fc90f4e6382fe4752229c17f08a52b960bf8ae4877b05fc1de47e982fe1fa263bc17f18ed382e0bf8e6289ef05fc27b458d82fe1632034c17f00d108960bf8224959705fc565422b82fe08aa5ddc17f17752c4e0bf8b1283e705fc0f948ad82fe22b24d3c17f134d2a260bf8a88930f05fc4c340a582fe0292559c17f156526f60bf89bc920f05fc483405782fe015a2b9c17f0ae51d9e0bf8766850b05fc14243f582fe0fd23a5c17f0e951d260bf87488bff05fc2ff43b182fe0ec2638c4d118e11c0600f8e0a8c6f0be40dc87330c6e0c64380853d0ec549fe1498a4a97b70bc493f4ba580762e92035c06b17b52536113829712994c9601d8b9a82df00dc0b78b74a64705a441e932181f24c7e186810c86db0ecc30f836c8923188c248531d8c3610fc427800107a54c6e22e88a6a63310fc32f8686a62f156c20653158cca2d1a049c09310d94c4e30c86dd13994c4637484f1058e1c3a883c20917df18648834af380762bca3f8c20f0fe22fba987c4290ff54c3618e82ad1df94c2e18e88d8a6131abc34553078c322732982c6190aa54c0e00791a2a60307dc10787f0a5ff03144f74c81843e320297ec6e7067a0aaa97dc33d188904fe8508348827b04fc09e8398961f134c58752f98992245297bc66714c14bd60df818ca5e7118c978c6511191281626988e89383281402489c0a5df0b5418e8c44a5db186c34752eb841e426a8e8c61723a107e633581f904aa2bb25c6c43f06950f361e684c482ff05fc5c64c1f88c60904314480d88c609044064b998cb207b25c6cb99183e006c5c64b99804200645cc52e98cb61b12973c65d0d8929ee3298a7a8c7318e40f652e58006183a971c4d1165926b601689aca5c313d427c85fe8d2f30f434b8a52a5bf1b8c15352dd851e078a96dc37f06854b662d68500a5af073c0dc52d58bea100a51ac53d14694b26007861725914b4e96281bb070e0ec2968c2c50c4230aa967c429210d4a16374837d25094b361988037250d4b269648146a597004c56992c9930e069a574c54115d14b1e2e881e090b71d8442d853d09854b160dc828903754b0e3eb85510bae0782960c5390a7e130a95fc1d1028d4af614a80c0a5773874710845d1c3506560c881950e1d4ae629985af0bfd4ade1c0837b073a0e6c16986dd05554ad61c180faa5670d7c38c52b18ef61f4a957c49708aa16cc34452ad864e232a8fdd2ab1e1247ec80d52ab915640bc2b08f0a915715742ad8f1485630ed4158456390da22ac2b1428b85161aea640c61d034516d61da860b0c0e0ecc344868f0b6a128422a4c5786c208ca627c4a308a92fb6148823292a32544003494d8c46068a254c94d000d02f625480bc97cf2fb46278be709b232025f6cbed17c2135462b4bed89a2134c5f652a9806608740ff41fb8dba0b140fd52a7853a078494e80e1254b03d409952a386ba101286fc4e924e931661848c5896231b7458850d18cb61b2c4824a29849628a21e2c4d5078a429a844c30921a2422486f52a18f4a19745e687910ba216942c2511185be0ae4153501584be2bba7afc0e501d616c40ad4efd8dba0aa24cfc0191ac5096612c899e936f26dc768ced10aba157c8084ed1a02a158480449b79e0e3bfc2ad8efc930b261476c8ed30ab63b424c2d1110ac2157c7af42138cda0ed410989b713094a7e3368041065e094410351b7a1264a72569c01315a53bae020866d15953b867708fb51dc615847d14ee19dd6157c2ad8ee09dd746dc775529d8dd21312934cc9524d12aa63308aa8a53700041015299808219b410152978b4e162294ac61d0d114a4e162862103414a461788736a51f147417880fea51b0c54398528b910a44c63fb815c9f6700f4898812e98ab169462a85009f232ccc7c58f9109aa3a32599cfb316663a427d9c4d909a63eca944c2dd062603da943c12f250b0e0c155421b84360af4102860905514a0e37482a6a50312a436a527f8dc60aaa93ec5b702b549ee2db8718a4f30bb40da5277867600f40ff40bd853202f20fdc1fb055149d636d84c4a4e70e0414683b0a4e3043407b46438c22190a937c6110d8e49b6345868724d70d8c2d78718a4d314cc4515267a1fa191a24ac49522514996214840ca4c7007c7bb526186120c3c384525f918a43ac704525d829204c224ac3d7092a131251dd12907a614cc51d525ba24a3dda121cfc304863dd28b6c4d122d90c163098304a2fb0b448be51b38c3246ca92cc47318a5217603780dd150110d642e8434a43f002c90f4e71874a39c2063c59d018d179e3ee85e683ab00e40ea4c13876a304a8cec3b523394426020910898ef19a463b44138fbe104a129c03904a5487630b921c81c7195c071474d8c261d328d0c00f2341178e1db85e2886f195c21b4c878dc2321a868c66b21a130de3088c369737197c5cd515f807e457a88cc03f223147de01e91f6a4af052409751a3876a468a4cfc249076106160c28039133d43d600290f4a4ab1e943c752538852374a928c25b0e2a369289dc0191a952f9630c913a85c7335c0078d0484a7) (ReplayFast.packedGroup 6 0xe8c337860f0df61d6c2f986e70e3121761ae885ca1ab004c5724a538dd20bb49ec48ed855e294c0e090d511d94f9e3348418a7c317fc2f685ef0ae61b949f04439887217fa48bc3e5122d2c3e1f28b0ea3af1b6430c91d6a7cb2e54161838f11211c0e29e870327c72eac15352558db2197492a53e18a36131a9efc5710cbe4dba9eec4ed24e94f6e992803b09ee11ac42752d196022eac96851cda39a34ca9ecc2a723634f3c62247318e661cc41bf91b0a79f0d4c83392c5279d4f5e15f92ac901705244054129897204a407453d5807631da030c06114a51a5626a82af0d294f4e0088623058609f61c782a6816309f405853d1803e32e29e7cb7d07614f361779164a797008469553c98932129c04c53c788d61072894c6e5254d0f3630f84ed0db60f3c1e69128a78b4d5c50e835708094cae32a932aa7871ff417682c320b14f061568ad2a7734ee437193bf81f620d4399408f893a023a9dec2c718594eee1638b88a2470b0c89153b9858630b29dbc4d124594ed61618b7680bb149c16884f100ba42aa9d9cd070ca234329d8c25d15dd4e9e3fe93a6a75f0b0c8c953ad8b9a16229d5c379070604ba9d4d355070e04ba9d3d1d5059b0b341d8491b80fa1a3c48d932ea74b100405f84a30d152b160178ac4a74720f407b851702194e860eb81a2a1bb1b941db90dca72f0e7c17381e2a5af0b6c96b4c59856e015a361c45f0d860f5a04ac5d316fe161c2c5803b012a169c20e4b7f8ba62dfa56bc6e7272d22a616e82b90545053e017816911520ec43b3814e915300bc12780b3012d1e7e2a1853f0bf217cc17e845489bb1e7c56b84dc8e7f198439f484b86a63162288c84b115214429cfc5cf092e17fa9cec5410ebd1e8e30b921d0c1d0e3e1bc81a7034a0c2c4c3416782ce0e3c3d1539b849606d29ccc39b074a09929cbc33d27130aa49c482aaa72b1b8426284c30aca144c2ff539389ca32129c8c13702620d5c540538f8dba187c38783b300223bf40768359024a49f2047c08f11814e3624e85fe986312f418185cf088a00345c6861b18620d1c29d88230bfd016639d8058a717083c5cc5389861207a411f8abf00ad0a7e14e829f15d94e1e174832f0545468600791a1034a069c14783b0a2fb003c8be53838c16181c9c15385807a198410f8c812707081410181a714d20a249aa5381887e2bca5bccb79034d4dfe5bf80fea57b025c95e809e961b2bbc179838701ed296e52d83e51619296e52d8f0ca6fb010463b53758c0a14743994329807a0814101833506524dd2597c3f303962cba9bcc3e526f14dee36083bf26f30fcc6a653718c0a15f49b884c6a6ef2d5440846378c0a147431b8858a6eb09141d8537380c21bda9b8c6050c0615f401f9269098946ae64491aaa6df0784934929c96334cdc58c928ea6db0aac15186090e9208129b5c2a9176e015a9b4c6e7007a45948448504a6cf0a5c18583b08283107420c803f0b2d02c60a0804701613f063e286630d6d168e3348fc086a30ccc3cb8385055505162d1835102894d961cd83a504d54d861c487d2889f139c47e85f50be617ac9b0844f07ae13149ae80010c121b94370841f08ee11e49b2825b0d5e2f463438bd10d154d962fa85eb08ee11e49b2881f01821adc1cf87d2a6cb025c5e18c04a6c700646ab536189ce1814262535f8832106c301800107ad4d7620183cea6b714d42ff535986f2261a64dc359076103161db83b50ba2160a024c049018a326a0bfc17f1601418e18c83b096571b6c27884c28f470d443d14a19852e18fc52543d58c760f52145c299051528561fc87fe914b1d5c2ff45a18cb227422cec00920fd165e2e981748b23165c2ce8a130b2228522cec5930b3228622cbc59d0b42165c59540d181a222948315357978e454a035c4a300d54ac62a2831b0ebd124e1bf92b08333032424983010331190632087c10ec21b5c30c870e8a331b8428c84c6a6ab0d4c1bd83b096230bb45885059834e06941519059130d4d4e3718552a6a300f41de534f96fa0bb415f921f01ed4d36427861b17b21d2c5c6534b89c217fa50bc66d223208dc2c08341142d4af624e92bca3d70e941cd820503fe199c13646f38c2247aa2cac77703e21edc11a82728a4716540bd80c90de6148a9a4c541268f12642ff53458fea41f27dbcfb703963cba9a1c16901ed3a0e73d81c31d054d060108d04a67f070468b83e51a314ad60e08cd09a1734146858d02a31311441eb516da312063a7e2d2b502e93d9e0108d969d0319644614bf597ea3d147b384d91d013f062b5841e9d3745b47e084d51d353a967528fc488cf215c415811c8813120c2048466a67b0e7c11948a58be6043243cc169025d148e2dc84af0a46229443c533b8d561e3a953c01109de12528d2c57f22ca4a9c47840d9876e1b8417c851d10b203ec07f84c701b2469298fc0f901fe14fc98f533982d203e299bd28f0a3a2f6c09681e0a66b083c0c745d98ba617640f0533386760aaa7d9c3291f654a2e32784632516103a998c7b9064208f43f0532f8b6e0d940ac50a5898642942634e078db613b424a4d919b2200bc703532d876e1b943c95121a2420aaa7afc3a306223d7a995c55b21154ca60109327803a38a224ac49509854b8615582a720ce0d4c1d841fb83862bfa0bfc17f03f52c460bf8b10892b)) (q (ReplayFast.packedGroup 6 0xa745e646ff838635040e08d168d5b004427786e9092904161788bdb0a3a041435646fd990e0bbc8d846ad8dd21cda34ac7c525b519f697d908918f9052e01e833b0e224dac10240d785da00dc0b48a0301ee052c06b833107624e6c1258295012d035e15180d72241052e0a58325025d19ee15d82c1076119be2bf8a3711e20cfc8b28705166e016c1c286630e5a4b0a094c2c71dfa2cac278808501d2322409485ab174d17f6334857b0831179e21f861b171a14ec1eb45bd8c3610fc4278b9b0a4516de32788b7048244c442845918abe442c58a446781c60c84233454f8d2a228425445239076024424c92d2895317f48a843bb806a27b2052c61d0dda029438a439985760b7c4484377866e0ec21b7c429229606721b3c6e306764e22180c25b0072080c035809a85eb19846408a19158509c686c90710691062614483810366099a0bdc00f2785058e248815998b249e20a1c149223d03c6373833d055103ae5d2878b17ad032e3d2861f07a62fbc93f868681931e940b140c78ede1aa205fc3b70dc2154a045c0010093187c703402da13e421402a83c302722f22014c1bf03963a4a013c2970daa00a401685370a8a009c024808b036603ea045c049063230bc3ae4049852e0e62013c02700520a5c36a802d0a7a18645df402d863221bc5e9876080530a5c36a865b0d260c6401383b50c0e18341db80490cfe00b438788090eba1d8c3e080bf0be617b429085370052022c2c1858513c60cb43c8408b800603ac002808b06c205643a389390761022e389800301d6181c306870f076e0ecc2c880c701162f9c06489a3131626ac4bd8991134a24ec3ef848b0a45032600180050192032c3e189df123e45e40a180f11312122c4c7414392e6122c4ba40cb86ce0dbc1bb89870951022e0018005130626344cd899d132e254424587690bcd00b602483190a7a1d8401682f705f2022a064c5bd0b96254a063c3830456463205fc3190e4e1ab43e781bb011708ac4e540498006181c14b831913c900a63068a2b0eb9009e4978359004e0c6414b839920ce0ec2013c6ff0cde000c0458a350a8a14dc33d867d000a009c14c80bf018201ec99c932e804f022c2a285410cde000c37f8a350a7a24bc1ac867b0c0e19f40d3800500ee0eec5178049004e00b40638028805b18341534029861e49cc3ae81b70dd600b44ab8927126a24f41808028818f150429e8545000628d40028077145e009c02483bb0a6e14842f983590c0e069c1db83b30c1a1d3c3aa871917ce1dec39b927306f206dc1d8802d04e2255c4ae814312a9022e49783590cde0ecc33d80030c0e1bfc33e81a7076e00141fd82f50dfa022c2f580cb0e321bac0c480770192153c0758a2f0092009c063817b1755031e0dc802d12ae249c4ac8935127a0bec014c029018d05ee04585eb125e0d6406587190ea219bc37f83b3076e1bf40c483fb0006001433e82f50a9e03ac1da867b00ee28bc02480270a52032430381a70e4e1ca49398379036e223c13886cb11f600b44ab895d12aa05ec0a1c927028626ea016c3b310da00b499f8d40805b00ac01689248a9f30b418d40c9985a03221ddc003000a01dc30381a7076603ac5178049004e27a450783bb1a1600ac49540c98006001403b83b3076e1bf430381a706362eac07581b9145e009c4f48a0f10d9009e00180eb0c0e069c4b9896512b624a40648027126d062633786ff0c1a4f8c14c9281011617ac497835901961c64337860d0ea21f34447837906f61cdc2ea827281971e9433786ff0c1a1d8c18782a6811717fc3d4866f000a19f41d9867b000617fc2db807b076e1bf437f80ed0b520bd41fd808b0312256c4af895d12aa27a449e80cb009a361a045c005000601ec1db83b3076a25cc4bb897512c625044bc852909160eec0268ed1175e36fc6e0854f01150626337800307660edc37e86ff0bfe16dc07685a907f60ed433d867d031225a44b2896712da24fc0658eab1d5a156c75841898cde001433e83b5076619ec00185ff0b6e01ec1db86fd0dfe24bc18e8607034e1e640c48a39131a25140268d9f1b362e7c6cc4a398bfe16dc33783b70006181c37f867d034e06241d986fd01da1eb45fa46fd8dfa16bc27e42f586320a5c43783990ec2223c36a825f05ea06ea507c9e912ce06244bb83bb12e9259e4b483bb12cd27a64af83bb12b9279e0e5933e85eb0c3c14b888f05ea0e624f2c1a703c924e61c18136925f1bfc337860d055101264a28983127226344bb895f125e00b402446ff8cde183418a8c250dfe3a6c3b1853713ca1c9c3bd82aa93cb183494849e3852e1b541d882f70dbd277e3ee914093970a5c0ee488f8f5e0ec2436c1c31a160fcc1f38f548b87008467f41c39a063d1c0e18f248193062466785c3141e03244ef45c381964bfa0ccccdd256a333a0a1c04b0b32122c0cc814313d2223c3ee85c310d926ee51c89e7148e272c4dd49e187060ec20bdc17b13c627944f089e707760f646244e9b862a1bfc3ae431b8a8a0c6c3b043998632078a1bac7dd06ea170c1cc49ef9e4a3cb41f28f269397012c0cc49ad93de26b44e549ef8056009c4f74c15837e07046984bff97fe3edc6904bff837e07046b7475b9e763cfc2688f348df73a6c7528fe88cdf1bec371866f18291bee33a875b0eba1bec5ff475b8cea) (q (ReplayFast.packedGroup 6 0x371c01d93d510f6372233cc4730cf125b630d8b5092d700846e749498cf625224b4c01d16c1259e37382ab0f2a016c3318b028f970b1c3e5485d80020cfc478915f0b02217409a48938a1e224a4b2c2bf17e5258e22f83ae92c300fc63b46798c0600e412d82030cf21ae24afc4d107b92296176894a8b571814301803d1c3e052a0abc1570b56437a2e0c8a5054d14461bd8c9a82cb0c4c0b2810c87b317041ec85250a21129e25380c086230c2c188928283b70c2c0ed47bd8cb618443de495d888a2bca4adc0171a9925666a680171c8d255e302830d06260a9a4aac03124ad14be1da852e92a72d8c01b80311afd2546231824114d9253619791110761123e39d848e92974b143028c3325c12526956889105b60ec24a3c6e705561e54154835f06120ec24a2d3d707620ae44a1c2dd112125065e7841f088617fa2e1c01b0b8524fe23885fe8a27008479844bf89c6144c25f493d864216da49dc0191a0124e623785fe83eb0c5c0fa4937a6ca439a49ac39d03c924ce00b8d3a9263195c32c9010925f114c346492ba1b6456a494ca9722b5249e1578c08924b15748ad44dd84a20ec2121cac10fa908ee11d84dd1c3108ee121823b04823e3a48fc5650bfd23ee264802b0df522de384870f0a7a2eaa452d3cf0555076e14481b303b5228617c80fe912b0aa41c792de8eaf003c30b82c322462da496f8757034d223e0e5818c90df0e7c9d447dda54200aa1b4c66d248d05de3ee817685af0da416b43018cce0c02436c18717fd214632a8bf882df17bc0b748098cb649ba3efc655153518e631c88e28ee3193c3b844a989aa12a23e7c39d272d1f36002938286a31b9c1a847cb89f64e3a3e3c331250d1f0e31192ca8e4f003c3934725874639c21d7c655075d18f6311872487770ed41dd40278c7a009a0a1c00902851f0630e93848f4f186c98c4789802625323b4c3b52629086e191821a8eaf0c2c9ac474f8b4e4e7a3a6c5a920c11cb62ef91dc8843199421047279896398a392c7eb08a208bc60c8b77143243fc31c4705848a1cfa368c4a723e11b3e83e87f514f518e624880130c460d1c5c384330d1a1a3c32d8a1882f705ec30293ae8bcb0ecc85a42f580260bd45c345d78a6e17fa2ddc6591f5905de0bb85cb0bc9163e1c3838101ed16162ea85d70d6915460108eba8a8b083c0c04077889601da26ec4dd1c7d14ae29a84a70bfd137611e8e26893f386c11e8e2882eb196431c4099813211d40ba441389a6035219cc5bb0671102629f80fa87f7006c6ba439588e644621c5c3a504cd0df63d583b0869f00846a743398812164c44a43158c020f9c0c94307a63e130a0ccc573158d05d623685fe805700ac3a841218ba60df409681748163175c8c040718f2a17443c84029833200a4741402ba3ae00ac36c86190f4a1c1c18a83b5076e01c40588121060d0cde2f985f908a90c1e32e87950f2217442c285f30bea169c3b086870f8a065614986d482431b643d291d70c321c1c18a802b076e0ed41ad865d02420df41d88293053a0b1c34388350e5a03ec29b872482431b643d291d70c321c1c090829d106a03da090c2c723ad02c636c86190f4a1c1c05886c70eae1d341db865d02421e543c88aed0ba214ac8ee80fe824300ac05887a500e2475c1ad86d90c321c1c18a829307621d5c3a683b7076a0dfc1be884b24aa04843aa858482430edc2f5851f01fd02c636c87a523ae186438383150056001409083b3076a197434380b1032a08ac60c8647093e11542d387a706fe4952090c35b0cba08641d883370f220d3c8c740b18f4a186436c87070eae00ac8eb83150cba1a1c05886470e920a3c87e81db08a6419c3e5879081630ecc24f83fc80e3475c015835b0db218643d28707062a1974058868702420c1c1a7823706720d6c3a4819100e10d3e1c4805686731b6430c87a50e0e475c18a802b06b61974058868702420c1c19c83b3076a08dc0388e0b08aa0cfc3d34339800a45f41158c1915020dfc1c5812e80e300141cf837f071608cc038812e860f0ecc1da865d0f4a1b643c892550672169c705845482431e9432e86190db21c1c8eb831500560d6c0588121067e1e42090c65d0d0e127c22585f9062a04843a486470ec21c9c8b24121862a1f1c1c48761046e499a058c65d0f4a1b64149876707621e543c887c90f961f1c2b780b10bf21b3c3b040b1914a1b52015c6d90c321e94383865d17de1a242508751076a001400183b3076e1da4382872d0bbe0e2c01587950f4e11542ff85850a8a1d3c99c81230aa201cc36593a480571c145f78751076a0edc396838b0bbe197430c87a50d120c1c36c870709421da41d9800523ae0c54375876506a61e241d886d10d960a5c146829907f6477404d874f0e4e05d42ff80fb021e04842c788350186104c0158949128a24fc4a58943095e14a41a784dc80570e544c4899512de25844998489005602c2209c96b134224c420989468e5b19743d286d90f2249542d385d3025a1612382c6d90c321e943838bef0cba1a242508751076e1da48eb865d0f4a1b6407f80f90a8a1cb41c2872717561c1436387d68ed314dc3b492550e4b1c9429547698b4e17342ff43fb8a820fea3aac5cd01fd104e02384128ea319745f247478b4e173c88947058cba1e9436c87050ba21cb614e87908e0b) (ReplayFast.packedGroup 6 0x1ba400884ef17be245428a851b0b1217d43f1840307a10f3627683cd15920f3c2e69296875f11741d749cd8766186c4e64e938766186c2a94e8389da2b249ee89e32759172632a85c895771f9455d8c049ce31b7498245c98a1e1722137c45d047a195483c908b0ede09ba731c6111399389e21489d09c0f10a4867471f96ca2d9a352c3b70dd230020b0c8bf11de1fdc83287b9047a060438f86a520f205840d84df780423c5218fceed003633aa106c6550cb23be20b0c20d063e05826f4c02122f52d7e2148a7116be27426dfc2ad1bd136ce3738dab000a46126d7c50f0cb21f6a6d5c33d21120aa23f7c4c90a924a723c2cdf7002e33a23bfc6c70c2219743c2877f0fde30123c9c6e70f250e0e60283830fc92a1e07b8a8701f5243e31e865b121d07f6168852709f607f26cfc6610409252688289489b371b8c17785c09b331e34348869b109222c426491150319364e26880d49b0f1b7477e82a7116e0c743cc877295d31bcc5748c369aff19ec77e4d7589920352685c31d17b5340e37193d3224525b6161938723411e1e12b82068e6f1634197896c8c6f0f9c43b438d8dc20edc42c82f90c6e0e3439b860f0ba21e1c5d14cf190e243625b9c00f05860e3a36fc1e1122a0414178928f0dbe2dca673c2ad2325326e0e8864524961922644ccf100363c22643ca4507610e3e941838f188531f61768b009233143c48c4c498036339a3f9c2410fe530ce11a87f2984b4f3c153477b86ae1dec93d4c23847e048434f40bb897242ba046c08d017520466d58da7102236c25ffcd1917f3007c65b481d903a2fe4825845f20612fe623284632039175e2e685d697eb17349ad46ef88ba1bba5f3cf132086157c8164be5803633ea5e9c0211dd92f2600e8e36977f38b400f8fcc977b381422f8f16975f4b0428a872b9f8a03e22cbc6e1098a49a41c643838bb61caa095c3830256165a5d5c21f24912e9e8758a90973f13449b94b738bb22e8a5b1c22f0f792d8610f863896771cbc8ab87369583197c976436586ca49f24f4c68f15821a3216cc9e905b12cde37093950ae213121c5c37b07160d0a589c37f0fa92bfe5de82d8959b199420c893988d224e2561c49b094a4c72560c61111f10a1630f84ed15920a141e7407b801a01ea540c61b0cbe1e9c5ec8a810d152ade30d893e95370fdc1e7493f8cbe49b2235c46b127d2a5e5c388fd21aa14ec2014a8186c6308a490c921263929e628d8173263d127e01d804104d2127a29ac53b0a6a2452524c00d006a4d32523c5eb0bda1402227c565089e4d7a4efc4e7123e17fc4ef84c69473199420e841f08d2247a51ac6090d7128be99080fe8f83004c3e04a1983c224542ba934a80cf0a5425180670181284e37493889183128c4604a0f8276119a4fed02f06423c2a4f4c60909892796006852e86231ba49c4831106460cbc4c38a8893c7187c36d917f0b524f7221cc43909ce17f49a383d2887310f421c4523887e186c18185231861277e2e685d50831273e01d93c6939700dc5b983c893630f8c02c48119b5e0ecc4d88db3119a20446d489cb139e143c6d249cf8c02227c48c88c505aa45946c549cb8dce193430749bb803e36924d8c8cd1b5e1954300889f102236a42ad84b50caa156c2f88d85002213241eb899d88462142408c6e91022188c00992a7092a3614264899d00c219544d18db290231ba46c989a31b6619548f490a3109223cc4d884c9122a142440882d5054e0ab44478c9e936301841578d85119a1ab24d5c21f11c52696276802a93471b944d0c3b30c3643b24cec2ad055e4a0c6218d9300260e3a3f3c65b0f7a1f9436387e704b608ac5e849958642267237fc6e1254d070e37f81c3132a072c7c6499d8cae157c430472b8e562ada3f0c31d0fc1266e00e8f2a923f15c448f443b888610ec2ff499786b64ab24cac1bf0385264e9d083b0932300646b6498f839a073c1d8498d839a073c31091d5059e0ec24c5c20f10921fd44c9498985da2c4a4c1c03b087e179c5ec83d710464f6c280492f86b21c3a1b8c2c71df909e60c790a9108e13248368b3b2539051613c8371028901362fc85ef125d012e1479062808f011c4d8804b1425011e023804d139d25ee19783b092f300ec5798ba508e6169c1e4910e84df194413749778c0a27f212bc24704ae015c9aa924892eb0c8c1ad820092e70914476c3230761233e29e8914919b1d8c30386050c061b1446688a51b25233630386050c061b143b18f66908b13644764497916242841f981cb108a2bfa22ac49708a921de268922a8ec722940d746f78a124be233cc0e114f906be4b981af0cf2186c30c8daf12ea36a46d28da307ca1bdc6d8873b0ec62b3431a47638c0a233c4668add11e64ddc1e046f78c32186c37b86250c0a44449c9876312ed1bde6d18daf1b0a136448b82af10ee22ec8f286f71b621ce44bbc2f126e925d66d18da507ca13443128187193e077c1ff81cb15fe29241788db092e700844b7c019194525b619180390e7f1cfc1d8496980824dba0d7c1af0cf344bc3088b48835f06bc53c8da4835f0b540e0896d0c3206bc010860505560a9c19e82ad1ba6063485086910c9e19546e68dc70cf225a20d7c1c105aa18143018021035e25a46e78db505560a9c18e82ad031a210c850884920ee41a40f88dd30cb2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46944b383090f560b4a26fc4df15d13bc622e92f09db30edc3a84ed18c364a9a0f8c65903e10df6372837c9d8709648aa83b0933b00844ce4e978dce186416393bb1cf31e9445b4e778c360f3a701c615079d309632e8c249c0300646944de78dce3d1a6d9c6d90fb9045e1078116992f007464b4dab855e0f126c8c4d309a23b0a100c65d067a08641248200994319644404b1f804229ca2fec9f50bfa145428d843a80df454c03793568a8f0efc1e183e30992151a50bc5e527890e2600882b08303083c00c81811aa10d0634583e3163d08de2c0915f068208dc2df8685142e0e2402d4c918032328242ec03f10b931a600e8cc490bb0ed442e8006860311cc1808af2835f00840d78a728eb71324015875a98a713440304c258cf61b2c06442eb8dce0bac19982aa9817006c6534b3f8c2243723b1c3e3069506be01081ae8a5f006400e8cba8a47042439541af95ae06ba220c0090a5d06be4ce81af095a0ed43a88763097a15242bb85230cd22d345458b710076230c32984408ec7267464881af0076434c3b18b3f18491d2e2118af2888331a462941ad801a11040d68c0b0c2a1d2c1e94c5389a2314a075c669076a03aa648c3b50f2530966128b71109e31a62398b58984b2d643348af308e6108c62984c909a200ac7e99033041e2b846a94983807616f44c14bbda7b600aa59fc0191a5615146514ad98f4a0b4a545c0191a5529b600e8cbc942b00646a7499d803a32321e5c019194d06be58d932d035e0f2c58d4853803a32421e5d37d18824f549938653003a39246c0820f10a506be58d932d133a06bc8148669076a0f2c7e6801d1c8e03ae88480eb0c1d0f2e869801d1c8e2bcc239842307960c0c6e443cba27a211c56e861b26f63ff20d7d3d5035e007472541af982620044fa853326fa31049ea857b079613240d481af003a07047148e39041e3a5c08943cb8796139c566499da062409c2bd8ba5003a39224b1c43b0cee1612495c03904b62a2a46bc4c915b122ae16e82a69103083c0f7818f0ff30c743c3c2ad11951c7e11a8245a32631a493c420d89e200aa0eac0390e6e1e1c6214085a622021459587ad2759036e0ea871f01b6286c4e982ed048a2a1c3fc81b883ab08340ea871f01b62af417681bb03724b141288973150e0ec49b682a317d6000415f8a1502191dfe00b8dfa841b1c7c50d80da83cb132429640db8efe309438f8c89167e235c06d8ed71dee3c4c7908f1d0ab63cfc78d8c8905da40540dd81b9258a28fc11a81bd177a2a1c4958a6d03ea39dc18e905e81b732240ea871f1b56083417681bb037206f46d980db03ca143c4b186011102227c22e845f17ee39d451f8de683cb22ac739892b1e21036e17681b9037a06ec11a88a50bca079483c87a1063a007c1518d91269e036c4ce49639e3e258c1d78e0304c23c620f2cdf90c120bb40dc81bd037608d496288a520963c3c80a8a3f150e07d41d881e5057e0a8c1aa85111bff1b1c3444df985da17026d9ceed1df2258c1d78df904c23bca6d5cc890e3e3b3c76c8963075e37d476a8be585da28fa59fcc89184a08340ea871f1eaa294c7778f0b20e641dc17681bb003e08d46fe938b107e363a46bc1d507661c7c30f86dd1312183a440c6012656227c54c8e7890ef135403046358e76072c31a47f983ea0792257c651095d07560ea877f9b361c7a0eacb3f095a32243fc81d51e0a143c61289b71e0e42ec25b41d5991207543bf8f211912189e2ad86550c02422c44f83df0c4d1dfe2e4906083ab075438f41d38496074a0eacc8903aa2f92257c45d14ee0f74257908a83ab22046d9801f03aa286c6ff83e5245a21dc46b41d58ca207547008611077a1dfc87a41f98cba1b9c19e92fd220a232c0fc8daa9b67143c300889f1436007c25987db11af13240158e029103143c32e88810cb23a946d99015245a3bc488e88d7157a2a84363842307621eac34348818a1e006c06a87db099200ac67c47f9967e1c7c6448f131df6309478a88ab20e219544408f0f0ff248246c648818caa220446c906d063a499476850719e2a1954455885118ca230c21484c909a63c446c68e7300120dc416393bb06f20d0c1ab80ec9d371f7418e8e9aa0d709544e9506588c64caa831c4d31879417e1d88f67857e0a8a647c69121420bb44e981b9170206f48338f668eff19ac3bf4c258ace1c7a56dc209046a2e623a4c2ef25f90e3628e838c8acf1b9c1768c251385031e32a878d0fea22fc3fb824120be458c23180c686fb159c56d41f996fa07e40db8749040107e6122837d03f12cfe6478b3ea0c3006c67e480f901e06ea60dcc1b0545412e83e8fc5a0f221247dbc31d1ecf063415682a284f310a4107906b03de36fc13c4b3f9e16006c679477f8d8e2a8412a877f167e43cc100822107613d567698c8f94a61c7a445c6551116323a7a3cdab25f93cfe22e932a9e774a2416947cb89f61f2c78bc451233d12fe37085f30bda162425f45d18ba22cea398c6e30e620aaa784c691214243bc6164ef588ae4caa768c6ed1b19398e1db86e11cc5214e0e088529d5b0ab46164ea58ca219647794e9b8056132483989d120ee108c88381ee9b671324268802b1de91b7e28e86de97bf36cc97e4ad9a1320f5a4cec99d10751ffe4288a6b18c9190e00887ff0c861bcc27a8ad887a3) (ReplayFast.packedGroup 6 0x131a8f7c0171c3147ae01e85e4a3cb05a495e51b18ab646c28eec42910a11b3e10786cea3af0ab44d54e2b803a38aa826c321209a10da577c3b104a22bba829c42918f537963288655220e414c0528f1b1bc9413e32a8651209d46ee30e8b77034e087c02151b1885243128d6cd5d0c9e358a8d0c0191a913dfe3288f7ea1e74b5c17390f2a32f158419090c0a31f0aec153514fa0f2422c11a914e89d31ba430984e905821c3a2ddc6570b75463632c87ef885227443f78a7084f3196413c4fc18016465a7d6cfc11f4e193c7d651859a4e1c8c6905181a1fa3ce248ec7b9123945ee32c8fdca2f3158441b4ca9846a115c654515d8852166a8abc56111b145561908a42a25f41e48518829209b022408f4c87a5ae321a7eed12f1fba194c826514b802e35823dad1ef258e1ed28a0c57d007e4dba89ec657086144c69ce8644a25f195c7ee5123803a38ea890ce1d075a383a49ad2c5037224d45c0511fa54a0aaa88eccc9198e01846615115854e21ac889c2d3073a0d0a888c1a525ba069a887c0130cc2087c17a8c81252a0a5c46d510b8cc2087c94d8c80828f0b240a351098cb219547e451078cb2194432a8ff6a1fb196432a8f40a1eb101c87a44f189e20e4a87ac6551cb10a3e14781b6a1e7312c1d882bd0646310a5a1c33b007a01a4208821b168524de1d28936990f28b464350ef8dd24b9c4b350ed8cce052a875c20f1449437e16681a6a1b7072c1f98d988b4310a42d04f858cb219547c250bb8db64c1a85ac6591a713d7e0058b4e98e7195469345b78b6e09042848c7325152eae363865b0c2e1ef4343822d0e312bfe22b88a68fcf18443f3443989c210e24efc4e113bd0f6624283d88673120c19c494ba5ae252a0fcc74903f1021630c8084879b187c1e64643988e190a55bc43f156d278e27689e2950310fc540494d864625324a3c351128d18b6157862c912b1b8c44a486f873a21ba4c1c3171ebd0da6302836891ab17ac46a49738c36260a0eac66103a9250612889729243292c49042fb8cbe250216bc2fb05ad2b063308baa8177169405d46dfa66e1b7a24ec57d15fd113e21f8ac0811b1274046443d887a113a82cc3b7000d25a633689688193197406447cd80061f3233cc35d0cf119063719110875b061c1d645958cae16522a7c4d50a9d05e618c8640827b05e409e494b92964162838c2f12771032e32e80ca9c5f38bc00b8d30a0af0abc26c80ce9f8319543288fba9def01f400a480d85a60d6c8f5414ba666052c1c087108b6f118c40692ef0b6d3a6e2b091ac91ab16a495c929c901b196439188d510193a5e8dd8e24995715a486f48b98cb222e2652c021108b0eb453947dd8762093c3658fc0875b00841d644b38afe28dc06fc0df20e10eb685d83ad076e26743ee84b3194a21142ce896e908b1f742598ca5133a211400c8ca3107e34ea422c4b312ce06bc00c86df19ae355476c88451aa50eb61d68b1a9953415c04f4a158aba235e46b90bc896712cc50a43ad804226745cc83ac994b070432c87a098a7164c4b7476380b2108c3b143ad82fa0eb2590c01919490eb662983ad035e38047fd8ca90cb22c844ce4ca98032132426a802b1a89314e1d68a8b133a42ec32c84d3164306bc85e85490aba2c8406d43ad875a2dc2440c01919a90eb61d690bb1e3a2a2c00c9091035e036c2ae865905e24eec4618d52875b006485d888107592bee0e087a0910312cc4ce888115f623c419f82ad058e3a5c32c90b5195a32ac6298ca89d2f42d46da4afb9a5619640d780db0aba12cc4618e971aa52206259899d0852220401b88f115f60ab41638c1525c634d2440c429035e036c2ae8881218a431c2648ef6875b42ec25986e719a6196474d88f1055a0eb466e4e9b99a6196425681af01b615744618e9b19c142ee00c81af1a95250e32c86511f8512ce4a19369096542a600c8d5881bf454c06f9356a0e34d5c2d893c489674cb44ce8943006e12cc2f284b31286248c4ce9099128512ce82f84b3003241c24e5c169139541c68388021215142d60b48954a153250c4ce8d2b006e2bec47882b927ae1b9c01b8ca302920024853c7c71c162b141d85071835e00846a544b3896632860108b1a8967417c01084b31516250c4ce8f1d09a6196419f90708967250c0d788f1055a043c3b28d4b1d66318462f92f509a612ca240c31d090113fe2d684fe95f7083c19f842915f51bbe32886ee95f722046508549100e2bec09a5099867e23c401b8169168a0d748ae5089a2ca23c418482e9029d41c68788a1c902f205c85341f783ee354a40bc8172145328642b88471941250e010932d12862c6a058c78f01621e5223dc8490fea11ea830c65916bd3d1e00c8d5e91cf143c473494392863d1c373865d14c2417e0108b709eab006469e4f47835e036c0108f210aba196437384ad11863a6c5a64adb8fca2b6c3de4f21804244ea78fc01919b13c7600c8cd6910319649328883111a42843fa88809e3710a48634f1980422a2a4a1c0210fbb26745cc8a8a84632fbc3ee823104520ccc33d894307613c1e00c8d2c9e0b00646694b998072379a2c9c20f0cb21e343d087f503562e62259c4b3108d158e0048b4e89672b7444f83c3078212cc25a85b90b26149424585629def00ac69a4ef3968604da4b3cb530afe19bc4789165067e)) (q (ReplayFast.packedGroup 6 0x127428947f7893a39fc7a98adf1e86134c7ae82131b363cdc7ad86c31d9e0c842af87f716292b7e24e8adf0a263d4c7ae8f5115e2286c79b4af18ab639fc3618ecf064220fc6cd8d97110a3d6a56fc49d15be1274109851295bf144c79b8f531cfe3d746cd883f1eb6365c3618ecf0642157c4424aa5805e453a526c56112eb499452690c0910b430487488d08fef226c84188d08e931e643b845139c1a005c682449d82ba2a921c4cb990cd60e6c1d2897506be09b43a4829e82bb04a41c4815d1732127497d415d82ba2bc224ec2ed15bd05761c480390a26101c094810514a62cac03180db00424c6c4448909110a1fdc328845d03ce3cc448e815d2442318a031c039076e001c374833b0a0a05a45db8a1d025e12742b492a306ba2eec0314b2b94a63422289cb2b0a26450a5c4c39d0e45144e09481050a251cbe29e872e8a272cac2894b6d938e1d664b485710aca48ac3ac81d48a27144c094838914260c744b4854911b23422595ca530251203601e833b0a0a2edc40646a187ca19443504aef8ac22442573c57d0b2d2a3e92b89f2938f198493c499b876e42ea47ac0410cc2495c5ec8b9b087e49ec2b2922b09c20fe473b489d801a271a391c3a905ba28122eec66d0e222f1419d929f05da460c15145d588fe17b42ea85dd145d04a60948aa484a723d4391406d876a0104003866d06762f140b48711025e3ecc0368b4511522eea094c38904a604a45cc92fd1c220bb44cd412984a60e2456b936901b64bf45cc81f905e204a48a1865113f22a3a129cae70b86094c6cd889c84a7491c129838915de2cac2e14b6b8dba4e22595c66d246a344c2af834d24662bc2577c5c318921b0c5784ab58dba052a535cabd15dd155e2ad855714d642f24f9c84f173626565408ac308fd0b66336804107360e9413689f284a70e24336825315e104a622e84651c1d03ce7a28f4f132a3d346868ecc80df4eec59580f30251017e1db827f00be01bc16c48a38db6138c64246a1922215243504389996a0e22445c7b90ac2222a350c6a10989037e1db80df098912ce1db84b2914314746178c0716fe2282260d269098d0b6601d83b70afa05a49c880df05b1127662180dd025d0546264854924e9017e1db857d00be2f1a037c03b076e15f406f8bc7175a1304262814d0c12228a02fc06f02a2127402f851508d52a3e8ef8f30940b19ec5c44a03807e457c2c0939087132a9491b838915ce194c55a801b0b860bb46cd8d110a1e1f6c68793bb140a333a38dc71b07c127fe1da865f180526567a2850f1e9924a6251874f082d0e265529237196a0e2217cc6e105f214749df438987122b9a445c32111151b0e06b8a028713170c4ca838908ba194c6cd88a512522dac5b6801113fe036c778855d13f2222470990b9151e1b0a4ffc0111b3626cc91a865313fd2db66cd845d1d120ebc4fc8e8b1366036a5b5cd9b08ba194c5b580d71b392dae6cd845d1d12280c4fc80da92530e243298af101860bb46cd845d16d6280c06d855d13f224a47b84a0385da05a441e8a0316d92dae22e8b6b1b3b036c4fc92349863008473d4adf80422b7a4ffc45d07660ebc4fc80db22a648624cac3890036341a44ecae71a26006c68383af1a2110e621f861b0cbe1b9444e880113be00042f78438927b00d42de8c3090c3187c36d92a68e47143c39144ef89de467a380c54917b10e261c48d9b0b850e266ce801110c218543568389248a434c7a08701127a3b2c4ff850f003e37d470a9209132924f67b28ed31ed2384449e8f6a93ff00444b989fe87130e246cec5c31b363672742d115055536766ce8cb5246e3a144304ecb9daa3db44498f6e9d0b18548698ae7246a2a94689850f0f7226546244861a46e170c4308653154936762e1885d1e82218455e82ed162236740dd92c526ca09ac16983310545367655e82ed02d22db441e4d0980423cca5b5c1690dba0a9c41e80f705762daa65aca530b8524f6232893c90c32184008924515e3006c5784bbd876a0fa2430cd0910c2294c5738d9d177a006c6674bbd887e007c65a88650a92006c2f88bbd1a1d32d600d8cb49b3b186c32f8c9500764862684cd0910c2294c3b2865f0c3610fc6188c9500020f5c2648ed71d9644fc7428ed51b3a49fe1908590a27f143c01d87b9003e26546fa4ecb91263b2a76bc03b227d34363dc89949a13294c6848d9b1ee619a47b48e890c3610fc6868bef12920a4c8fc4d0d9ee217c42a4801f10ca384a684c86114a6366c3b28ed71ed23a242af85f11ee2187c32f8c95007627fe00f8e1290c321746cd92351a2600fc529927f0dba2f642a4801b1a1a34243dc850f10c20c744ff527f8c02227c00d8ccf1a1e2fdc6845257887e13b4045843d24ad1d663748758a4fb13840cc47598c32138c15d87590e1949e693c86ec8e7f096439f49e986061c54222822313d128e621d8a38992b10fc5ec8b9b0b0e17cc2fa8c9526b93d0693e8f6f0ca63d0293ec6570c9e3cf293dc04115022b0c3a150bf876a2c6442c8c2d007642fa93cc303088a1c5425e822324df1d344f4518f85be463a933c4e5166d495e142884ea49741dc21b5247963e29ba916cc2d05e205a494482c727450836178883c810b0834042522b8cbe00ec235843b0839482670a87b91c2547c616f82bb25050416374851d020a) (q (ReplayFast.packedGroup 6 0x143c9dd87db1af504a67a081291d9e3d742af88c305da4eec7ac4af18ca6485a552c64f16512a56449923a91cf224c975801b195921569068fd6869b4d1443440f381ae0554079834d01b62f9450d8d9b07f621544738a951ff63ef48008e9b20092a5650d8d9b14422a542ce8984952b2e047df4a218c1a37e2473d0072022405c510901890ab286c1fd8d9b002220fc473855f141e2a5442a8fca952b224c50fcfe11e7e3fd2507c55f1b360c844c28b75141e4bac6e84a0f941e3a6c6e64a0f8642157c43488571056227c08f8b4b02be142443349859b36261457888931e7e378a4c2c32111264bac6eb48e787f6239c418880e91cf40948fe8855914a235a418c8310aba239c5074831886237621a6c0d701e6286c6cd8985069a2f9406d8a1b1b3604a47ab8f371eb63a6c7a8434d9ec63dcc7ae90fd106103ce50d8d9b01ae05541da924500761cf40088067143e03cc54a8aa50abe195c190834d200236f4802882190d22084468434d90aa370c1a68dc490ab195c4348855003624246a188d11a8d03ce0aa9245002203cc79a4b819f860ebc7e34af1864221a45788856954b43ec7de4a9599da006c77d4a1fa00e006c6a440f381ae0554922801100ce3d0c0798f4881af035c0aa4a11a39247144e2c06724890b6e32b820f0f1a21243fa8a10851f00dc1f48009029218343e385c112ca0b6c1d8824b051e2b123fbd04f2092193c82247d1952a3f322e7c9c5205d11c60948f5287f7441c7ee416f8b9e05ba0aaca1b1b3611c41fd8155205e3f3481686c301b647ec19088d917ca40a20aac47107f6480c3fb8fcb0d86036c2c58be51fae156c7ea8e9d1fa21ee491185f11f7a3f4c41f86dd1b6a04ec442831d1dfa0aac16082e702aa1f4450f47f797ca11c41fd87f7154a1b0c06d91fb0642433419084f316ea0c849118b8111b2373441f90009703374441f900496eb407c46c9022954b11c41fd92030fee40f48128ebf0d8647ec2f890410dba0bb48c982ab10d60ab418e8343181205c45528dd28fef2f943fb43fb9b360fea578d06d113e451c453480f9fc648bc7fb43fb8d8611c41fd80db101e3f647f68aef17ca3f9a407c4710d860fec06d91c5101e2f945784af585da06ec0dc8235037a412a578c9c515e22bd4595c45d1115203e824832105da203a1fdc4710d860fec06d8b0f17ca441c91d89f908ba2ca600d8d32961f006c69643fb97ca11c436183fa941f244482a43fba2f60fea2f5d06d113e41ba1fdc5eb01b6239c300906d1de20fea2f5cc890bd6006c6b045eb8a1e180444f8b4b0036358a238cd9b08e113ce1078a0e88e31b0c922806708e213cc90087f70bd640bc7e68f0b205a40a43dc832120fa20dc3fa854901c6083c25e8dc88bd7491403392010bd640f475c8f0f0abe2ca485e84d3200117ae9228067240217ac7eb8eed1d3a3f543dc855f106e17c418e8bfd1fa517ae9228067240217ac5f38ebd165242f426990048bd74914033920100762ca434890a3210a42e432f8b0f235e39cc2f58efa961f3afc80385eb89a6316a279d24500ce13cc2f58af58036359a2f5c4f30bd62bc600d8d6a8bd713cc54a8b2b248a019c23884f323921274361865f007622fc43e89c515e212f4181854908ae236419085eb1dfd2bc6348908520e641dc576832101c6236410785491bb642cc6e04aed8862363a54ac01b1a5d271600d8d6c89e7491403384710d862cac2798a951fea415432b89c4952b143c5ba8a9515e22c3c57a44f3965611c427989c50c9e194c7fc49c58036351c67184d3138923fe10780e289e7143c576850f214642e427988ff09792dd65ba80d509a6405c4498f0096eb3b1c4498e74965711c43618b298076254632f88df8c3632522c3c8df1fad11c60e986c3248a2af42c393b107620bb40dd85c1002a182425e8303012a11c459445878d8620fc01d865f17b22e6c21f858712a216a42d280950f4e380c31f81b68fef1fdc7ab4af59d46195c7634af19fde195c8284aed8c9e194c7538ff1161e3f2256fd1310c8d2a5680b86571f8513ce00a924484c3187c2794067807611cc130806715e513ce27983ce94b717d42fc850080cb143c0324a2f8c362f424e2c69b01aa0f946b840678136019c0db49878c3a08ac345495182ba147e28f85868bd7296c00d874519e5147e01d85ef08e22dd20aec5eb0be6147c51740d38d2605740698f270d26057453940d394a61a4c0694949807a0cec17689d3037209449b64935a18618a2486c7f51bd91e0617689d31702419c95b82a28e070bb449a89d281a7127457a849d15be034c0fc8f3681a712740698f5115be3d4c3818e0d0f023b3c2ae89c512a11e069e687808e0712740698f510ca22b7c7a98e7f0e063d0c2698d9b0f022a5476747818cba1b9c8b2833f11e20b6c576872386be2b62381c0d315be127473f83b31ea219443738f53107e366c6cb861b0f2626cc767855d0be23d646d9802b0f4a0c742648703121a2052069cadf15ae127456f8f370e4638341208653035e034c7934723893a3cdc3298adf1ea639fc3918f4309a643c484e88648e47127456f8f531cfe06bc7938f370ca6441457885490be23d644a4872305da270c12581b50f02261c2274af180762f6256fc7f7093a2bd23fbc49d1ea63d743278e7f15be3d0c269921b0fee) (ReplayFast.packedGroup 6 0xbb480a8abd064910c632986591ab90f4e17683d28307060c0a0801f20f50f4e4a08313150d060e0a087050862060c47c83d304822f421e9cc6d07071b9c749432595420c941d8418387061abc2b381828707199453a8b0f070629820c1c61b143e10fc000834707a6179c0c18ab68d5f1b7430f8bc68863366c38281410862490400f905b10ce26cc06d801b229232fa218c70502821abc00f8e351cce194c52484311b051abe47c8705126e185486984710766050432f843f060a1abc0008d7507ad24de382817d0766186c32f843f02aa183c49b86dd0d5e1c6400085af07ad1c166cd906b028249040a08705195a05f443388f9803e0502382c1410e0a07e49208141003e219e00d8cc519960ebc65f470595ae1c12367ccbd1aa2352c8328d568bbb0c8408f41ad835a195485a41ad9ac6195c6964141828238e40d68e2902fa3944122c65704830bb40dc81bb037a08d436741ada0d6366c7258e4f035a394432782411c520bb489c8d8113ca248c7228e9b1bf5090672581ad1ca2193c7278e47048239142ad869111b2428418e82ed05460ab452e4241808217746568950835b1b9c0fc8e2920fa21244e18245063a30ca0a0c95b1b3609042b38141200e0bb483581bb03723ef411a81bd0cae1b3a0a0c14105da2c4483585c10c1218540d69203247227c410486c70f7a2414344844d183506b630481ad0707185421f8382828341ac17688a5202a09340dd81b9140a08d40de814124061b3c048d2031fae3f547e58fcf1fa6156c42880590be2108c1f180911d39050617685c10c1206ec4f288a5087e28bc56188f9083a106498e81410002208c5fa8866943f0ecc73886ae89bf137c55d4773863a0a8a192c3251ecd1b3e348907921423eda2c7c6570642157c897424192b6159c1208a1f24021b3c8008fd105da2af40dd92c513e24d94135820f243e163c1bd8dcd10ce14e408682a317d63c5a367c5670d9e287c3b9920120ca2bd47e54a1f8482239e1768abd03764b140dc8251128229ac9b682a3007a0afc59446cf8ace1b3c9008c8e8ee748047eb8af520791b3e65682419b36159c3b98241200e40047fd90651ff909063b9856711ce090481790292036031c7e64241a4021e34300906d1a0a090480f8fd10ab60bb445291391b9a003446b42418fea41947e582410d9e10dc50f8dc69a0b3f5c81e90250d9e4bcc6e989231e29239e3b9856711ce40bc814901b205a118c8b1862923f608d4330871091cf159c3b98cb51286239a667c64f0caa407a65ad03d204a458c208c54923f6104419d803d05da05ac9b681b88ee7159c499877311bf005c6aa47738e0a48043c690731092420c46f8a4902aa0bb43b990311b9a35448758fd08ee71e6421f861b0f721dc43b98549063a2f64151800108660f5a46fcfd7207a1b3c5248dd28e0b19b4020929f0d5e237c382833b1afd32b694f8041137a0bb455e81b9086b25049b641558f4e2b0c0aa43838cb610d41c14c95a1fa460432b8f62990b19548a44c63a1ea39643278e5688e311c471886571cd111c6329864f1c6d0c7e18f847098b70ecc1f44c49807e4d32617c00d08a220241a34c0b8cae35da130c3f904c1300e016888285f3006c88e40d981b20be25fec20922d91abe35789f297cf10fc277463587d618d2357c84f15021b2c36386af21cd2f4600d8cb8978f0ed45d6c6650c1d2e0600d8cc696eb006c65f4b4b8036332a594c1bb150e07d408685ed0a724dfa1c1c383037513062be84c0961f19940d6489d8766227257fc6d11235250e2ad894289831b6c2609274877b01041de4af1802e355a576c4d3242242f221ac6c717a1084621a8210954b193c3288d62952b003430d9188944300340244a1f9246036a508c43f22bd283e6a58985802e39124a1c01722c63542473c0171a9521c62b084f282531584094485581a63d5a418c13b20ad03ce0798fd284ef197c1db86db04ed20865878fca901f427420e4415882a2a6c48f40678ace019a2e7c87114b102ce05990ac8b2b157478d44f78be646aa238c9431f7d0d362a4854e863f1964329900a80e3197436c802b0f4a01c427b4213a6f2409a0cac20f1bb9055622781950f4d03ce00d8d3481af2c548ac80e280cf286c10980d701e6019c06d815517ca0c7c1a68fcd1fce2bbc7ec434d863e284442a83211b360d348148dc923f62084816434d8642366c1a6859508e221a22cacddd1656377a238c7f523d10d369758dd4863f28447f6885508623782109c0f317ca11c2094caff0b29019e07980d702aa491403384710426491403383b50b3a28442e781290fa20c8418f9029069a372218fc431181504a65768eee81e72f9450d8d9b01ae0c7c079815502520fec40780db0abe20c4552885514360fec507483194360fec6cd8893143e215450d83fb1309203e079815501ae286c094831f07f6036c40791fb11864654820480f9436203c418885594421672418ca1b07f6366c418431f81e6035c0aa92450012019c6cd8a1b0252215418f855f11ce2a549008aa59faa3f4446c88c3063a0dc47e94a95954a2a52473c55f1b360c84473913d1b9a23646e848e78642195c473431f863e195c57884311b192bc632b84310036327242aca1b10aa49140338a1b00122ca457892009653366c59484311ba52ca600d8d7d05da)))) (q (q (ReplayFast.packedGroup 6 0x1a161d38b151fc518fe00c8d3889f7007465f44758042480a0add19f024b24fc561840281cb056c4878623035200441d982c308ea444408388a9024a03920adc02102b507f622383f70695056e0ad8a8a82f313ec2938c4722fa0a0c16881fd0d0a05e20adc147121e0f4c31180111a060b0c0bf8b69034e0824116822b0e320ba4151831d06f61abc96d815b180a1714264863f07f607bc42b889f004247ec3d8463f971a18fc3d347b1896a40bc785902d266240a2321c2c3101d16162ad87fa88eb188c00887b083b700746f8417387a618541d9865b26a63004363864307ee0fe42ff858508ea05cc51a80ff03b62ba23d8c7b115a5203e9e982a8901341cc83b8c6501c63222357c2c306621aba3d8c98322210cd610a833507611e0631185568ee700848204741800246ea21ac3b308691c7e30b8c9a8e0b17e449444e98f6213a2381c65d23f11b5e12691208d9f1b8c4a646af828e4b22335c49d10a9170632f89e88b631b5c8c7458fa17e1b7a2c3c03f15cd154e2fa88d48a830edc877451394360932073c00901cd13e60338f2a828f07640a3443d89ce10f2044c1870111019e033824c88e3194c82541618c9e05820bcc54102f110d601b8a16882313546324245848a2aba1e9c61b089a13e441d407b8cc201ea1abd369067a36ca03dc61b001a00cc22886ed04460f5c03d868f0b620d5c38c43bd8dc6052a192c46f0d8e18443328c370de615049a4843b23820bea15ac3b70db60ad2138c43f0d8e20245408001068d09ae3358ec2849b02245578089048b007c289424186e23d620facbd11c5106d637489cc832b495c32f8a8f0c3610fc0008347127e2b0c4ef4141919a154a044ca53011206540a08e5305da06d40fa8e5b117a159c0dc81bb1c5a471473081bd046a3f148f441f59b36397c176845d03ea39844ee862883eb0bb437389c325fa0c740fa8e2c836b05040ca8e468283007c0ca81b5032a02240a087130ace406c81782ed0caa0914814906b202a09342e081b903763f34502860d037a08d44f883bd2056083c56e8dc904820fa41928eb5204e136486b83d2848308d41204245a05e195460f916108223f32120c74101b506561208567032a0504122826b10ce366c2ad865505da488c4618df3277639aa135c5c904d6161c6d7871e84d717249218e68848b09040ca808916e909060ca85671ca209041228e28848306546cd8e4f028202242b38e451ca2156c32a906b1c96236491188c3063a37ac1b88e4c832b007c6cd81410112065412082710ace1964821847105da22942ad920b18e247742e080db08463744304860d07d2153c75e4241832a02246cd914a832b007c1208141011206542b382712406163c13582ed202a09342e081b9037627c4502860d037a08d4104820f077a2b7444f843509a20f0c21182450f7a40da21ac4351b9e156c1f48bb11d7509ae2c780db05da405412681b9037628140de8235077a227c8a2826a8b1f091481243d389be47d43de43bd908e215c0c6858f03e109c691c8241803e41ac0ca8d9b11bd0656044819511ce159c1fd8c8e832b1c0c3898141011207e43678195196a1e3485189431092242480e901f07e6072c44780590f7222941568d87204106566678cb481130224120801f04e206540448567205e195c33282ed114a27c40dd8209041e3724181844526110c966a6937903960164738902a84e302240ca801f077a3f32120d07b1c8d07d632983d320f9065604481951cb607d43578e2c832b007c0ca41b59b3640b20cac089036a079c2b391c704820bb43c089f108820652120c1b50ace02248e38af4836b07d47e68089828206d42b3808904821c143b9880f09a2219c32b8c6705da366c0dc920b1cca06f47028325199209c46f948679b3639ba407c2ed1b3640541268a051cd51dce28787730c6e332c32b87da8ee7091438fcb111cd91c163828d9b20d638d2382c7050c6e41ac65c470585da4054835824d140a38ca2c3d06b1c6d090600f80898ace06d43328141011239441de8e290cae0bb480a824d037228140de8e4d241637ec01f887b1092262c1a48d81088237aa044c567036a050412086650112161c00b8d570cae0bb40dd81b9046a06f4677803f1f8a21ea2c7c2ad0ee5161e00b82ed202a09345028d52886b2c448204089886a134400b8d570642157c58a910d113602249254471962240fa21ac26b0dba22945e3426b8b1e4102120c1b5077a48e20dac1b5003e2d6c1358567036a007c120426b836a09ac0fa8bd084d7007c0dacd9b036909060f3847115e906d62b381b5208640ec176864f0482079c96281bb13e209ac107837b1ba20a8c22092b6848307d47ea41b58ace06d40f3920104810f4e2c39078836b159c0a084350dba0f4c7e8898923264e2415d81b487a71b74176898923264eec15582bb07a606d49008fd71dda3a743c6803f126a161e424871e836b25240da43d3863a043c2c381b585da010494f83d3134e06d221ac56702821c147e88949086a3c3a382c141086a0bb46fc81bb0c1208d40fa92011fae3f4c776862909a200fc22b880e886b043c21a92011fae482c7e941f585da06e44e98041253e25249b681f5150d1abe3298af483eb07d44a0443580824a7c4de82ed150e06e40fa8434830719b455a41418306050447c90e2864b) (ReplayFast.packedGroup 6 0x2acc852472f842a075c949415782ae07ae37483b703d50a36146935482af3c645b2815700422dc43da801911be1ba41db802d1946354c66b817f1602188416288551886352c18e865912ea15240f088e70e5e313473c48e7960649523dac157004200645b888df005a1ba41db8ca319ae13649748d510ca626749ea8e271a951cbe30b918a82af3c640108b0b00421cbc9b188e7047a237c01681a900321a4c6518d5319ae04ec16281570b56310c6aa87b507161ee450448e78352006437483b71aa6354458082c518860de41a183a507460d5461a8c0103c51cbe5b8872f22aa4d8a397d3630032237c0168ca319ae35444ce82a1084610a45798d4a8b571474838434b808641620ffc031001616ac19d821b14ae4ccc95481ff07020ec20b9c00b121e0d2c0b945078666239a05dc0bb0e5e141a47cd1b703c102ce017800b044a02cc1d848ed9d0e4dca473c2e91889237e1db8af71339235e8398601110e2b743b144c1807e130246acccd22a632c23d3c973087e179c5c683d70a02291c2fa88230f52100c9f38c170f4d22c62398af3174a1c144e5412580260492454c55b22b5049621f85e704e22e3409283d688eb11d471444c18cbe130244ac6d90cba4b92447c65f087e241a43dc0130091219e26c8c6690ab000463b484588522112426ca431aa121162698ba70b0920ee2bd8c0689ff0cdc27f48218cae196476242a1a0d21364150480f9d4e195474f44a39396128c20b43cb87ca0f2a072cea11a5e33c47f4402d805a0edc00780e50d5a00b45b98b5705864a0c1bc81a9001e185c298880f06860edc8a9899c901f0e941aa911a901344244988fbe8f9b117c8454335801e0ac2131c45f08c640020cfc32f11d901a600782c3033e01a210ec03d04b20cd20ffc21503460a240ff402d805a003c1618263033f3f0410e80330c06181430b8c3f033d098e016800f04c600b4034c06912da0b2600782c9130606923d8cbbb076205c41d546d5920a1b5446d85f525662aa22e8c5ed0b9a1742322c03917760cd21d5c039013e0eac04b4335840e0cd4101427f894a1912016c02d076a003c13f899c862b134418a46438cca496227dc01f1aad0f2e1f38d30805b003c0bf802c84fb181c0079136805b4ed4016414d845e1ec45bb402d8c3a09f4321814d09f600b41e544fba152053627d8643029a09f435687cd12d61f962ad8e8089f7190c0a6827d005b003c16181a7041210a432c82c3001e00b20a6c64304fa1f947a38657001e0b0c0d382090d5a13444048019029a13ea3f2c6ad133d190e13e800f0586069c10486ad0c8647146db8fd9085200b2321cf0704fa190c35687e51b7636e42e48db48fcb003c16181a7041210a43f286550ab6300c93247e58d5a18fa13ec02100b22dc20a6c2c3001e454c0a6860d04f91f3600c8cae8f63196c3638904829b287401b8879029a1e260b785828ec710a4571930e8de71b941db92e6805b00b434846d1843e32043e680068d5f1bcc9ce8c368d5b1874342c00f27c9190e00782c3112918f621488cc859b08940d142638c0e03920a3c1470c2e003c13187c90456068c0d381d70599098e60281470c2e003c131824f0c5708ac86f44818ca6230c2408a428bd7394c2688e3a8bb719643288f3c80b3176c010884500b1176e17e80588a8b382431583a682e7188c228822f183229a40b990fe86970d2c31e4475a2a63bb21e8c0e10da201f21a5c45116c50d06115899285fb1b9c32141b18d5a18541e8405980b2186c35641738f12078a0adc6b70d7a128423c4059876600440728058822f1f942ed8c0481cb02ac4ce405981ca0162048c02126c5016630d80110f96045c02c843f0bce056c5c6405982e6461c3e5817300b20fec08b90a321722c7c30d8011012207040d88341069611d406d86850abe132446b82fd1fbe26c47f044758766454a1a5c3fb0c020ecc2a2434183820fec78441b187f6186c0088e2b0aae2f22048c3fb0c3600441a0405988ea186c1d99353022e1f2c0b98b1f002202447f68fe51fb23fa47f581c100b20f8c1a584230b362efc8a98eee8123186c1d993530cb6045c0b98b1f002202441a081c10d22180485088b10a8a062c10481b1084621447f08fcb22a6224c64445459fc63f5c8a985eb1df10d067f885571fb5024658f87cb022e05cc30d83b326a6196c0088e2f03821a4485088b10122062c10481b10846214441041b18c360d041a540918382483c0484173822e06c40b9447182aa292c1d28718836310fc00885e70f96467c30d893f1586100c5c64173822e2c7c0b986af07f615140e08afb0f1a21340108dcd047a11c416a81b08a8b06a45a4854510da1e82357c173022e2c7c35791c50042409c57d8dc88d5f05cc08b8b1f08ea00843e5861b07664d4c00886af03822bec6e38dd31ba2373c3b188508d5f372c2c9901c82e705cc41f8c5b0d5e007472d8e6122aa37f2357c17307f6186c62d8011003a006465f8a15196505ce08b87cb1e2e114430d865b24da1b2427a84030fd5045e008811712e64ca408b87cb04e205cc010920082e7045c3e5801104e225cc624802100321e346ab8d51121a33ba08bc021151600849018b1b163e1abc08b8019194615146a841178f9605cc00c8ca3022e32f2357c7cb1e2e13246178c5b23f612d444f8bc116b1)) (q (ReplayFast.packedGroup 6 0xb401c8ac10da2080c18e87370026096c15b81a103b20c5c18592df0a9609bc28f8551003246b42ae8de48aa30064300889f01f614243ed88c51abd147e00c851e84df1fdc00c8d591ad209bc66d454b936e2dbc5a8801919aa35246a188851a8d0e1e19d8a92842b010410d866d16862f143888215070e0ec462c82dd22dd147e644851f08523272106c20d19a9149619d9333176e278228fcc8910a233f2267cbeb021a1e7c1eb4197867600f409a409381263c620a6c013111e053422d4093832e0eec049448393a2322c85e420d9a8a34ec5fb8d46832f065c162862101263bf418e8483041913369e285f32645120e36e8bc68903004c0bf445b8c4610fc0aa83d724d618e2208c01d003232c21c5c3b50cbe1b120f5c0211e39065e04881eb03ae065c1c58021003226746a88d5309024554677438b8026417a106c021003221320f5c093013a267404ac66511622e9457989790b4e025428f4197812649144ce41578d7e07aa0a6c03f01c904a60b58ef281cb197c30e801304e210fc0fe897307ae291c62a8c0c8127024c7838093005a3c14072814d0252024c31f84d302fe002c32a855b1522226c4439265192104a6049819681cb0394049802d013a04a437d8c650c7d0396049809d029a471401680e51f99024e016820d1e3e024c8f68129012608347aa82c50dba0e2c269817f16023bf4000831d06f21044949830b1642006464b8d630b22055a208c4110125055e0ab8c88841b024c0c3820d02fe008400c82e282af47940ab8b22841b024c0a6820d03ad104658082c51dfa0a861bc8b89045508360bf800b0042006465188451aad075e04e8ca0829b04a482f409383ae04a40168551012608346c8814d1d66208434d83e719b105360eb81290aa2024c016820d1b220534901902118be318481280450fb6230c150869b0b7214942a5848b1821053610681d70aa248940d483fb0c3a30645bb822f029a434415b81e2841b027409481d70aa2024c01688091ff63aac80684d50be2035447489b7201e14241069122812700b4049841100423aec3f28ebe882300849119362812700b42088ea9005a2f8c5f08eb11d5e011435384cd099e2144995848308b6024a353cc651d6110463b184d508223194803441189aa027432c841101aa42f44749019136e142400e82f1107a390a2a8c12903ae15447a381d702521544353899f0cae257c89d46a78252075c7aa8551805a1a9c3b98551237a008475f47738f021dcc422896a8f0319644af84d318ca494c4e846a7805a220435387638042400a353c4d518ca46821c5c09d215109be26c89d10852376c84b8ca683af02748e18129005a075c13790092036411c7608cf11ab109be04e802d071602745a0809d23861a9c3b1809d13222c6c867842304de33c46b387bf17551d8e04e834b89b21a6c9bc834b1ac9075e04e90a9005a02740eb838b80423ad20ebc129013a2d0404e91c303ae2b548678cf107151a9e04e8ad48afb185c15b81d903490e2e2148dc88697409c678901283af34fc7038ca68253004c0bf81291e0e075c094802d1e0a18fc32a855b003217c469a41d78252065e04e91868253004c0bf81970252004c1d981d720fe325a0ebc02d1e3e267c00983b303ae32248a98c9683af2c84190859109aa3d1a0cbc129032e006432c80130c460ecc016801d142a23520cbc0130cb20ecc0cb80191af600742f88df10aba454c6fb41978cb2004c3c04129813a42a404e91c30032004c1d9809d1ada00741a58cc122a633ca07ec32120ee221c8418128813b00b437488df013a065c0eb80fd06762d0c5db92850762085493b8bbb1339075e374833f146e15fc5a98a7d223d03f6374809d032e237c01680fd03ae15f401f929d27be29f41c58130847b055c94941d781fa00849018a8b013a075c1628c43066205fc00086e9032e237c5c4822b07624a4c14491e51339075e374809d032e237c1db802d16e24cdc3538dcf208240846a9903f0852173c8198c01207208f42db87b903ae3932353d3370dd20edc00e860115ba41b43538eb3204a352c8118e4509b2425c5a280df203a0c742a48c0111b2407a353c76312dd106e5a28169172103f604e862300260e3c374819711be00b424a8a7d17d6188c009838f056e1ba424a84e708362864223863901fa08aa20dc0130c460e3c15b86e9092a138427384b90a36447c2ff8331088e08ac31c40fda50a0ba407e438b8afa4a740f091410cca00fc374805f01ea2c0447c8f030fc611fc20d41eb847a1a9a0ebc0df168a15243f04197857a2fca0abc19703ae2fcc1d8409d82ae268c0f5802102ae004c311838f055a1ba424a84c902fe237c016809d1e223f4c8208ebb1b9e0c8440a801d0ac239349229020813b00840ab80130c460e3c15686e9092a132446f81a9102e3bb478a86570716027478680610dbe3c4a40bc1570dd20e2c01081570026188c1c782ad0dd2125426488df005a06a4901809d0dbe239c40b8eb700c23af2473cdcb00c2374242ac56106422052358c6e90d611ed611390d08ba3174428c409d8dd202741c5c623076e2fea1a5c56123d229c43fa842301c603061048638813b004c311838f056e0af437483b703fa30041a0839f250a03043da834b188a0e0404e434b8716027604e834a8f6b188c009849509ce) (q (ReplayFast.packedGroup 6 0xac7d4454f92023e522a5c0171c3914be74784c180220ecc055847b95f2386a1d5c01b17f10dbe3008add06dd0dce7ce802b1f410d26020884f173610e492b88f5132908e674781f7803633420f3cf9f003634920edcb1d035731e470d40798e2a170422284bd060616a4047807882cf3a3c2a78f9c82c32c9c7c341578282193c5988f9a82833e8400d8d26819f005c710409f9d2e193c8d38e20810b1044010809f010a050400c80cf15da110466b40cf8032033c3c6415388e6093c35c4141810a10440108141003241cc47b878d02a611ec104899d0cbe0c0c222895d0c32115c34581571aa1054e00e878d0fea180441583ad08f6083c6e48dd31b02197c260803b26de36342a48ded064210dc08f8dcd046a057c2398372828300842088085028211043c68849075a054c00c899d1aa602446aa81eb060625741a484571aa206ac3144153875a079c01681f713390506208878d00420064067c47b041e328a042c0212276027c0108411010a314c067878d095a0eb40f3847b041205049dd82c706e20de40a884c913a242f4211839725550546004839302a603b20a0c3ad0122488c0f54085813e008420881411636033c37583ad005a021400c8151003a109436f816101b6024483990830f1a1fd4300882b0642158421b811d106e047c3ba82390b96059a0b0c3ad133a02445cb8d55013205846a84141813e104401080cf075a164c6e48dd317661b7c0a88dd1084a05040b0ca4325de0582067c0cf1e4200646a98019075a3284461855b1aad050637483b704f20502067cb4d0dd214bc00c801d22760edc3c687f508f6082483990830c0241b441588190d220eb401680cf0b3a0fa40ed8c5d01b645542cd83210ac20eac72540cf876e152c600899d075a00b401781eb0122354415784d9019e037c06d8a4302720c7443c454b83d618b46a7452f8dd20eb42978dc705b64092297c01904f2328a1d5c42307561dd2295c4d10076190a0a9c1530685145e0168a7289e3215c423820f118e21a2042c2c709e20212274d3d70c820bac3ee446da112426204fc09f133905060a08dcc8557111c54d409f813e417a0b8c86b055603fc41e8171068510c64ab83b08633382c5f74181821a20d428b8732813f027c18c8411107e10c4010896f03020eb404a441b821a106a218c059076600840f583ad12de0064790809107aa21c467743d582d205743c493c483ef30b45ed81f708610c6618c8411075a16c4371805903ce30b41788bdb245a0b0496d834309b61cd4086431980b2079c016831907aa0eb46168bdb08630d4c88943d58dc601640f3802d0cd630b41788bdb06a60b4c34a928c8633016401681f7985a2f6c0b483531e75027e0fb8319013e417a142c03b2456159417d40df8ac20c844538ca9086d02d62a480de813300bc36d8cab02d20c1c28d85150bfe02d404c409f8822495c1d686db076e079c04f8c0103ce0eb404f805914421b6c0b78e82813f2b249ee85cd0116187c27680590db60a142188589079a17cc27487e308ee16a45c48707021a0f5426d83430762311434680f5050e027a218c61f09da32ac28a85cd0bfe1c1454d428595924f742e6861f09da1b6c1db8e8313c645fc3078671050a39dc2958416882300b458f41f783ee417a1d5c65b237d07de00c8059107e0eac3c68849004207ac0fb8ca2875700b49a0416f806e037c0b4816f0ad20c1c25c85150bfe026423687052792207c04f83cf26c2180c35a43818c262eb2193c3b70b390c6636f905f00b210f442c8a7909c248aa15bc655262d076631082cb03b20682094c767025105464e8815114e10a5e0b483aa843714242a484cc83af156c78d417d8c1218143f440b38c46002c60c822f121e11443f5865d15fd02763038af681270edc57b402d805a06a404e80930dce187432e804b01660cf42a5821f1582303c8818c3b07020c2c144825904d9012e162804b090246cc000817e80971b9c16287a5232200ac8f689030c3a36cc199832702fa13fc5f7804b112a2e4a0becad306321f0a059c09301661b9c1c5414f87621b2c4c340b39e32086c5bb82b7057a002c049861d0b7216840eb821b16ee0adc15e822f1832053c0be861d012600b40d48b0508620e7c14b80b321fe108c6f4852f192e45cc20845a184362ddc15b82bd0016024c30e85a10b73147c1a045a1829e086c60c809322ca06240188b7703522c1414a8a4f1339086e78c817d005a053c0eb821b0042006482f8f21247a4324651905319dd086e10d809288630064218414f9e32024c32e861d0b42002c5bb82bd056e053c36385b90681053e60c8b77056e0af4049802d03522c141cf814f016626720a7c14f133918fe15b88aa8b730ccc3e4912b220516860be802d03ae008400c905f1e42328c86485a082fb05f40494551856e14c4153454b857a2fc2166c00b059909be1378cd28a3f0ccc174910286d315741e2421b805a086a137c01b1d39086e84c899c8127086c16286dd012609bc397821f25262fc477e81d912f509be10d86dd01260b144d4421b8126087c330861d070e09bc0209299047e086c1b4828d03422a2418b830b150d0a3630e82b7051a24121b4c0410436087c94c861d0cc20c041238bbb056e06840ec89a906d21d0c46d89ce84df2674049821f0cc20e1c30e80a5013a) (ReplayFast.packedGroup 6 0x12ce001802d0c9a1d0c8fb821f043a16fc7d64147828e12ca094c00b001e089c116812904551d0e01681ad0d5e00b40d686590b75032e00d922680e3032c2238070807b00dc01e803f000a000408781ad0e86006c4c24743835a196400b801b08e90dde00d9202861718743a14003a5ae000c01e8037007e00b41bb82e482bb0c4c18b81a4800700b40d68003039e0c2c18b934302ba12cc9a1802d043e16fc40a47339f6a19547d1415d82ba457c211896100060c2c18b81cf005a0ac400780fb0a12207c08781ad00361cca0aec00306160c5c9a181cf005a057400791a31045057600181cf005a0c2c18b934302ba2084411c78b0cae3a5a410c88f268600b40d6864d043e46e407b80fb040a308c2848121127230e428a842323de207e0d6801b13ae3e5a40bc1ad00363e820aec00306160c5c9a181cf07520e74016826d011a1e2c10f9298811b194c32b8fba800718740168c19102e0574001888f15721e2c3298657011a3eec4588e96811b06b432689610b0244648af8a03179e110c0b4816d011a17fc08580cf064b0ed40d683250ea20ffc2818f91135a26e452a478b835a16ee00d8f768007205c0168ab90006041e7c285bb1ef1000e0d6802d1832205c55c83a90006041c259c01705cb385c32c8e1c84cf478c7bd4265802e416a0aec00f15f9041e1e48a9f149d000e40b8c1907460ea41ce861d0c9a099413381690966041c9a182e50a62000c00792e502ba2d12083cc19096605a41d1861d0c9a041c1898b45034a000c9728c4d02bb1e2c0ae48178c9a087c1c34815835a200600b880090133e8432a8f949003387432a8e248fef004c8d147e5835a0cbc18087e3803611ea3f0c513008227623c4c9c5002e38a2166c00b0c4229044c682cc8e7f06b4357c01b1f29193e016873e86ef005c0d6432f803206b212cc01b035909268a88a0b17ed078e1978205040e088412c41ad8f1206b412481e318e6346a0d6c249035a144c1bb89fb04aa472c45e9351181e0a743a042cb83e6144a124c2cb0d5e1e240d681e31a4e193c1248d2085971abc0d681e30c9a019c0f9cc4b0082472c10f861d253208fc0f987e10a22073c0d082cb0da91f8630e821f11ba2aa2357c1e3035a193450983110fc21abc885821f0c3a0a360d0929305191f863c48a5317fe0c040d647dd927228ca3e9c43f09c239da3c4c02d0f1226723e7cd3b00b2335a357c6af0c9e1e2463486af0c9e06b42898d20822f0dfc08b4789835a144c3c487cf06022a0c69047cf8d5e19540d685131e42346a357c1ad0a261aba3c4c1ad0a26193c357c1e31aae0084693434d97b210fc1a642a9a532163411f425780721cdc103825705510dde0f18aa5235a19546bb426ba5ae312c1958eea849303ac5ff41af805a06ba069c0d31e5d078e0d68ad703c61e240d6821f0c3a29a40008de683c70ddc3c481ad0c9a1f3c357826b043e187460780010346092412c81e30f5637fa357c78906ee1aba3e7c33d03590dde3c481ad0c9a312c1bb87cf06562b2a3e7c789039e06b410f861d16fa06821bbc1ad0f1200041bb81cf19010dde0d6878918960cac60781ad1896094412a88eb07610cae19583768f3f087c49546af805a1aba3c4c79f0f1206b428986ae8f131e243cfc1ad0f3e1cfe1d68b99048909ae4e4873f073e09aa3dfc6e50f7e3c0c26247bf8dca13145638f4b2571011e02389c115091e7e0d6879f067a2f5c3df8cb68f93147c4a247bf963a1e7e4fd824c8f130eb49d946af9a36194469044fb893a48a21cac573098906b60d68395005a06bc1d68d07035a0e5401683ad0cb234021cac395279606b21cac657012206b60d6839509f6019c12693d5035a0e5427d824d138a1e7a27dc7890f3e13ec3c4864d0c3a06b41da8395168e4b5c5e38e710d5e1ba409287c30cae35cc6be8d7b1aae35b49db8d48824b187409244fb8f12193430e81ad076a0e545a392d703a21e7c4e28bc71ce21ba43df822b131e0af447187c30cae13ec66547c39a6e34c46958d351a5e4edc69447bf8f3e0e543e790748f3f47343298c0a8f13187486981ac8f031b9c28f89c323260d4c4c741ad872a159c0d64773a20a321a3b1c2f304551d0e4c7822b14611cd630e87fd001e18ae51690150c551cbe5298066872b345432c83951a3515a626484d10ad11b46372927d09850e563688d150e5e0e52399cf8714223b7a1cac6571a4e3464674839517f11cbe39787330da234541da86571a4e1d446918d190a562fe2399cd171a321b4421f8af317f11cbe68a86d10e0a347468a86571a4e4f545fc47058cae3e847cb880118824f544fa84c91b4a14cc86e86571f4215ec326861d0c32258c1228f9d159a0df45d08e8e8df71324268802b1f011b4668a86531a411ad60058ae48d4f00dc04d469580262904115849111c60b3c4c7467380ce3c8a08bc1170fa6301228cc4d50a3105760ae93c48ccb140496c88230831190e8a98ce88c07006c68f42018a3e08044a2432f86460cbc39f45cba4060eb47a844cb805a3cdc1d68fd686730f9428790a30c0223a485c887f15ba007c26584b707c20ce41df40eb84b603ac4bc45c18cae021228cc2af0ce62fda275cb3724ce13ac28c85fe8b73107c575841c8a33247c28c45b19f3629ec7bb45a9a0ba107a2d0c01b1f2d164e00d8f868ad3))))) (q (q (q (ReplayFast.packedGroup 6 0x193412881e30a260b24007924f15ca312c10f80a70daa069a0f1c00304a206b40f186590ca208720f1c00303c6094639782c9001e055a0f1c03d0197078c0d640a798961c9c1958251181d016e02d861b0766462c01e80cb035a029c0f140cb85ea0c94053c0cb014e004c02d878119010c963288659043a06b217ac38300b5032e0538013065e0ecc0658659035a006c3f180ab1eed032e0d6803d0d5d029e19780a7089a111c02d82cb0c360ecc01e8067035a462c06542cba7c21454368405b835a006402d803d0595016e397861b007a004c17a808f045a069c1a9805b04ab095460742f580262b940538447007a0fec640910f135610cc1af80a9131e100c179881285c33ca432c8f2283f73e5432c8f76814f00f419781fb014e0fec7d68b610a25029e197803d014e1cbc0fd82ca814f07ec19783b3007a2d8400980a7020d0b2e0d68237803620220fdc61b0766462c4d1832f007a06b40fd823700ce0ca47bc8b99069908de0d6803d05ea078a0fdc9a3065e06b432c865103f60bd410ec01b1fa107ee3288659007a06b4033846d019f2e6406741e3803648f47e54177883212ec33241578c3a18aa053c61d011e4ba41168b78813f1934033808f0c3a08b4347403d807a029c04f817715e6055a0c7c5150a4505de0d6801b02ee027c01e8445012a12b44e280a7000606b400c8b670e0a3dda0bbc0a7007a055e0d6801b002e47fa04fc03d014e027c0d6415387f211c2053c03d014e054c197815682a71934165410b80321f8a068c64d05ba078a053c64d0fc21f9201ecad70ace00f2047ca2d202a0ec4170818e80d7393c72686311c9100f60d7803d043a06b201ec1af035a00f401d87e2807b06b40d785bb0e2e06bc0d6803d174a1f8a01ec06b02a600f40fd808f035a108c1da8751035e152411b801b01473e5c8638f9c811f01ac0a9803d03f60ed4001864d0f7a2bcc20e841f0b460cb449c860f0716077c047868d08021aac3c881210146042c08480d11ded028e035815303f606bc001832501ee0a748d5872501d1023e0d687bd02a6000c326841d083e0cb41c581df15e609142d189390a420ed4307846f03f60ffc3a88693035e1d943d586750ef21d3435b808f16fe0f4c29c8325001223341b2820f137e209405389c10146122c2cc817713690f4e39580ff061a042416988ca83f7186c21f844f07ae3a4c000877d17b100f60358153007a0f4c427800103f50f4e0358153076a1d4401e800307a615dc2b584fd0a7e14cc2108af30e5510860358153000600f41e98549099206bc21181ad046e43142d043d3876a1d445d293e7088613f42f6853f0a661caa01ec1ad035e00f2196c6050c9a1d1c8e941538c9a15ec37285fd158e1314456846f08d24ae499d868c80d701ac01d8153052e09320fdc43f0c360f5c2f38aa313421e9c1e98acd127215dc3c192d31586121a0a9c06b007607ea035cc7700d6089c0338421044e0a4c3298067035e0cb403381af0c9a054c2df408d8b4206b2035cc77035e06b404683bb00ce1f8c0d78c770776019c03584730ca61e2a239c3bb00ce0cb2210c1af0f15023614b808c865b09647cd42978dce147c127c63f045508de2c981ac83730b843b1418fa02a263c0dc408d932e08ca035c3b50c9a2bcc23986830cfe1084307403d88e61f8a001c003007a063c01f808d0b0208dc8b4806b0466315c196813480d700f40c7808d22be01ac001803f02520a1c52781fa811b06b400c81ad011a000c09487e2814706b400d8e1b0146369206ec43b0fb902360c7800302520374046806d031f06b400c80030252063c1228f290cb2194479182971e5d063e0018129007a082412784b3020e3de437388f1067e259c28f8bb7055a3dec705818f134236844238f7515ba1bec8b344b3835a000c094864d26d21c447d6825b10010a5e01e82230c9a096c14b434d802e1b5a127c6590e7d07ee0d785be813f006c900403d800600f404f885d03f604a4046c32f011907ee001803d013e217401f81ad0c9a0374122824d228212cc00d83b51ce206b43268f771f9a3f4c12781fb1f7a186c02c834d04dd07ee0df84d107e607ec2fd8ead1fa9093e32691771f9e093c30744b3813e000c06e824d10ba195c12c92131f4103764ae88b0813f00f404f83fb136603741d6847f865211b67bf8f788653194c32c8fa681bb000c27d409f807a000c06e8245013e325206ec329075a0372194c1ad000600f409482b18032041a127c7bd0c9a18446ff85b30d8e1b8c36e84df120a306a094c6c30499037601e8003035a26cc37388f112ce147c8488267184a268406e86591f123eac7d486371f2903760d68f751f063e0431b8f76813f147c19f88f10c9a00dc2369089143a21e44a280dd049e1b2c00386b70ef216d201ec64d070d000e3268003013e00f410f8328807b00f44d9809e807b00f402dc259240500f604f864d007a07cc259403d807a027c1da8a3d05620eec001864d0b0244640948a03179e05a40b6816b08fe1934516876707621eac94a86ab00b512ce04f81ad0966195c12c8645138a005c72846458cae194c81e44b3813e09640d687892401027e259809f077622c401685bf8fc606b204fc003013e06b4016821d8b7606b4329801b1f35023604691ce813f00b432691f7043e191410e85bf013d) (ReplayFast.packedGroup 6 0x43548714071a1c62d6c126801304aa044c34a833300e10956001824d0a1e35d4009861d11fa02a421f83e304aa14b472a42558006180439d90a3117e21fc47988b507c2239434c862e84a3435412641578cba093430e90f7233a48745ad83b307fe049c1288cbb1c76055c22e898084a3000c1d983ff024e388c4c0845d103a32fc84b84c90bd608de0158112843b4284100c0030d2107ee44f8add106507e6001860083eb000c4704159963205620f1c61110bd06b61d89261140905660ac8c92833f1ba42768ac927ba0fdc383855317e905660c8824d25ae05640e8861715be067c3248535094a43541fe419f94ca233c3af419199261bf412681910026188c1c782ad0dd2125426481590226067c00188ec833f000c12681910026188c1c786e9092a1324156815905f1064663a81ab049a05640898191033e4a0c16181ad1c46000c00d869b09b232c20d6d0e30321067e63a82ed035506460018c7503560564089824d0dd201741db8e391ca239240c882d505de393c24787b925d2392a0c8c1590226093494182ad058632f46f584d90d2e366c7274159849a05648798b00830b1b6c4e64159800605640d580851c5231fc0accc7d0499055e1f383eb1c7902ce0598b7718321fac228822f07a23c5a0a3c43f109e2a0424d85b882272e04726410783a2312c10f866118762d7442581a081b3036445040cf8006432a066c00309b2422c1ed869a8193000c18e8c43188a0ab416a86f50ed6123a053c00310cd0176046805d049a06aa04fc709055a2ff4612405d811a06ac30e8c1300ba187406680cf03ea437499680030dca027c71c8d8111ae391204fc6e50036330c65d8cbf0d423312035c003197a38e484b8e4880bb000c30e80cd013e033c37283b700163d7c57280070192041c1be805d27c2112c45f865d183208bc45a81bd0d16029c35f806a820f3d7c37280c90016041c52082cd021a2c32083cf5f0dca0324005861d019a033c73e851b0cba30641178453039a4e9448d40cf876e004c00380cf020e044c0c8910502b1044e3728013092a139c1658449170e44a456991d516f62c32083c7810921033e2a08042819b18742f140c98bda2eba053c01b1992331c6618c831975027e06c838c811b00b41d68244807b4b5c01e8c4b033d016e30e81a5034e08b44c7403d9896095460788eb09b9000e0d68019000603342df400380060edc04f80c9014e016c49580ab043e088c00a4003819a0cbc04680cd007a06b435780cd000606b400d80cf1dbd0346264802b1f21033e06680a700b606b400d8f871d1e06b400d855d019a027c06484d3218a10a492887e2819b027c064803d0006144c8e5808f13f609541a98740813f00f404f80cd04b23e5401681e2819b06b400d803d013e03344c281ac819b0324397808f007a22940678657013e029c02d81ad17aa28fc50381bd03a209647fd8eb3204a408c80e87ab019a408436c82cf116d033e01e809f04b23f2a04fc6590caa027c12c80cb89963dda04fc09f019200f40d688a521ba0dda04fc05b035a196404f801b1f79027e0d680a70cb21954064803d0006032c0678ef9101e157400c84d3218a041c21184290e5e023c04f8dbb0f5e1ecc9598b76819f000c32c81ad00363bb40d680cb00b6029c32c88fb00360064064855d218a108c067872f011e1eac04f40cf807a07ea065c659035a006c7e640c9807a032406780ca81930cbc053803d0c9a044c7d680d1065e044c01e80c91f59044e0fc803d035a19340c2801718c5033e3288655019e096481e40cf8ca219640d6821d014e033c32680d1867a4bf40788bdb05ba0a7c1c48ad8819f194432c81ad043a032630e8bde814f00f405380cf01920fec23f83ad005a176c79c86531ec1032619780d1019e055c053803d01923de46d3820f028d032606780a7007a041c068820902ae016c00186591eea3b6c6d081130c221b1c86e80c904ce16547c04113814e055c06786591b42016c7ba8429007a041c0688209035a051c7be801703960fcc52c82e510e622d431986bf01923e0459e84e91f0503460678157014e016c01e81ad01a2051c1978107022619647be8f751b4210a4570411380b600f40d68f891f4a0fcc0e58a25022621042648569116a00ac7d18fa910b22cf47d54147835a006401e80a7019e080435682e081a300f406780a7035a0344100832f028e0b82100cc95005a041a068c61102ae00f400180cf014e016c0c380db01a2196410083ad21ba3dd41338da10852157437d90c48403033c053832f1f09034601e80cf014e06b415883ad0e7d033e19780a7019e034432a881681a3029c02d803d1f12033c7d68157035a1934100892b00722f5c7ca822104321ec406886cf17120ae49418fab1f5218dc3994201819e00f40538814819f029c01e81ad019e2e642a540cf814e08040d68651019d055e0d68019035a029c01e823718d6055c32c80a7065e1e2a0abc1ad007a029c0ab801b03c7172c0fd4157807a029c0528742814f016c01e8003035a193445280a70012078c12887fd15ca08bc0ab8527063e099416486590ca23a948f08ff31fde0fcc58342c98c9a00f445280a703c6002412887fd02ae032a132c1ad007a193445280a703c6002412887fd02ae024c132425180ce0c9c12641e38fd2144a053c003114a)) (q (ReplayFast.packedGroup 6 0xafc0d087c7076201d40a4803101ce04c40b4828f0212076a073c40701ce158c07785d312aa0a743aa40ef8b4e160c077916481cf158c073816d0572052401885ad03420e5c3e38e0a82db0afc15c8149006200240b681a1214d05b607382c702da248c27e416d851e04240d580e7029200c400485f909ea1f642118a6301ce14f42998109051e06ac26480450a8e09f443a8887064a10847cb4109880e05740a480310012021402c8563032e10e40d089650f8e0c4c15682b9058e0ec403a84230212039c26485ad09fa14f429d8e0b02862b1414a8299048a192c60a8b2c8213158c203819708720c4c0a481a112ca00c43e382b9076201d421181090a9208ea084c44f00b206844b2803102921f1c15c83b1028602e4084800907fa02140cb82c7158a023414c829500ea23044698131053a05b423c873d0c16181c35c8647162628ac00c87c2889f06844b2803102921f1c15c8229076103be14e80ef12a901d60a48031001201d2189c031029206843e3896500120a9c405830d07620c4c03ac07505220e5a189c3930992108c1324217854e03bc4054197829200c49b4833b032e25542e985830b4a169c0738393072e0c4c15f82170a4a0ec4304886f0e2110e602c80851c010a3e0ae828f0499051e21c81468893007c0ac444589a60e0a221c4d1070510f62688264886708dc47781f9113e1c841e886f10ede12c2210c5491b4a2aac25e8fa10ab6153a20ec06b0a9d104e98d908f01c5103e10783fa8007000c8bc408580060212206c00309e10ffe00184128673000c19c436f80060dba1fdc00321350fe6001848287ef000c3e643f3800629321f5c0030b9d0d2e001834a87d3000c50a43dd800615121ebc003212d0f4e0018d9287a3000c246438d8006436a1c4c00310d10e0e0018e2686fb000c967437780061fba1b2c00312390d8e001891286bf000c912434d8006366219ec0030d350cbe0018b5e865b000c5cf432b80062462030c00300c10ca600187a0864b000c58b431f8006123a18bc00311250c5600192648617000c83c42f9800620da17ac0030fe10bce0018c7085df000c98042e58006319a170c00324bd0b2e00187da8593000c1ee42b780062322158c00318f50a9600188c284fb000c843427580063822138c0030b3d09a60018b9c84cf000c2f8426580062742131c00313f1097e00190bc84b3000c8454255800623a211dc00314e10676001819c844b000c85141f3800641ca0f7c003081907b6001840e839f000c3ba41cd80061dda0dcc0030d5106de00181ee82ef000c0f641558ab62a9c15b4147887a10fc32f861b24ae051c312817702aa1c641d2836312421a2a0bbc43f15e6076a0a3c1b70cbe10fc92b8be70c36054c0a381950002179c1eb8ab702ee2b0c2ea4153a4ae197c21f843d0076273c9928a810bfe054c3e941b7887e495c1388af30fc6347a0d9c00322990696007817e834318341f4419180061e320b5c00312bd0576005803102920b0c13e81a51016069c18b822506624eac15140838c160ed435e80d912e224b4041894e8257000c4174107800a497207fc2691f35036606c8f9508c63e6a06cc46508be3e9a056c0ad076a049c0d583b31f1208ec131897080e31274793406b80064522032c209019d016e1b5827513b5009e126802718fa044a021c65f03e5009e032805d00d6009c12680430cc207cc00d8003014a331464c8cbf08ba0674211842916c232ea021c00300ca017437580710342330c85188f31996009c662806b01b233243dc873b091e1c7416a850901fe03ec0218bc325620ffc65d8e231649010e12680b30026116c1db80070086187402d853103720bcc2488639034e09640e688db099e055c07c86090256131a02dc0130c3a03fc07d816b02ba0964267805a80e301943758027049a1874083824d03a203640d9406580d6009c038824d00ca435437580130c3a116c5ba907b0006155c5a5406580d6009c0c88065034232ea0d9c1b7157a2d749b2927315bd068600d806a80cb000c035802700e2428c30088f315ba41ec12683a107c6388c1f3864903a2332c39c90e100ca33220c8c0031cb6331418a8e3e82af18748da406b849a01ac0bd8dea829b0b0c173894a80d701ac126811185da2d72035c02701861bac12681911c8e055c26a8e5118ca39140a6806a804f009c4e9408f80060444318406b9c8e37ac71c84d300d5009e126808f039e095432d861d04be06cc4c7822b04ce238c0d392e503421b6c3d7868f0d121b2401391db17d216b485780fa8343093432d808f039e097c13381d1036607340de82551b36000c11588e30226187445f8691116a42140d082650c621afc34485110545099e126808f04be0af44c742659c92330c71e90d91bdd06867278df31cca245c720408f849a1874047822d057a0682047c08f04990966007861d0ffa08ac18581a284ab1cd41264251800645c211bc003117d055e126877300e31974126861d00e2391c0ab90f70766487471c823700d5055e038824d1c8e055c71c801304a20ab4152805a84a3000c0388e471c9e055c71c824d04a2392430e86851bd6012c43b811282af09341dc823700d648743c9407182ae01c483d825504b20f9c6644259800608dc34d4255846e035600180d4846f1324268823680e341ec91f824d00e2) (q (ReplayFast.packedGroup 6 0x39c7ce8b8901de07547bb40ef81ce3e740248f870c3201bc68c81870dd22e2407b80ef1f361a941c68f9881df101c36f8f9f0d263a6c0778ede81ef3e745c4861906e63e842718a790cba141c3d284531c161a3a077cf9b1f3e1ba44b381691f420c1c3dc85090a2a0f4416a927081cf0c9c68c8e8f055e20fc7c384d90047008c0fc403393d600cc79380e708f500ce01983b713d9039e1db80e7055e040474740e781ce20fc7c340e7806619f47d080e71d1e346420384d9212a3e6436f80630d4a1bb47cf8edf1f360c748ab40e7876e0402068c0bb166d031642c86ff09c2147468c93230fc502f600f802681430a944f5408d82d627ac01584c90591021e1388f2c810707cc11a907702ed01de2148ca280eb099412890c9042501ce02985191a49014e1d9915300223342023cd1f00c23492018ca5b152d001637389a126d2217419f803100122e548d28005010a0eb46ca875b1e720e0c79a40058062469419f8b9500ce002447882ad26d200147928f751b46087499a4005808e00c48d2833f172a019c51389eb10ba153c002800911e245941569369085218f46d480730f32014c59a40738dce19743ca879101ee1a1c1c2829307e9014e45d8224808f00c48d2833f172a019c0048a2713d64da442e854f11e20ab4373865d008e01dc03986110a921e543cc807509f23ebc5978d1c808f019c7928f751b464cd410788471086201c836907700a6102c9c580a108ae021c11a86a71c31001601891a5067e2e540338a27001223c4156936910ba1b9c32e8423008e020c2a789eb00ee3c947ba8da3266a083c03988470a92201c3cb835100aa04e4002407780ce4da442e854f11e20ab4373833f00e615243cb879506a200143cc813900ea13e403b8da8810702141d6875b04ca3cd203bc0751ef6083c556840c80eb134434e8b3480e7019c0f78883214201cc03a93351b520bcc6d1407580ce13e41798f2480e73dec1798f74808f21740188009066e0cfc373865d0c22233434186810cee1e543c885490ade1d3c478916506124f5c1c283b110ba002462791a5067e2e5403381df053608d402380c50119011e42e8c4f08464da42a781ef111a1fd420b82452716496a018c8f122ca0c24156885d067e19743b2810f01ce01cc30c861d0c22140c16980670e460e941ae835b00ee07742a48047008a00c403a868d084621e4046854f01a227ac077827d028a070c500407580620cfc33b807d10f21002023c8f122ca0c24039861d0cba1864169835b06ba039c0338503067e233403a8677008e00dc43c4047811a02f4068804680eb197407380730c3a019c03b88f122ca0c2430c82d30e460d6c9b4885d067e1a3419b874f17b60a7c84c939900e901ce32e80e711e24594184936910ba1b9c19f807300ee1c8c3c88385010603dc1ad83f505260b4c38184ff005503de3478689094226ba041d1650cba0cfc37388f1061201cc3918791070a424414f88f122ca0c2470580310dce19748448c2525ca17da039c08300e601da077c1ef04fa3e2c4418889116642e48ad8b351d19020e32e80e71206291401688f122ca0c2442e86e71366147c14b909900ee153c4f583b103561524077808322c63a541338fb081df0a2497281a281070ec432e814f0d964abc03a4073948a00b42bc865d11e24594184885d0dce00c40058c19045e26cc28f83b106824d9c5918295130e4a540398a4f0c1e1de409181ab02b611f404140778cba23c48b283090dce0cfc5e687970f2a0d444a387a90f560b4c30e822b000a1014018800b183204dc9b38289052a01dc5ed85df10ba1cb403a908908f1001619f8135026600142ef918b17b61f5a073c6e7067e19bc2bf87bf0f2903060ec86dd066208f40bf408b88460302024c18510f6022c92b81290091022e92b80490116041c15d82c1144213b448a8861003e056428a841a8117495c0458049809213b494e89150b9a039c3b28e83079a162425f92d48117015c276885909da4a744308a21020e0b0459c808b122a03bc72e8c4481df012427689150c3e1b6c8bf8799020e0aec94e854901ce218418e829d025a49c429a83cf0846073c485906d03dd015e2a780851f95012627686db009214d430f89150a6e1c1c1e7867114c1012608382bb09da4a7407387650db6218408684db0cf6012462280f702421cdc5e54049820e13b448a8b11253a173436d82bb10c2043426d80e70eca03bc51082c11672012443d808b0c3e0a7407a812f079a16241e3819f0c76154c02b4109810a3c6202bc2bb05821a944cd868d08ee2fb402b809b163a0562083c4ed253a245436d861f0e1e1c3494185530a6e175c187872905561d82073c0e713120ad2073c9a501ce0502077c61f09da105415a40e7812200841d68516818b002425140758cc61ae2004c563001211040cb400980120a3c0ae81490062031407382ad05720afc1638bbd0a9e068404287c71e723efc7ec8fdf076234b42688075037e4232073c44100620a3c00480c50a9e0c4c0428fbe818b01642de854e815b0ab4067400983420024073880b029200c44b287c7054e0c341d8400980122d3c0d08407032e039c1c980750b5a108c1d4839f101614fc26488f102120a3c0a4803100121cf410b81070a921d3c0628e0b02862b14145827d0159039e0a480310572) (ReplayFast.packedGroup 6 0x10c4884169858a1412077c0290a9e03bc598816901b62bbc0a08b99075505a600f8063035503be07783b7021b007c0d5801b0072001c0098d1681df0edc014854f003e006c0d58af706de327a021c549098d00a6077804315a2010c014875903b5034636d84e30e1a14dc261402980521ac2051c1a7187100a630280d101464e4c02181470c0a034405180e90c2227ac0b48191109204340cf84c30992099419e842313de069c104818b22a200a20d3ca33008219b4101926f0409067e0688515014503a62f984c5098e139484940d18ae225dc34f40a381a24dc43088043008231dc0a089eb02d206444248147021a271c17d8285147210ec2a48565123e091416c8a3309361c645ee84570d1a082410c80cf031645440518e99028a3a52051c0430a9218140208c770282028c26184c9067a010c43689e7028a3ee2051c2ad008212e405180e881a31844302804302d2051c0208c77028219b42cb85d1033e090c068851d167503462b286050bf2499c068419f808219b42cb85650a92181430885d118ee28e42fc9267166e132405d82650f6e108c17c8a33063a1acc0f441698086051c4f5810d1e4a271c6d1804118ee05040c881691d1a4f7c4b486e91426152418e82f90b1e4e4c7c98a390f723e3a0b4c849105a010c020866d22a20824102831d228225a48f38edc821b2b5c08680410cda087c10282030c3a0c44146410d81de2b44021c0430a2503be07784ad0086019a077c0411bce05041009085021a07e444f8a23044a2424077832306760c7433681f5099213444f58b670abe073c3cc86dd171205a474782c7277a1c3c38586130ec20c6c27b416997121b74336801f04ae06aa077c10d27121b7407789ea821b058402085e50082379c0a0866d113a069c6d28e8f02d21b8c1de93891dbe0c742af810c82d3369468c8f9f0082379c0a08169033e12b40c88849002e06ac0758f9b036e3b7c2af88851b560c745b589ea836f19b41c38183041245444f541a7913a01046f38141032220b40ed801b19a2327c0368b67062e157c6928d0b2181064e0c186dd0082379c336843f17b216a42fa85a50f5a16e45dc825682d31fdc0b08193034e05a476f41a783264c0c74784d3014a36940208de70282164418e924c832701046f38141014a064c30b92070036349418b821519d1064e30183e50366006c0fc819309a227ac0bf81a1801e33420cfc4ad048a03ac03841979b520024748419589a20cf20c6c01308b5053e32d814e830b18743da417d8c220d020a9c1530329036606c92ba82a74e040a9416982d20852025c6ad009505ce0028db282db0ed41c0416982fa07fa0aec6190e05056e016854e82a3093440641498fda07ba0a2c629233623620a1c017004d04fe0028ede826f019c7934135827e0802096c827105204b2086c10d218104ce11a830a8263079406a412f924a400a047c6bf011d020e1048083037504b644d888907b904ae39c836282530f8c19e412386a624ba090c55d0255043641381f2808709ac0214101803e24ca077c0410cda07ec0fc40a39c3e10c2034c0690c3a3b7c0518f7681af08241fd40a3801e2dcc1618f97034e157c104846701ae04e426485c480d318740344025821a0092050c07b1f0e101c01280451d1e3b7c00292231f41011603d8f870142043c03d8f87004a3a3c26990b7008900962a780091dbe157401283710a9e002476f855d00f602847c3402580f63e1c0128107014100960048edf004a3e6c080854f004a3e6c051800900f63e1c02282c708464314264802b02a1028e03d80091dbe3e1c1bf837906f609cc22b82b7111242e405140259eee0c740048edf0a9e01ec7c380ef004a226c1bc80a3a28a4eec7ce40258a9e0c747bb80ef113621d4421807b1f0e346425681210846028c8f68f27077e0f0c01284c909a606340158e8f055a0542090c07b1f0e2ec425a8e8f09a200240228f9c81df01ec7c39077110e420c0db81f10ff607b410486a3084607347d08bef0141011603d8f871dbe153c2ae84ad020e03bc36e8f771f3e04847d0858b06423a6c7cd9305008a25fc26484d31d1e0b1c9dd82e902a1048636e8230821b01ec7c384bd0a920432083c7150dda34643f18b890b1903be0778fa1020e3b7c2af810d0a9e4ef47d092231d1d04362208e8f09a6097a083c0091d1e134c9118f950cbe0fe2022c045020e0e9c7d0889b112e1f7c83b908508ae0432083c07b1f0e01140028edf02021d4401583b50992153c68c855d074e0ac444d8897084641dc4439085020e115c0f6410180f63e1c4f584d10202153c158842300f63e1c4f581010a9e157426883a71136221c0f68457112e421483b8045021b3464083cc3d0fc63e649288adb1eed0406295847a80f7186c22881731e4e01ec32d81071f2e24f4080854e81ef3b7c0028fa080f701ec00289a31dbe03dc7cb407b9f362a542648fa100f63e5c49e8c6f0a9d01ee7d08f9b0c36051c024854f00f63ddc41f8e1b01b2307c45c8f9f018a3b7a083c04913d605cc793845109de3a3c1578a950992186c05f8f9f00c23e6459f8c2e8203040407b8edf001200140b3855b1f4104061d98e7081ef12b449e854f001a186c1f440ef85d60e6418c40e781ce4f547d0805f1dbe2db425e895d1eee15247cd8105064223647cf40e78a9e)))) (q (q (ReplayFast.packedGroup 6 0x27c35288b725a216bc1ac84930bfe0ec4366822b029e4a4c22a8b230d75027e2ec851b060d00563978015013e012406fcb270131027e024872f002a008404cc0331f7a02147c340158e5e1b6c1db801501320214793861918023e641c68d18813300cc5458f76802b008400a872f0066449200ac06f0e5e2e2436f86db076e02142a7801501b6112430c8c0110b6026413c860307ca027c0a0810d005e07e48f4882b20da1fd406f410d8ac20c841f28d85175236c40fc83fb05f2166c1728259069a20ac10587bb0b8e109426b81c9027a047204fc6190a3e00ac3d284c9013d026639785c2802b112402483b722a6026400a40dda2023d0a065c0331e4e3ddc0738f8704f23692019c029004200ca029c3b9007a1f3a019c03300a60ab494182dd005200740ea815880c72dc401440538052006410090a1019600a48588d4e806700a40298407005a0374374810d00b2012497b80190066036c0318150806700a406583ad0092089448480590066014c00e8159007235546ab8d511aa60d940d3831d0412367a086c029005a014c203810d01b6032c1d680191aae014c2b0859b084634ec6aa80cb00a61ba4197822512120edc0a588cd027e43941048dcd019e36fc46c414b8d4a1bb49858d50827f0edc46690e50cc237343a4868e821b00a4031899c81bb014c20386de814b145c0144053805200840298f210051014e029807906020292029c053060219b4020936f0ae21594374814b031e0372029c029133a284c18e866d00824dbc2a48029035e014c00c8d511aae23646aa405394261b3c02984ea8197104401440a38042032a03cc029005a01e4335409b887e098203cc0a3021a01e41da809a814700a40198349087e186c0c980a30412069c0108b4d0051043608683b52625043608680a5814a0562086c029035e01044f9866d004200744298e3918a207d2078c4d303e902de0148051015700746468028814b007401440538bf225a42b280b700a5026e014802d002a02aa032c2df0ea61cc2029c041048e11ac04d4051804200a201ec019005100ce0f58029806600f401440338a2600a602980510052153c36e8065006605a40bf91ed058a003c0788efd02820c7400d8d17193e33a41f98cd08067014c0198661156900ce01980510052153c06d801f03562e64642814080cb00cc01480530902019406d841d00a10196086805309021b7419d850521da2edc16080711776019493b405380a600ce0198acf00a1014e0aa816700e227ac02980a5021b04fc0d540a580a200a42a780a5021a3b9c6c5819f0dde3b720cfc3b3002602aa086c0510052153c2ae810d00a200a42a789111b5a3c6c7c7416780a605540b380510052153c0358ec882cf014c4f58167033e00a42a7855d00a2087c49583f70355067e028816b1db9059e028810d87660ee40864155830e0144014854f00a601ac06d4053a6d2014a09fc01f00a1014e028801b028227ac02883ab0052153c2ad82a500a200a42a7805300d633a2029c26700a6345a08bc6610dba095c1ce83a907462edc15d8a05035a0c7418787990e1a13241344107800a0502032c2ad00c903be1d9839080a303bc019802906ae014421180290a9e041c7c383b300663e5c0778141022e000401c834709921f7c73880d8822f041c7c38033005204fc2c581171d1e01ec6d28edf0276153c7cb855d0cc203bc8998d19021605545068b890e6d055668c810b0cc203bc18e8205040e08845c48bba827f045c0838f8700f600a4330803301de00141b6811b876634641ea810a80a3045c74781071f0e01ec6d2866100663e5c0778051156a3b7a028c0290a9e157409d82750292220c4448209213e20a402890c102360c7404092490355041e08b8e8f01de00cc7cb80290a9e041c2228da4822f00a42a781171dbe00cc7cb84c11f0e03bc09f80251b4904fe3758f970aba0df4264915d06e5045e2608f8700123694014854f085203bc37580331f2e080484283c3099221441b940ef80663e5c014854f13d603bc6d284431f0e045c21186610c3604fc3e080051e4e05042ad91eb02cd04fe014854f00663e5c4f580ef1b4a110c7c381170c3619842118edf0aba04fc7478167078a475c793413f80663e5c76f80290a9e27ac0778da508863e1c30d801107d1045e014854f00663e5c4f580ef1b4a110c7c3811709aa14ba08bc0290a9e00cc7cb811702aa050208bc0331f2e00a42a782b1027d03be0198f97005201162a780451dbe0284002855b028101162a7855d008900ce0da81db173203bc7c3814100663e6473180ef1f3e045c7cd87b90cc200a42a786e9029607545db8edf063a000a019c66101de3e1c01c80290a9e06c41238033040a1bb45608209033d00ce0a0831d0cc203bc08b8f9b0052153c374814b0e6e3b7c2b088d91f3e47c436780331d1e0fcc6d241b181de3e1c33080390052153c10187150412087c0cfcda51e4e10a40cf411781de00a42a78bd71256096c104879f1e4e494421481171f32067e5708d18822f4cb47318117180903be00d83ab033e0edc08680ef0072067c33380291a2e06dc66886e90296379c0d841b7833e345c02489eb19fe03bc4958209034f08748a8419f8036007c0d581a71a3e03bc49580290a9e09c4214819e834f1a94077419f8446327a021d1a90a12) (q (ReplayFast.packedGroup 6 0x186c374807d00260e3c24a8679099201ec0428ed104720af415685510086153c4f5804d0d261a940c2805f0762013403d80850282012437481f3003e209c0ac9197259a023e77480611dc901f6374804300f602142a78057009a0504024801f02b201f4408805f0d4a244405a809280fb1ba403d80850a9e012400f815903e6209c02681411da20b6c0698c3102de465c06d405f80ae010c03d808510221a946d640578092015c00f883f02b1015e017807b010a012402b8b268087010c027c4490091010e32f805e805f012402183e504e208dc211887d005e197c19e801f0992056448a803b0a121c6a017ca53005e0124374801b00f602142a79061193d00be02480430402421400d807b010a0edc017804f13d6245c00f80a302b100be0248043046e21f41f28057005e0c0c22b82e50dee0f8202bc07d049a1b0c02b407d80920edc03e4043811e1a940f18a53005f0ee403d808500921ba402681410a9e006c0f9801f20c2221c0ac802f013201ec02680850282012437483b71a42349448880430a920b549a180e902ca4a0a04ccce926363482049cdad1b622cac6c5402f92a600bc98d8dac811f01ec042804914a6180a040c6e9009a00cc2c7933705e23a1203dca5302a20084024405f8076017c9b74049809200cc0428a8a80af09341db859d0dd2013401982ed1d0a1ba4026803323260bb44518b890582311493892850685013e37483b725d21cba024ca530092013c2c78e8e809f01ec7938049009e36940738b18809f01ec793804900663ddc6108c1d009a3e84374820f011e026413c840d00ae201c4158add0cbe161c4ff8edf1f320c8409d9081218245ac17a8119009e10b42178559115e071c0e58081151a02ba047c07b1e4e01240198f77009a3e8430d8147018a015c4388ede80f7187402480bf020901260198f77009a3e847cf807b0c221a947cd804916e63a3c047815b0cbe0eec8a08da51dbe0c84442854926de127c185408f80f601243528f9b1f3e00cc7bb804d1f420edc2db81ab011e2bdc6d2408f811e0264019918d1eed023e7cf80331eee01347d0807b0d4a3e6c2db81ab0c2201245b986e9002612540fe8bb509ce29e42ff404980f61a947cd8f9f00663ddc0268fa10dd23c9c04780570b6e06ac06580e700923b446d289eb124e3a3a047c07b0d4a3e6c0268fa100663ddc374865f22823b7c19082db0fe6369407381aa80f701347d080331eee1ba47cc8225032220a43fa808f1e4e0b6c6d280e702b201ec32f84bd228215248268ede80f700cc7bb804d1f421ba416d8da501ce056403d809903e6080402b80c71f3600544f5862d1d1e002407e8ede811f01347d08f9f00663ddc374808f1f360e2c0ad80c71d3606ac76f8037012603440778f86811f3e6432d804d1f4200cc7bb8225117602e40bf89eb011e032406b408f8c3a023a05cc00b0026369468c809906ee042c1f5874b02b502c62e08dd2810f17046ab407d95ee02f2038cd2b002e11d202ec1250319013637289a10cba1b941db86c501f2017406e805d163e013402e824501f21b943b283b700e23c9c09f8c010852021a02ec0f9009a01f41d686e50eca0cbc09f8b1d00b901f602680f90dca0edc03e8c01075a00cc7ba81c3065101f6026803301f20eb47ba820f1f1e0fec6df8c08809b01f41d680f9009a037a03ec04d01f20372026c04d163e013407c8a6e809b03e437283ad01f63b644f5804d158e27d426185490a9e132403e825907b60cf2051c59d19a101f61d6854f04fa109c21284230eca00cc2568c1d18423ddc7cf8da501ce07cc11b8259067a017483b88ef08ae118c23080d907b22b6c7cc873b07de297a026c0f9075a1d94026854f027e31044dd805c809b145405180fb1db2197437283b7009a2334307404d8bea0eb407c89eb0dca0edc026859d212613142a480e700360334668404d88960eb407c89eb0dca00cc02e804d098a152400f8f771f3e07cc100916304b241dc7cd845715b602ea026cf03099201742258407075a03e408e87c9009a1b4c05c8127025212aa026c6c90cba3c0c22587c9045202e4026807d01c2310c18e877b02661ada051c0fb1db21974372857303320e5428d92b90162028c3c740fb90761b7a07cc6e51bf1028e37983b70dca30043db87c50e5e1b9465289eb03ce080453780a31f0e02ee68c84971f31028e11b88b501463e3431a8d16814708dc477801b1a3e0b945aa88e480bf017c9ea814b0a2a0554051895d15e627149c08423248e00cc48a84c9017602141328e00817705040f9826520ee3b746d188ff1ee9028e0aa8549029614549ea805f006602ec374817102a64e4c96082ed0cd603e40af80a3028207e441581510bba2d9a051c033010a028c5e98033010a07cc84181f915ba206448a84c9080e008404c8fd11fa63f5474e83c104ca1dc40d381351062122c3cd879d04f60842051c033014502ee2b28571029614542fc93d50dc221642758153258203ec17b87d50175055e176817082ab197c1db86e90d890546019925a829f092c12e83b0829715c4142413f8a9e4f540a0408f8346055c0de808e821b32ac36d88a307922944086938c827b083c0bb411d8066498a086c51b0aea131a068c0331eee41846d240158db6012403786df171200543108b0123da0b141748c4301a2) (ReplayFast.packedGroup 6 0x340538d16801b0054003803900ee019c042854f1a4a143c01b8cff03f2227c46280db076601cc4f5861f0f961b74021860f001a19741ea4077810a00e400380770a9e02b4692808f0132345c3118042815b00e468c8077830e021400380ad1a9602bc00982e31a76134c132800b00ed02be0bf8d5303f2227c361817b19de249466b40ad806e021400380ad1ac202bc00984811abe0cac16a80d5129613541618cd8815f34f49db83ff1abe465466c40ad810a02b403586c319f502b6042850f0242021401b80ad015e1b0c5c18b85067233b2057c3b3002612048a98cf919ee449c19540ad8a1e02b40098623026102b628780d514ee1b0c63e817b1539029e2578338806f00540428039000e00dc0338d250a9e347c68c80a71a2e17241e9814113d60ffc03580db144e3342053c01500ce153c0148d1519fe18540218011001a334464f820f049227ac36e8e931a420ebc9188141000a036a021c3b307d2190a01bc0850072001c0218d250a9e347c68c80991a2e004c2be850f01de20fc01b8ce92462098c1708d2108ae108c3f340999a4a0f4c4f5817f07fe0682021c085007200a4003818725ae010c6958d4b1a9e487486a8ae516122bdc69d82e3029e328c4228a451aad010e021811117ca35ba021c043022235c2021c04324621b0c1768b5d19e9010e03f8d5b243a43540e981d116ba2bdc69e8b6905aa010c66c4085802a00e40038d1d1a9a3564033808502223592042c01500ce2f946b38c7d002a11740338d6904b21b0c176817b19e6336c2b080a71ada34fc882878102c6224201cc039002a328201cc0071e42008401c407d8c32045a01cc10900f600e46f38d3b0f9e355c2ad82671aa6187c08b407b800e042401c807b1e4200846f38d570ab6488c0fc8cd7113e002467791450b3a354c303811680f7001c7908109007200846518de7085221446ab400780f6001c03e80211aa901f600a8d6b00760ed403e8d55147a0d7c671407d802a019c692400780f6001c03e8099010a02b41ff850f002a019c16589eb0c2609542648cd127760b1c16a812b185502b604c850f015a49140d084d3059648544f588990dba2c040b688ef011a0b548c240ad8c2e143c01d83b500fe074c4e28b5d15ee28f416a804319be434c8d48ce48087074428783b909a6485444c887d11de1c8439c86490e3e010c1f184a70a8614ec3a289d514ce27dc24482810205021600a80851a39024e06781a701260fea04cc0151a320216088806680fb01ec04280211a56005403e81af01d619b40408d571aa21ee40f988f72106026422b81450372157c11a871119dd026634f8a330a92108c468843d063a0dc46a9407d802a353203dc0af002a01ec003803b076a026468b8d3b1a7e019c4e28b5d0c2e28f46a190d305aa01f41298d48813300a41da80891a2a011c67f9245002200346688c9f041e069c4f5865f0609022600a808880f7005403d8d471a4a0226023806680f702146a380ad1a6d001e03d8089000e02646a38d2500b202140408d36813300ec04c80af810a008469d8d2b015b016404040999a32345c00a8d1d03f2227c2878701096d001e00a807b011200ec05680071a32026468e4007810a3c6400a807b0112001c92380ad1942005407581c1035e00ec04c81911aae3544424806d031633bc104855f261608fa056cd550042349204fcf9f010a3f5204cc1f9113e2b7443f86c107ca143c21183e108ae4662040c015010102560148e8d1b463dd454c93350712024e98689ea800f00b401d83b51a323494003808f802a00b468e800f002633441ff8d168113005401d8067248a003c077808919b6353469f80a718fa35a2044c01500ce003c0c3808905c634ec269825f04ca15248ec4089802a019c0448d4702d631f46bc4089802a019c0fc807d07fe4edc63e8ce080fb005444f806718fa083203dc07b01120d3c03e4089835200a4698408181d601e203ec0291ef901ee0428015248a01ec00980671a3d01ee68f801500ce003c66e8d4f1ae235941ff8d4080df32f42958d5280bf00545674057802a06bc00c899d012a3542027c623009b004c1f44049802a05ec0334047807603ba021c64907fa074430b827f0c9100ce4be8176805f02240d54015805e294c00a402f80de00ba00ac02f0086005403d808500922cc4024807b010a010c2a7845d009e1b7c0178033009a050400d8d25111618a406d8235021900ce0238043005e0124374817f16020b148f692930002310c04f844906f200cc017801503121864374804d021a4af41a180f502462e8c0f04047805e1ba4023817f16020a840cd4047805e010c00a807b010a034c1048b89008e382c17480ad2505011e0178043002a1b7c03d8085041201340a080490066011c1438057021a112202bc0d30a9e036c049887108263a52023c04704660d546bf404787364cf2021c277005f00bc04085ab005f00bc0218a5300f6021406f404394a61ba4768861b00ae010c03d8085009201340a089eb0a9e01f4009838f092a0ab411c84c909c2139c02f804701262154773808f1dd207f42db85ff14f20562023c0570c361ba403e8013071e125433c84c900f60214156855113d6011c374861b0026125427384e1071e0af40fe817d0bfe28641988575223d011e03d80850092006c023405f80ae))) (q (ReplayFast.packedGroup 6 0x12044f5801307663e5c01d854f008a454c76f855d025a465c1b490c10ff20502022c02d08f6008e01180451a7605ec00a8ffd1d5207e444f806f1df631f409740459b364b5c00b801d0c46004c240804503a2474456f8ad305260fd41738b5c808b0114013803315e20054025848110a2108c5c388fd0a76100c0bd8a5a80970054022895b004d011600a803300260ecc01e9153008a27f48178f0b07f6022c2cd4045802a12041d9801322a600cc01d91fb009e3c44133817b1ce500ce01e9105148a263c248820903e641dc019402380763fec96b8023220a29144c783b1044e1242011c023002a00ec240902100260ecc80d915323f6099c020c17b1d65008e01d8a0e802f005400b8023107e2562011c015002e256400a80171ffa0114020809d14524ec49d382cd1d6a0d2c8154017808a002c00b8d9b02fe008c16193af029a18148ea402380823adc75e8ebb16ee012c39d82ad065a3aa200bc023001605fc0228d9b00822ddc02582ad002e353c6aa8d5309a60182011c00b02fe2ddc02582ad002e134c011404b907e02ca00bc0150186010402292d71b361d742818fff2006401469d84d50e76005c4cc8af7004d011600a802d1f2e00ec0224041802a00ec01686b50a9e00fe7cb80a10ab6157407b403d802a007401d8fcb1f9a00f47de80130c460ecc1f48070807b005400e803b1f963f3401e8fd309a2089485c83a71dda00146328fd6807b005400e803b1f963f3401e84c909a600ac74e8fd705a2149c8f990ab0ab608246da81390852052201ec01d007a3f3c1eb8d2a807b005400e8fcd005a3ddc01d8fcb03a248743a88c191fae46c46da403b807a31f401d802d1dbe00f41628efd0662010401f84811f0e134c36e8d1907ae3e6412780c0807f00ec01f8cef1ce6003c922877e807f0ed401f8a3d007a00b463e8e8e8083005401e802d008100f600a803d205600ec785803f111e3ff4025802d1f2e04441a5404b802a00f475a8015007a00ec19a8f0a807b00b401e804b00ae014c30b81111f3e1d5c371876900ca2c740d582f103024d0a029c0570096014c6cd903f00b205ec75e40599b3640d46aa803f00b203bc802405989aa0f5a029c02d00a6012a02bc04b005a015c02c805393d63e6402983351d1d014e0fc8add044a42e40168d19076a030c029826720c62a642a48f870a1220fc266405980ae1c4c025803f00b20174061806d00c6089412f90b90a9201bc10691d9087901be361814280db012c01f80ee80bb012c01f80ef00ae016402e817b19ae0f5c75b40639aa6400c1eb903280b30164031817b1d75018e025803f00b203bc268805d82f63aa202cc04b007e135426980ef2005015e016811113d63464025803f076a0cd474783bb111e3e1c165810b0436099a029c02d08f5012e01e803b005a3b7c788804b1ce61354088803b19de3c341eb805d1df5012e01d802d02f63b7a01ec03b005a19a442e8a450dce3b7c6778f111b3644143d18f13131e3c340fc8add007a4ebc739403d89aa418c03093c11df500ee00a803b005a00f4020cc7d1f2d00f600a803b005a0074240817f23da003c63e8f771f0e369474784d324fe012c7d0403b807a00ec00a902b005a27ac6a981f915ba05ec1768ebb16ba418c819403b807a00b40c881f91036227c02984d1162a00ec68c8d571b361b9c00393af008100ee1658509054a15240fc889f09a22c5400b843d084600ec7d08865035500ee00e80270076219420f860902ad014e00a83b9005a3e5c0bd82ed1d6a2d741a5403d807a354c801802d13d6022400b81128083009c00b83bb2326328c66b82ad225900f6016803d001e01047c392450202009a020c015001e197c0168973087e2e342f388fd0992010412f85490832126420190d508f5010600a800f12e6256201ec0150c3a043c0208ffd00261e9c01e40418082014c00a861d00261e9a029c0410c3a197c1da802d1f0e3aa487b84d50f2640147ff80610dce339a020c3bb021e007401e8fbd1d5236f426a927f200d00f600a80e500b900e600a8136803300dc00c81af010d00de78c801d805200740298015006e01cc014864f0cc200e455a91fb012200a403e899c807300dc014864f00e600a40fc8019113e352c6ab88a91aa500de00e889d0052007402c80790d26015a00ec015007202dc01b801d005200b4020803d0012036a01ec02900c600dc28b83ad007a352c6ab922319ad0106014801900c600a401b8517075a47f41528d5700fa354a01bc3b5003a00dc2ce8080806f02ac014401d80c601cc01b804100ee01b4336802903520d9c0c18bc50e2208241438019019e01ec156916f157e09b400e806e80db00a4016806d048901de0208029005a01dc1228f51067610a45eb843d048219aa03bc029075a00646a58029085221440484041802a00a402080a5075a47ec0f981f9110e227c18a8bb11d660064152917500f64ef48104041805200f4536807b0dc64e2418e81f3104e010401481af010219043678d5719de0aa42c6855f0522047c0af809680e7005401cc03d1a9900de4b78028801b064442481f320ee0ca41c4813d266a071c0e4831d055a0d1446582a31dfa050416a89eb26562144219831f08b210ac2858374800f005401c807700ce346400a8007007201dc033854f006e02146928b8f1716) (q (ReplayFast.packedGroup 6 0x61c000c0190006001c000802d003a0eac00580190006001c004815b0026188c01680428017005400180070015002600c802d0006001c0ed8003008e0062003c01500ce0044248800711c60b3c4c7800f002629040048b0c802300441768082801f0054003817900cd001e024800680132dec5f480a8800f0054033801315ca0bb40038447089a002405488130805002600a82ed00ce004c3118a47226a140451d8408800f0054033803111f9000e0038003002e009a003c0031b36000400d800680070064001802d02c1000e00c8003005a0504004801e8017445c00040038032007c00c800302b600b4005800f03f2227c0108b15004649143c24023866a0062010c019001600b426881a513d5002e011801909a600b411c4003802a00b4001801f23ba488c6c2800b18ca05fc599401f802a00b45684003802a00b400f8c29184e003c06181f303f220144438add0006065c2148315156209940ce854d0aaa14a4242861d0bd220e4010811514fe0152010c0110c3a003c53f83fa8007004400a81f32106221c83b801f080e1d940168ee31dc2166c1908003086e038c4538423039e1a8c104861d0f3248147d8401f8c4e000200cc01500ce491a008c01100a20002008c001005200b489280010036009401480110042000400f8019067a06cc2648cd322fa0b4429380ed06c2263c9d893d0804b00a4008800100322b941e54021805200b40008011003e0064079819507960f9c5728d148023000400a80110041008e16480008023004430b802303a22d7458492d71b3631f456f9273057a08b44014023805a496a008c0150022008c00780248047006400f826f03660f2c000401f802a1f4200cc0150fa2000487d801500220064311802480330064000801f17a100660148013000201fc00c801b0045006600c804d0051006601483b3002601fc000801b003100a600a8001004300440108672804b24ec33940239972491469640199972454c6754017803e0002008c0150002061c0338021000900360108000801302340004005830e005c000800d0a9e001400480db02c2321400881408013041c002800d0a9e000400b932b0402064411290a10fea42e4004801901860d7c1ef8094803300140b0800d0a9e000400b91dd237a17246c280191b6100260008017000a00240fb835f164d001600083ab001a153c00b8187004a036c00281411dea008a012c00d0a9e000403580168047005441f89cb0bea17bc2c18434801b008c00683b50002006c00f80a3005d008e011800d0cbe00d40788016804700344f28160801b000401481911092006c0068c2d055a327c99a8d14802300543738407000a036c2ae816b13d600440b986190f4a00ac19981ad099209f42118bef0526057200ec01b000100669de89ea802f017c000401185824ab2006c001003e006c003802e8003005400c801700ce3464006831d007200047c38025004600747bb820f184230747cb81f3019e07e41949077055a0d1417f8add038a04f402d836b21f2218c2f082d700223e7c04988cb056605041d0843d08660fb41f8842f0a1a17a2008cd0b001b005400b8067004a008c00e80191eee103c01c4001802a005c033801d00323ddc01c8025004600cc0a0800d00223a3c000840710e2036c01b922d023500de00a8019002e019c006801d1eee00e40008f97006605040128023080e1b74749855b041e00bc06c80ff02e9000600a8019002e019c68c854f00223a3c00680390066050400e8f77004a008c01b800117b2213c2a484f31dbe15b401d802f08d6026c7cc81cb065100ee00a8019002e019c57c4037802a006400b80671a32153c4b9810a80230054006861f0032005c033803302823e5c00882830ffe10fc2a7400d802a005c03380191f2e00e4019814107660094011801d1eee083c60e89eb006e3a3c008820103220fec16d90a10fea0c7419086e3266a3b7c04f82ad0546454c01785b10076003426f8f988077005400c80170072019c01280231f2e00747bb8033028200dc74780110766083c1fd83211dbe454c624854e806f083c17782af095213548a8876d0df100ce00a8017003200e40338025004600747bb820f04020fec850831d0f0e4cd200cc01714e6006401b8c53004b009428b8033004a0eb42e08090806700dc012c015004a005c033803e804b005400b80670032153c32f80331f0e3e5c01a80f1004a3a3a019c015002e019c00c89e50a9d006600c8f208047005400b80671b4a00746da8d97075a02c200bc0150046005c0168da5007a36f40198dd30026188c6e4803b0ffe371a01ec023002e00b46d2803d02f6362201ec015002e00b40118da51946372426983d70222372a011c0150076008c022803d203610a46a683eb0222409a01ec0450076012c020804b004610a401e843d009d00f60228c7d007a011401184290096014c8648ebf056226cc7394053804610a402282c307d610f495f9032807b01140118429009600f40eb8585110642140278a5918fa3aec81981d116d1013e0c382e302fe354a025c04b018601145888111002a008c21480748097008c26980450076352c1eb81112039011600a8023007600b42a78f97088627ac0bf800f088a3a3a011c02d00463e1c1d9801300963a3c17e814100d2454c022404b802a00b4011803d1f0e) (ReplayFast.packedGroup 0 0xd0006001400040038e5e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36894 : (runProg 6 (evenMask 217) (s36894,get4 s36894 0) p36894).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 12] [15] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 12] [63] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [15] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h57 h68 h75 h89 h99 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u73 := (R u89 (R u75 (R u65 Z446 65) 75) 89)
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s36894 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3341,(R Z7737 u99 99),(R u65 Z20 65)⟩,⟨(R Z1090 u81 81),Z5081,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R (R Z1868 u68 68) u99 99),Z6340,(R (R Z1868 u68 68) u99 99),(R (R Z1868 u68 68) u99 99)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z7078,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨(R u3 Z305 3),Z3660,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R u32 Z1218 32),Z5459,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2029 u99 99),Z6641,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u118 Z2777 118),Z7208,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R Z588 u11 11),Z3863,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1425 32),Z5752,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2185,(R Z6794 u68 68),Z2185,Z2185⟩,⟨Z2986,Z7449,Z2986,Z2986⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4560,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1603 96),(R Z5964 u68 68),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2341,(R Z6892 u99 99),Z2341,Z2341⟩,⟨Z3141,Z7575,Z3141,Z3141⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3436,(R Z7773 u99 99),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u118 Z1130 118),Z5189,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1923,(R Z6415 u99 99),Z1923,Z1923⟩,⟨(R u113 Z2557 113),Z7103,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z353,Z3706,Z353,Z353⟩,⟨(R u89 Z1293 89),Z5558,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R u112 Z2070 112),(R Z6719 u68 68),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2802,Z7231,Z2802,Z2802⟩⟩,⟨⟨Z647,Z3883,Z647,Z647⟩,⟨Z1486,Z5785,Z1486,Z1486⟩,⟨Z2242,(R Z6814 u68 68),Z2242,Z2242⟩,⟨(R (R Z3023 u51 51) u57 57),Z7488,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z931 u81 81),Z4688,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1647 96),(R Z6016 u68 68),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2363 48),Z6959,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R Z3182 u54 54),(R Z7604 u99 99),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3489,(R Z7795 u99 99),(R u65 Z239 65)⟩,⟨Z1164,Z5337,Z1164,Z1164⟩,⟨Z1957,Z6480,Z1957,Z1957⟩,⟨Z2674,Z7135,Z2674,Z2674⟩⟩,⟨⟨(R Z405 u68 68),Z3769,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u89 Z1340 89),Z5628,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R Z2131 u73 73),(R Z6741 u68 68),(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R Z2864 u54 54),Z7265,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z692,Z4140,Z692,Z692⟩,⟨Z1512,Z5830,Z1512,Z1512⟩,⟨(R u112 Z2285 112),(R Z6842 u68 68),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3066,Z7511,Z3066,Z3066⟩⟩,⟨⟨Z993,Z4806,Z993,Z993⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6100,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2406 48),Z6994,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3235,Z7645,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z283,Z3572,Z283,Z283⟩,⟨Z1193,Z5393,Z1193,Z1193⟩,⟨Z1992,(R Z6571 u99 99),Z1992,Z1992⟩,⟨(R u118 (R u113 Z2714 113) 118),Z7157,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z504,Z3830,Z504,Z504⟩,⟨(R u75 Z1394 75),Z5701,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2164,(R Z6761 u68 68),Z2164,Z2164⟩,⟨(R u113 Z2933 113),Z7415,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z738,Z4308,Z738,Z738⟩,⟨(R u96 Z1559 96),Z5860,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2315,(R Z6861 u68 68),Z2315,Z2315⟩,⟨Z3103,Z7542,Z3103,Z3103⟩⟩,⟨⟨(R Z1039 u68 68),Z4943,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6193,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2457 48),Z7021,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7665,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3392,Z7741,(R u65 Z66 65)⟩,⟨Z1095,Z5114,Z1095,Z1095⟩,⟨Z1873,Z6362,Z1873,Z1873⟩,⟨(R u113 Z2515 113),Z7082,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u3 Z317 3),Z3666,(R u3 Z317 3),(R u3 Z317 3)⟩,⟨(R u96 Z1232 96),Z5487,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2039 48),Z6668,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u118 Z2782 118),Z7213,(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R u75 Z595 75),Z3870,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨(R u96 Z1440 96),Z5764,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2189,(R Z6799 u68 68),Z2189,Z2189⟩,⟨Z2994,(R Z7453 u99 99),Z2994,Z2994⟩⟩,⟨⟨Z894,Z4584,Z894,Z894⟩,⟨(R u96 Z1607 96),(R Z5976 u68 68),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2345,(R Z6908 u99 99),Z2345,Z2345⟩,⟨Z3147,Z7589,Z3147,Z3147⟩⟩⟩,⟨⟨⟨Z159,Z3446,(R Z7778 u99 99),Z159⟩,⟨(R u118 Z1137 118),Z5263,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1931,Z6423,Z1931,Z1931⟩,⟨Z2646,(R Z7109 u99 99),Z2646,Z2646⟩⟩,⟨⟨Z359,Z3716,Z359,Z359⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z5563,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨(R u112 Z2076 112),(R Z6725 u68 68),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2813 u51 51),(R Z7248 u99 99),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z654,Z4012,Z654,Z654⟩,⟨Z1500,Z5795,Z1500,Z1500⟩,⟨(R u48 Z2253 48),(R Z6819 u68 68),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3035,Z7493,Z3035,Z3035⟩⟩,⟨⟨Z936,Z4728,Z936,Z936⟩,⟨(R u96 Z1652 96),Z6051,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2377 112),Z6964,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u118 Z3192 118),Z7609,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩⟩,⟨⟨⟨Z262,Z3496,Z7802,Z262⟩,⟨Z1178,Z5353,Z1178,Z1178⟩,⟨Z1963,(R Z6533 u99 99),Z1963,Z1963⟩,⟨(R Z2678 u115 115),(R Z7139 u99 99),(R Z2678 u115 115),(R Z2678 u115 115)⟩⟩,⟨⟨Z475,Z3793,Z475,Z475⟩,⟨Z1347,Z5646,Z1347,Z1347⟩,⟨Z2136,(R Z6746 u68 68),Z2136,Z2136⟩,⟨(R u118 Z2869 118),Z7398,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z702,Z4172,Z702,Z702⟩,⟨(R u32 Z1523 32),Z5834,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2295,(R Z6847 u68 68),Z2295,Z2295⟩,⟨Z3077,Z7527,Z3077,Z3077⟩⟩,⟨⟨Z1004,Z4860,Z1004,Z1004⟩,⟨Z1753,Z6124,Z1753,Z1753⟩,⟨(R u48 Z2410 48),(R Z7002 u99 99),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3252,Z7651,Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z287,Z3616,Z287,Z287⟩,⟨Z1197,Z5400,Z1197,Z1197⟩,⟨Z2006,(R Z6588 u99 99),Z2006,Z2006⟩,⟨(R u113 Z2724 113),Z7169,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R Z508 u73 73),Z3847,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5714,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨Z2168,(R Z6780 u68 68),Z2168,Z2168⟩,⟨(R u113 (R u89 Z2939 89) 113),Z7421,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨(R u75 Z761 75),Z4344,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u32 Z1573 32),Z5867,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2328,(R Z6866 u68 68),Z2328,Z2328⟩,⟨Z3108,Z7550,Z3108,Z3108⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z4951,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1827,Z6212,Z1827,Z1827⟩,⟨(R u48 Z2471 48),Z7040,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7670,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3397,Z7747,(R u65 Z70 65)⟩,⟨(R Z1119 u54 54),Z5156,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1899,Z6380,Z1899,Z1899⟩,⟨(R u118 (R u113 Z2549 113) 118),Z7088,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z341,Z3675,Z341,Z341⟩,⟨(R u96 Z1241 96),Z5513,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2047 48),Z6700,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u118 Z2786 118),Z7220,(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨Z621,Z3874,Z621,Z621⟩,⟨(R u96 Z1450 96),Z5770,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2211 u11 11),(R Z6804 u68 68),(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z2998,(R Z7458 u99 99),Z2998,Z2998⟩⟩,⟨⟨Z920,Z4620,Z920,Z920⟩,⟨(R u32 Z1629 32),(R Z5980 u68 68),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2349 48),Z6945,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3153,Z7594,Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3452,(R Z7783 u99 99),(R u65 Z225 65)⟩,⟨(R u118 Z1141 118),Z5309,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R Z1945 u54 54),Z6440,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7114,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z379,Z3759,Z379,Z379⟩,⟨(R Z1329 u25 25),Z5581,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6731 u68 68),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2829,Z7256,Z2829,Z2829⟩⟩,⟨⟨(R Z666 u73 73),Z4028,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u89 Z1504 89),Z5813,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2261 48),(R Z6823 u68 68),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3047 u115 115),Z7499,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4761,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1658 96),Z6064,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2387 112),Z6969,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3203,Z7614,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3519,Z7839,(R (R Z269 u2 2) u5 5)⟩,⟨Z1185,Z5370,Z1185,Z1185⟩,⟨(R u118 Z1969 118),Z6544,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u49 Z2693 49),(R Z7144 u99 99),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z496,Z3820,Z496,Z496⟩,⟨Z1353,Z5662,Z1353,Z1353⟩,⟨Z2144,(R Z6751 u68 68),Z2144,Z2144⟩,⟨(R u118 Z2879 118),Z7403,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z706,Z4228,Z706,Z706⟩,⟨(R u32 Z1535 32),Z5846,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2307,(R (R Z6852 u68 68) u99 99),Z2307,Z2307⟩,⟨Z3082,(R Z7531 u99 99),Z3082,Z3082⟩⟩,⟨⟨Z1019,Z4875,Z1019,Z1019⟩,⟨Z1760,Z6140,Z1760,Z1760⟩,⟨(R u112 Z2430 112),(R Z7007 u99 99),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3258,(R Z7656 u99 99),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z293,Z3632,Z293,Z293⟩,⟨Z1201,Z5412,Z1201,Z1201⟩,⟨Z2018,Z6604,Z2018,Z2018⟩,⟨(R u118 Z2768 118),Z7192,(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨(R u75 Z545 75),Z3854,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u89 (R u75 Z1402 75) 89),Z5730,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨Z2172,(R Z6785 u68 68),Z2172,Z2172⟩,⟨Z2962,Z7428,Z2962,Z2962⟩⟩,⟨⟨(R u75 Z767 75),Z4392,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u32 Z1578 32),Z5872,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2332,(R Z6872 u68 68),Z2332,Z2332⟩,⟨(R Z3126 u57 57),Z7564,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5020,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1833,Z6300,Z1833,Z1833⟩,⟨(R u112 Z2475 112),Z7050,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3322,Z7677,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3418,Z7768,(R u3 (R u1 Z91 1) 3)⟩,⟨(R u118 Z1125 118),Z5173,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1918,Z6404,Z1918,Z1918⟩,⟨(R u118 (R u113 Z2553 113) 118),Z7097,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨(R Z348 u67 67),Z3699,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1247 96),Z5543,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2061 112),(R Z6713 u68 68),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2795,Z7225,Z2795,Z2795⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z3878,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1457 96),Z5776,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2227,(R (R Z6809 u68 68) u99 99),Z2227,Z2227⟩,⟨Z3009,Z7483,Z3009,Z3009⟩⟩,⟨⟨Z925,Z4664,Z925,Z925⟩,⟨(R u32 Z1642 32),(R (R Z5994 u68 68) u99 99),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2359 48),Z6951,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3158,(R Z7599 u99 99),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3458,(R Z7791 u99 99),(R u65 Z232 65)⟩,⟨Z1159,Z5321,Z1159,Z1159⟩,⟨Z1951,(R Z6460 u99 99),Z1951,Z1951⟩,⟨Z2670,(R Z7128 u99 99),Z2670,Z2670⟩⟩,⟨⟨Z395,Z3763,Z395,Z395⟩,⟨(R u89 Z1336 89),Z5586,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2110,(R Z6736 u68 68),Z2110,Z2110⟩,⟨(R Z2836 u115 115),(R Z7261 u99 99),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z671,Z4096,Z671,Z671⟩,⟨Z1508,Z5824,Z1508,Z1508⟩,⟨(R u112 Z2275 112),(R Z6828 u68 68),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3052,Z7504,Z3052,Z3052⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4792,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1712,Z6080,Z1712,Z1712⟩,⟨(R u48 Z2402 48),Z6980,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3222,Z7621,Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z276,Z3525,Z276,Z276⟩,⟨Z1189,Z5380,Z1189,Z1189⟩,⟨Z1981,Z6560,Z1981,Z1981⟩,⟨(R u49 Z2700 49),Z7151,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z500,Z3826,Z500,Z500⟩,⟨(R Z1385 u11 11),Z5681,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2156,(R Z6756 u68 68),Z2156,Z2156⟩,⟨(R u113 Z2924 113),Z7410,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z720,Z4268,Z720,Z720⟩,⟨(R u96 Z1549 96),Z5854,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2311,(R Z6856 u68 68),Z2311,Z2311⟩,⟨Z3094,(R Z7536 u99 99),Z3094,Z3094⟩⟩,⟨⟨Z1030,Z4900,Z1030,Z1030⟩,⟨Z1770,Z6160,Z1770,Z1770⟩,⟨(R u112 Z2434 112),Z7015,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3262,Z7660,Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z297,Z3639,Z297,Z297⟩,⟨(R u32 Z1210 32),Z5423,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2025 u99 99),Z6624,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R u118 Z2773 118),Z7201,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z3859,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u75 Z1406 75),Z5741,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2180,(R Z6790 u68 68),Z2180,Z2180⟩,⟨(R (R Z2971 u50 50) u57 57),Z7433,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4452,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1599 96),Z5938,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2337,(R Z6881 u68 68),Z2337,Z2337⟩,⟨Z3134,Z7570,Z3134,Z3134⟩⟩,⟨⟨Z1082,Z5041,Z1082,Z1082⟩,⟨Z1858,Z6320,Z1858,Z1858⟩,⟨(R u112 Z2481 112),Z7070,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3333,Z7687,Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3372,(R Z7738 u99 99),(R u65 Z23 65)⟩,⟨(R Z1091 u81 81),Z5092,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R (R Z1869 u68 68) u99 99),Z6348,(R (R Z1869 u68 68) u99 99),(R (R Z1869 u68 68) u99 99)⟩,⟨(R u113 Z2507 113),Z7079,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z308,Z3661,Z308,Z308⟩,⟨(R u32 Z1219 32),Z5472,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2032 48),Z6652,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u118 Z2779 118),Z7209,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R Z590 u11 11),Z3866,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1426 32),Z5758,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2186,(R Z6796 u68 68),Z2186,Z2186⟩,⟨Z2988,Z7450,Z2988,Z2988⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4564,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1604 96),(R Z5969 u68 68),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2342,Z6899,Z2342,Z2342⟩,⟨Z3143,Z7576,Z3143,Z3143⟩⟩⟩,⟨⟨⟨(R u3 Z150 3),Z3437,(R Z7774 u99 99),(R u3 Z150 3)⟩,⟨(R u118 Z1131 118),Z5191,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1924,(R Z6416 u99 99),Z1924,Z1924⟩,⟨(R u113 Z2558 113),Z7104,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z354,Z3708,Z354,Z354⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5560,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2071 112),(R (R Z6722 u68 68) u99 99),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2807,Z7234,Z2807,Z2807⟩⟩,⟨⟨Z648,Z3885,Z648,Z648⟩,⟨(R u89 Z1497 89),Z5786,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u48 Z2243 48),(R Z6815 u68 68),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7489,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z932 u81 81),Z4692,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u96 Z1648 96),(R Z6020 u68 68),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2364 48),Z6961,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R Z3184 u54 54),Z7605,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩,⟨⟨⟨Z244,Z3491,(R Z7796 u99 99),Z244⟩,⟨Z1167,Z5338,Z1167,Z1167⟩,⟨(R u118 Z1958 118),Z6484,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R Z2675 u115 115),Z7136,(R Z2675 u115 115),(R Z2675 u115 115)⟩⟩,⟨⟨Z459,Z3771,Z459,Z459⟩,⟨(R u89 Z1341 89),Z5631,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R Z2133 u73 73),(R Z6742 u68 68),(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z2865,Z7269,Z2865,Z2865⟩⟩,⟨⟨Z694,Z4152,Z694,Z694⟩,⟨Z1516,Z5831,Z1516,Z1516⟩,⟨(R u112 Z2286 112),(R Z6844 u68 68),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3067,(R Z7522 u99 99),Z3067,Z3067⟩⟩,⟨⟨Z999,Z4812,Z999,Z999⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6104,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2407 48),Z6997,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3236,Z7648,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z284,Z3575,Z284,Z284⟩,⟨Z1194,Z5394,Z1194,Z1194⟩,⟨Z1993,(R Z6572 u99 99),Z1993,Z1993⟩,⟨(R u113 Z2718 113),Z7159,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z505,Z3831,Z505,Z505⟩,⟨Z1395,Z5704,Z1395,Z1395⟩,⟨Z2165,(R Z6762 u68 68),Z2165,Z2165⟩,⟨(R u113 (R u89 Z2934 89) 113),Z7416,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨(R Z747 u11 11),Z4320,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1560 96),Z5861,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2319,(R Z6862 u68 68),Z2319,Z2319⟩,⟨Z3104,Z7545,Z3104,Z3104⟩⟩,⟨⟨(R Z1040 u68 68),Z4944,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1818,Z6195,Z1818,Z1818⟩,⟨(R u48 Z2458 48),Z7032,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7666,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3393,Z7744,(R u65 Z67 65)⟩,⟨Z1096,Z5137,Z1096,Z1096⟩,⟨(R (R Z1894 u5 5) u33 33),Z6364,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u113 Z2516 113),Z7083,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z320,Z3668,Z320,Z320⟩,⟨(R u96 Z1235 96),Z5505,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2041 48),Z6672,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u118 Z2783 118),Z7214,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R u75 Z601 75),Z3871,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u96 Z1444 96),Z5765,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2192,(R Z6800 u68 68),Z2192,Z2192⟩,⟨Z2995,(R Z7454 u99 99),Z2995,Z2995⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4588,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1608 96),(R Z5977 u68 68),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2346,Z6933,Z2346,Z2346⟩,⟨Z3150,Z7590,Z3150,Z3150⟩⟩⟩,⟨⟨⟨Z160,Z3447,(R Z7779 u99 99),Z160⟩,⟨Z1138,Z5288,Z1138,Z1138⟩,⟨Z1933,Z6424,Z1933,Z1933⟩,⟨Z2647,Z7110,Z2647,Z2647⟩⟩,⟨⟨Z360,Z3735,Z360,Z360⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z5564,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨Z2079,(R Z6728 u68 68),Z2079,Z2079⟩,⟨Z2821,Z7249,Z2821,Z2821⟩⟩,⟨⟨Z659,Z4016,Z659,Z659⟩,⟨Z1501,Z5797,Z1501,Z1501⟩,⟨(R u48 Z2254 48),(R (R Z6820 u68 68) u99 99),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3038,Z7494,Z3038,Z3038⟩⟩,⟨⟨(R u3 Z942 3),Z4732,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R u96 Z1654 96),Z6052,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2378 112),Z6965,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u118 Z3193 118),Z7610,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩⟩,⟨⟨⟨Z263,Z3500,Z7804,Z263⟩,⟨Z1180,Z5362,Z1180,Z1180⟩,⟨(R u118 Z1966 118),(R Z6536 u99 99),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R Z2679 u115 115),(R Z7141 u99 99),(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z478,Z3794,Z478,Z478⟩,⟨Z1348,Z5649,Z1348,Z1348⟩,⟨Z2138,(R Z6747 u68 68),Z2138,Z2138⟩,⟨(R u118 Z2870 118),Z7399,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z703,Z4184,Z703,Z703⟩,⟨(R u32 Z1532 32),Z5836,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2301,(R (R Z6848 u68 68) u99 99),Z2301,Z2301⟩,⟨Z3078,Z7528,Z3078,Z3078⟩⟩,⟨⟨Z1005,Z4861,Z1005,Z1005⟩,⟨Z1755,Z6130,Z1755,Z1755⟩,⟨(R u48 Z2411 48),(R Z7003 u99 99),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3253,(R Z7652 u99 99),Z3253,Z3253⟩⟩⟩,⟨⟨⟨Z289,Z3617,Z289,Z289⟩,⟨Z1198,Z5401,Z1198,Z1198⟩,⟨Z2007,(R Z6592 u99 99),Z2007,Z2007⟩,⟨(R u113 Z2725 113),Z7170,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z509 u73 73),Z3848,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u89 Z1399 89),Z5724,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2169,(R Z6781 u68 68),Z2169,Z2169⟩,⟨Z2946,Z7422,Z2946,Z2946⟩⟩,⟨⟨(R u75 Z762 75),Z4348,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u32 Z1574 32),Z5868,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2329,(R Z6867 u68 68),Z2329,Z2329⟩,⟨Z3109,Z7551,Z3109,Z3109⟩⟩,⟨⟨(R Z1064 u17 17),Z4957,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1828,Z6220,Z1828,Z1828⟩,⟨(R u112 Z2472 112),(R Z7044 u99 99),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7671,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3399,Z7748,(R u65 Z71 65)⟩,⟨(R Z1121 u54 54),Z5158,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1901,Z6388,Z1901,Z1901⟩,⟨(R u113 Z2550 113),Z7093,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z342,Z3677,Z342,Z342⟩,⟨(R u96 Z1242 96),Z5531,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2048 48),Z6704,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2787,Z7221,Z2787,Z2787⟩⟩,⟨⟨Z622,Z3875,Z622,Z622⟩,⟨(R u96 Z1451 96),Z5771,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2218,(R Z6805 u68 68),Z2218,Z2218⟩,⟨Z2999,(R Z7459 u99 99),Z2999,Z2999⟩⟩,⟨⟨Z921,Z4632,Z921,Z921⟩,⟨(R u32 Z1632 32),(R Z5984 u68 68),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2350 48),Z6946,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3155,Z7595,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3454,(R Z7784 u99 99),(R u65 Z226 65)⟩,⟨Z1142,Z5311,Z1142,Z1142⟩,⟨Z1946,Z6444,Z1946,Z1946⟩,⟨(R (R Z2651 u50 50) u51 51),Z7115,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z382,Z3760,Z382,Z382⟩,⟨(R Z1330 u25 25),Z5582,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6733 u68 68),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2833,(R Z7257 u99 99),Z2833,Z2833⟩⟩,⟨⟨(R Z667 u73 73),Z4044,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u89 Z1505 89),Z5815,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2269 112),(R Z6825 u68 68),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3049 u115 115),Z7500,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z967,Z4767,Z967,Z967⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6065 u99 99),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2388 112),Z6970,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u118 Z3204 118),Z7615,(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3521,Z7850,(R (R Z270 u2 2) u5 5)⟩,⟨Z1186,Z5374,Z1186,Z1186⟩,⟨(R u118 Z1970 118),Z6548,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u49 Z2694 49),Z7145,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z497,Z3821,Z497,Z497⟩,⟨Z1359,Z5665,Z1359,Z1359⟩,⟨Z2145,(R Z6752 u68 68),Z2145,Z2145⟩,⟨(R u118 Z2882 118),Z7404,(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z714,Z4236,Z714,Z714⟩,⟨(R u96 Z1546 96),Z5849,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2308,(R (R Z6853 u68 68) u99 99),Z2308,Z2308⟩,⟨Z3087,(R Z7532 u99 99),Z3087,Z3087⟩⟩,⟨⟨Z1022,Z4882,Z1022,Z1022⟩,⟨Z1761,Z6144,Z1761,Z1761⟩,⟨(R u112 Z2431 112),(R Z7008 u99 99),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3259,(R Z7657 u99 99),Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z294,Z3633,Z294,Z294⟩,⟨(R u32 Z1203 32),Z5414,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2019,Z6608,Z2019,Z2019⟩,⟨(R u118 Z2770 118),(R Z7193 u99 99),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R u75 Z548 75),Z3855,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u75 Z1403 75),Z5731,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2176,(R Z6786 u68 68),Z2176,Z2176⟩,⟨Z2965,Z7430,Z2965,Z2965⟩⟩,⟨⟨(R u75 Z768 75),Z4432,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u32 Z1579 32),(R Z5918 u99 99),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2333,(R Z6873 u68 68),Z2333,Z2333⟩,⟨(R Z3127 u57 57),Z7566,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z1070,Z5028,Z1070,Z1070⟩,⟨Z1834,Z6304,Z1834,Z1834⟩,⟨(R u112 Z2477 112),Z7051,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3324,Z7682,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3420,(R Z7769 u99 99),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1126,Z5177,Z1126,Z1126⟩,⟨Z1919,Z6412,Z1919,Z1919⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z7098 u99 99),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨(R Z349 u67 67),Z3701,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1250,Z5547,Z1250,Z1250⟩,⟨(R u112 Z2064 112),(R Z6714 u68 68),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2796,Z7228,Z2796,Z2796⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z3880,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1458 96),Z5777,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u75 Z2228 75),(R Z6810 u68 68),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3018,Z7484,Z3018,Z3018⟩⟩,⟨⟨Z926,Z4668,Z926,Z926⟩,⟨(R u96 Z1643 96),(R (R Z5996 u68 68) u99 99),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2360 48),Z6952,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3164,(R Z7601 u99 99),Z3164,Z3164⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3460,(R Z7792 u99 99),(R u65 Z233 65)⟩,⟨Z1160,Z5330,Z1160,Z1160⟩,⟨(R u118 Z1953 118),Z6464,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2671,Z7129,Z2671,Z2671⟩⟩,⟨⟨(R Z401 u68 68),Z3764,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨(R u89 Z1337 89),Z5597,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2115,(R Z6738 u68 68),Z2115,Z2115⟩,⟨(R Z2838 u115 115),(R Z7262 u99 99),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z676,Z4120,Z676,Z676⟩,⟨(R u89 Z1509 89),Z5825,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u112 Z2279 112),(R (R Z6839 u68 68) u99 99),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3054,Z7505,Z3054,Z3054⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4793,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1723,Z6088,Z1723,Z1723⟩,⟨(R u48 Z2403 48),Z6981,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3224,Z7629,Z3224,Z3224⟩⟩⟩,⟨⟨⟨Z277,Z3531,Z277,Z277⟩,⟨Z1190,Z5381,Z1190,Z1190⟩,⟨Z1988,Z6564,Z1988,Z1988⟩,⟨(R u118 (R u113 Z2708 113) 118),Z7154,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z501,Z3827,Z501,Z501⟩,⟨(R u89 Z1388 89),Z5684,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2158,(R Z6757 u68 68),Z2158,Z2158⟩,⟨(R u113 Z2927 113),Z7411,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z721,Z4276,Z721,Z721⟩,⟨(R u96 Z1556 96),Z5855,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2312,(R Z6857 u68 68),Z2312,Z2312⟩,⟨Z3099,(R Z7537 u99 99),Z3099,Z3099⟩⟩,⟨⟨(R Z1036 u68 68),Z4902,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u3 Z1772 3),Z6168,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u112 Z2435 112),Z7016,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3264,Z7661,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z298,Z3641,Z298,Z298⟩,⟨(R u32 Z1212 32),Z5427,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2026 u99 99),Z6628,(R Z2026 u99 99),(R Z2026 u99 99)⟩,⟨(R u118 Z2774 118),Z7202,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z3860,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u32 Z1414 32),Z5742,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2182,(R Z6791 u68 68),Z2182,Z2182⟩,⟨Z2973,(R Z7444 u99 99),Z2973,Z2973⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4468,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1600 96),Z5942,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2338,(R Z6882 u68 68),Z2338,Z2338⟩,⟨Z3135,Z7571,Z3135,Z3135⟩⟩,⟨⟨Z1083,Z5053,Z1083,Z1083⟩,⟨(R Z1865 u99 99),Z6324,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u112 Z2482 112),(R Z7073 u99 99),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3335,(R Z7733 u99 99),Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3375,(R Z7739 u99 99),(R u65 Z30 65)⟩,⟨(R Z1093 u81 81),Z5095,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R Z1870 u68 68),Z6352,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u113 Z2508 113),Z7080,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z309,Z3663,Z309,Z309⟩,⟨(R u32 Z1221 32),Z5474,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2035 48),Z6660,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u118 Z2780 118),Z7211,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z591,Z3868,Z591,Z591⟩,⟨(R u32 Z1431 32),Z5760,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2187,(R (R Z6797 u68 68) u99 99),Z2187,Z2187⟩,⟨Z2991,Z7451,Z2991,Z2991⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4572,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1605 96),(R Z5971 u68 68),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2343,Z6904,Z2343,Z2343⟩,⟨Z3144,Z7577,Z3144,Z3144⟩⟩⟩,⟨⟨⟨(R u3 Z151 3),Z3441,(R Z7775 u99 99),(R u3 Z151 3)⟩,⟨Z1133,Z5192,Z1133,Z1133⟩,⟨Z1925,Z6420,Z1925,Z1925⟩,⟨Z2628,Z7106,Z2628,Z2628⟩⟩,⟨⟨Z356,Z3710,Z356,Z356⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5561,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u112 Z2073 112),(R Z6723 u68 68),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2809 u51 51),Z7235,(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨Z652,Z3976,Z652,Z652⟩,⟨(R u89 Z1498 89),Z5787,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2247 48),(R Z6816 u68 68),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3031,Z7491,Z3031,Z3031⟩⟩,⟨⟨(R Z933 u81 81),Z4708,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u96 Z1649 96),(R Z6028 u68 68),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2375 112),(R Z6962 u99 99),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u118 Z3189 118),Z7606,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩⟩,⟨⟨⟨Z247,Z3493,Z7799,Z247⟩,⟨Z1175,Z5339,Z1175,Z1175⟩,⟨(R u118 Z1960 118),Z6488,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R Z2676 u115 115),(R Z7137 u99 99),(R Z2676 u115 115),(R Z2676 u115 115)⟩⟩,⟨⟨Z471,Z3773,Z471,Z471⟩,⟨(R u89 Z1342 89),Z5637,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R Z2134 u73 73),(R Z6744 u68 68),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R Z2866 u54 54),Z7271,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z695,Z4164,Z695,Z695⟩,⟨(R u32 Z1520 32),Z5832,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2287 112),(R Z6845 u68 68),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3068,Z7524,Z3068,Z3068⟩⟩,⟨⟨Z1001,Z4837,Z1001,Z1001⟩,⟨Z1749,Z6112,Z1749,Z1749⟩,⟨(R u48 Z2408 48),Z6999,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3248,Z7649,Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z285,Z3613,Z285,Z285⟩,⟨Z1195,Z5396,Z1195,Z1195⟩,⟨Z1996,(R Z6576 u99 99),Z1996,Z1996⟩,⟨(R u113 Z2719 113),Z7161,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z506 u73 73),Z3832,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u75 Z1396 75),Z5706,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2166,(R Z6763 u68 68),Z2166,Z2166⟩,⟨(R u113 Z2936 113),Z7417,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z748,Z4332,Z748,Z748⟩,⟨(R u96 Z1561 96),Z5862,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2326,(R Z6863 u68 68),Z2326,Z2326⟩,⟨Z3105,Z7548,Z3105,Z3105⟩⟩,⟨⟨(R Z1041 u68 68),Z4945,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1821,(R Z6200 u99 99),Z1821,Z1821⟩,⟨(R u48 Z2461 48),Z7033,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7667,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3394,Z7745,(R u65 Z68 65)⟩,⟨Z1100,Z5143,Z1100,Z1100⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z6368 u99 99),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u113 Z2518 113),(R Z7086 u99 99),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z335,Z3670,Z335,Z335⟩,⟨(R u96 Z1236 96),Z5507,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2044 48),Z6692,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u118 Z2784 118),Z7217,(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨(R Z617 u68 68),Z3872,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u96 Z1445 96),Z5767,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2201,(R Z6802 u68 68),Z2201,Z2201⟩,⟨Z2996,(R Z7455 u99 99),Z2996,Z2996⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4596,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1627 32),(R Z5978 u68 68),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2347,(R Z6937 u99 99),Z2347,Z2347⟩,⟨Z3151,Z7591,Z3151,Z3151⟩⟩⟩,⟨⟨⟨Z161,Z3449,(R Z7780 u99 99),Z161⟩,⟨(R u118 Z1139 118),Z5291,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1937,Z6428,Z1937,Z1937⟩,⟨Z2648,Z7111,Z2648,Z2648⟩⟩,⟨⟨Z377,Z3756,Z377,Z377⟩,⟨Z1307,Z5565,Z1307,Z1307⟩,⟨Z2083,(R Z6729 u68 68),Z2083,Z2083⟩,⟨Z2822,Z7250,Z2822,Z2822⟩⟩,⟨⟨Z660,Z4020,Z660,Z660⟩,⟨Z1502,Z5801,Z1502,Z1502⟩,⟨(R u48 Z2255 48),(R Z6821 u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3044,Z7495,Z3044,Z3044⟩⟩,⟨⟨(R u3 Z944 3),Z4744,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨(R u96 Z1656 96),Z6062,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2385 112),Z6967,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u118 Z3201 118),Z7611,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩⟩,⟨⟨⟨Z267,Z3506,Z7814,Z267⟩,⟨Z1181,Z5363,Z1181,Z1181⟩,⟨(R u118 Z1967 118),Z6540,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2681,(R Z7142 u99 99),Z2681,Z2681⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3797,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1350,Z5651,Z1350,Z1350⟩,⟨Z2139,(R Z6749 u68 68),Z2139,Z2139⟩,⟨Z2876,Z7401,Z2876,Z2876⟩⟩,⟨⟨Z704,Z4212,Z704,Z704⟩,⟨(R u32 Z1533 32),Z5837,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2303,(R (R Z6849 u68 68) u99 99),Z2303,Z2303⟩,⟨Z3080,Z7529,Z3080,Z3080⟩⟩,⟨⟨Z1016,Z4867,Z1016,Z1016⟩,⟨Z1756,Z6132,Z1756,Z1756⟩,⟨(R u112 Z2428 112),(R Z7005 u99 99),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3254,(R Z7653 u99 99),Z3254,Z3254⟩⟩⟩,⟨⟨⟨Z290,Z3619,Z290,Z290⟩,⟨Z1199,Z5402,Z1199,Z1199⟩,⟨Z2013,(R Z6596 u99 99),Z2013,Z2013⟩,⟨(R u113 Z2726 113),Z7171,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z510 u73 73),Z3849,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u89 (R u75 Z1400 75) 89),Z5726,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨Z2170,(R Z6783 u68 68),Z2170,Z2170⟩,⟨Z2958,(R Z7425 u99 99),Z2958,Z2958⟩⟩,⟨⟨(R u75 Z763 75),Z4352,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u32 Z1575 32),Z5870,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2330,(R Z6868 u68 68),Z2330,Z2330⟩,⟨Z3115,Z7562,Z3115,Z3115⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5001,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1831,Z6221,Z1831,Z1831⟩,⟨(R u112 Z2473 112),Z7046,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3318,Z7672,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u68 68),Z3412,Z7753,(R Z87 u68 68)⟩,⟨Z1122,Z5160,Z1122,Z1122⟩,⟨Z1905,Z6392,Z1905,Z1905⟩,⟨(R u113 Z2551 113),Z7094,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z346,Z3684,Z346,Z346⟩,⟨(R u96 Z1244 96),Z5534,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2050 48),Z6708,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2789,Z7223,Z2789,Z2789⟩⟩,⟨⟨Z628,Z3876,Z628,Z628⟩,⟨(R u96 Z1452 96),Z5773,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u75 Z2219 75),(R Z6806 u68 68),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3005,(R Z7460 u99 99),Z3005,Z3005⟩⟩,⟨⟨Z922,Z4644,Z922,Z922⟩,⟨(R u32 Z1636 32),(R Z5992 u68 68),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2351 48),Z6947,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3156,(R Z7597 u99 99),Z3156,Z3156⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3455,(R Z7785 u99 99),(R u65 Z227 65)⟩,⟨Z1148,Z5312,Z1148,Z1148⟩,⟨(R Z1948 u54 54),Z6448,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7116,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z383,Z3761,Z383,Z383⟩,⟨Z1333,Z5583,Z1333,Z1333⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6734 u68 68),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z2834 u115 115),(R Z7258 u99 99),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨(R Z669 u73 73),Z4060,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1506,Z5816,Z1506,Z1506⟩,⟨(R u112 Z2273 112),(R Z6826 u68 68),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3050 u115 115),Z7502,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4769,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6068 u99 99),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2389 112),(R Z6973 u99 99),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3207,Z7617,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3522,Z7851,(R (R Z272 u2 2) u5 5)⟩,⟨Z1187,Z5375,Z1187,Z1187⟩,⟨Z1972,Z6556,Z1972,Z1972⟩,⟨(R u49 Z2698 49),Z7146,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z498,Z3822,Z498,Z498⟩,⟨Z1360,Z5671,Z1360,Z1360⟩,⟨Z2146,(R Z6754 u68 68),Z2146,Z2146⟩,⟨Z2891,Z7407,Z2891,Z2891⟩⟩,⟨⟨Z718,Z4256,Z718,Z718⟩,⟨(R u96 Z1547 96),Z5851,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2309,(R (R Z6854 u68 68) u99 99),Z2309,Z2309⟩,⟨Z3088,(R Z7533 u99 99),Z3088,Z3088⟩⟩,⟨⟨Z1024,Z4883,Z1024,Z1024⟩,⟨Z1762,Z6148,Z1762,Z1762⟩,⟨(R u112 Z2432 112),Z7009,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3260,(R Z7658 u99 99),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z295,Z3635,Z295,Z295⟩,⟨(R u32 Z1206 32),Z5416,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2023,Z6616,Z2023,Z2023⟩,⟨(R u118 Z2771 118),Z7198,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R u75 Z557 75),Z3856,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨Z1404,Z5738,Z1404,Z1404⟩,⟨Z2177,(R Z6787 u68 68),Z2177,Z2177⟩,⟨(R (R Z2968 u50 50) u57 57),Z7431,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z774,Z4436,Z774,Z774⟩,⟨(R u32 Z1581 32),Z5922,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2334,(R Z6879 u68 68),Z2334,Z2334⟩,⟨(R Z3130 u57 57),Z7568,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z1071,Z5035,Z1071,Z1071⟩,⟨Z1844,Z6312,Z1844,Z1844⟩,⟨(R u112 Z2478 112),Z7068,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3328,Z7683,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3433,(R Z7770 u99 99),(R u3 (R u1 Z100 1) 3)⟩,⟨Z1127,Z5182,Z1127,Z1127⟩,⟨Z1920,(R Z6413 u99 99),Z1920,Z1920⟩,⟨(R u118 (R u113 Z2555 113) 118),Z7099,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨(R Z351 u67 67),Z3703,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u89 Z1281 89),Z5548,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2065 112),(R Z6716 u68 68),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2797,(R Z7229 u99 99),Z2797,Z2797⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z3881,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1466,Z5778,Z1466,Z1466⟩,⟨(R u75 Z2231 75),(R Z6811 u68 68),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7486,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z927,Z4672,Z927,Z927⟩,⟨(R u96 Z1644 96),(R Z6000 u68 68),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2361 48),Z6955,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3165,(R Z7602 u99 99),Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3462,(R Z7793 u99 99),(R u65 Z237 65)⟩,⟨Z1161,Z5333,Z1161,Z1161⟩,⟨Z1955,Z6468,Z1955,Z1955⟩,⟨Z2672,Z7131,Z2672,Z2672⟩⟩,⟨⟨Z403,Z3765,Z403,Z403⟩,⟨(R u89 Z1338 89),Z5616,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2121,(R (R Z6739 u68 68) u99 99),Z2121,Z2121⟩,⟨(R Z2839 u115 115),(R Z7263 u99 99),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z677,Z4128,Z677,Z677⟩,⟨(R u89 Z1510 89),Z5826,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u112 Z2280 112),(R Z6840 u68 68),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3055,Z7508,Z3055,Z3055⟩⟩,⟨⟨Z989,Z4803,Z989,Z989⟩,⟨(R (R Z1733 u33 33) u50 50),Z6092,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2404 48),(R Z6992 u99 99),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3232,(R Z7643 u99 99),Z3232,Z3232⟩⟩⟩,⟨⟨⟨Z281,Z3533,Z281,Z281⟩,⟨Z1191,Z5389,Z1191,Z1191⟩,⟨Z1989,Z6568,Z1989,Z1989⟩,⟨(R u118 (R u113 Z2712 113) 118),Z7155,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z502,Z3828,Z502,Z502⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5686,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨Z2159,(R Z6758 u68 68),Z2159,Z2159⟩,⟨(R u113 (R u89 Z2928 89) 113),Z7413,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z723,Z4280,Z723,Z723⟩,⟨(R u96 Z1557 96),Z5856,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2313,(R Z6859 u68 68),Z2313,Z2313⟩,⟨Z3100,(R Z7538 u99 99),Z3100,Z3100⟩⟩,⟨⟨Z1037,Z4903,Z1037,Z1037⟩,⟨(R u3 Z1774 3),Z6186,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u112 Z2436 112),Z7018,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7663,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z299,Z3644,Z299,Z299⟩,⟨(R u32 Z1215 32),Z5430,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2027,Z6632,Z2027,Z2027⟩,⟨(R u118 Z2775 118),Z7205,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R u75 (R Z563 u67 67) 75),Z3861,(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨(R u32 Z1420 32),Z5749,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2183,(R Z6792 u68 68),Z2183,Z2183⟩,⟨Z2984,Z7445,Z2984,Z2984⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4512,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1601 96),(R Z5956 u68 68),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2339,(R Z6883 u68 68),Z2339,Z2339⟩,⟨Z3137,Z7572,Z3137,Z3137⟩⟩,⟨⟨Z1084,Z5055,Z1084,Z1084⟩,⟨(R (R Z1866 u68 68) u99 99),Z6328,(R (R Z1866 u68 68) u99 99),(R (R Z1866 u68 68) u99 99)⟩,⟨(R u112 Z2484 112),Z7075,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3337,(R Z7734 u99 99),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z3378,(R Z7740 u99 99),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨(R Z1094 u81 81),Z5101,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1871,Z6356,Z1871,Z1871⟩,⟨(R u113 Z2509 113),Z7081,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z310,Z3665,Z310,Z310⟩,⟨(R u96 Z1229 96),Z5484,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2038 48),Z6664,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u118 Z2781 118),Z7212,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u75 Z594 75),Z3869,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R u32 Z1432 32),Z5762,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2188,(R Z6798 u68 68),Z2188,Z2188⟩,⟨Z2993,Z7452,Z2993,Z2993⟩⟩,⟨⟨Z883,Z4580,Z883,Z883⟩,⟨(R u96 Z1606 96),(R Z5972 u68 68),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2344,Z6907,Z2344,Z2344⟩,⟨Z3145,(R Z7588 u99 99),Z3145,Z3145⟩⟩⟩,⟨⟨⟨Z158,Z3445,(R Z7776 u99 99),Z158⟩,⟨(R u118 Z1134 118),Z5227,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1929,Z6421,Z1929,Z1929⟩,⟨Z2645,Z7108,Z2645,Z2645⟩⟩,⟨⟨Z357,Z3712,Z357,Z357⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z5562,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R u112 Z2074 112),(R Z6724 u68 68),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2810 u51 51),Z7237,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z653,Z3988,Z653,Z653⟩,⟨(R u89 Z1499 89),Z5788,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2248 48),(R Z6817 u68 68),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3032,(R Z7492 u99 99),Z3032,Z3032⟩⟩,⟨⟨(R Z934 u81 81),Z4720,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u96 Z1651 96),Z6036,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2376 112),Z6963,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3190,Z7608,Z3190,Z3190⟩⟩⟩,⟨⟨⟨Z261,Z3495,Z7800,Z261⟩,⟨Z1177,Z5346,Z1177,Z1177⟩,⟨(R u118 Z1962 118),Z6492,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R Z2677 u115 115),(R Z7138 u99 99),(R Z2677 u115 115),(R Z2677 u115 115)⟩⟩,⟨⟨Z472,Z3774,Z472,Z472⟩,⟨(R u89 Z1343 89),Z5642,(R u89 Z1343 89),(R u89 Z1343 89)⟩,⟨(R Z2135 u73 73),(R Z6745 u68 68),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u118 Z2867 118),Z7289,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z697,Z4168,Z697,Z697⟩,⟨(R u32 Z1522 32),Z5833,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2292,(R Z6846 u68 68),Z2292,Z2292⟩,⟨Z3075,Z7525,Z3075,Z3075⟩⟩,⟨⟨Z1002,Z4848,Z1002,Z1002⟩,⟨Z1751,Z6120,Z1751,Z1751⟩,⟨(R u48 Z2409 48),(R Z7001 u99 99),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3250,Z7650,Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z286,Z3615,Z286,Z286⟩,⟨Z1196,Z5397,Z1196,Z1196⟩,⟨Z2001,(R Z6580 u99 99),Z2001,Z2001⟩,⟨(R u113 Z2720 113),Z7168,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z507 u73 73),Z3842,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u89 Z1397 89),Z5707,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2167,(R Z6779 u68 68),Z2167,Z2167⟩,⟨(R u113 (R u89 Z2937 89) 113),Z7419,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨(R Z749 u11 11),Z4336,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1572,Z5865,Z1572,Z1572⟩,⟨Z2327,(R Z6865 u68 68),Z2327,Z2327⟩,⟨Z3107,Z7549,Z3107,Z3107⟩⟩,⟨⟨Z1042,Z4946,Z1042,Z1042⟩,⟨Z1822,Z6205,Z1822,Z1822⟩,⟨(R u48 Z2465 48),Z7038,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7669,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3395,Z7746,(R u65 Z69 65)⟩,⟨Z1101,Z5150,Z1101,Z1101⟩,⟨(R (R Z1897 u5 5) u33 33),Z6372,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),Z7087,(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩⟩,⟨⟨Z336,Z3672,Z336,Z336⟩,⟨(R u96 Z1238 96),Z5508,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2045 48),Z6696,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u118 Z2785 118),(R Z7218 u99 99),(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨Z618,Z3873,Z618,Z618⟩,⟨(R u96 Z1446 96),Z5768,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2203,(R Z6803 u68 68),Z2203,Z2203⟩,⟨Z2997,(R Z7457 u99 99),Z2997,Z2997⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4616,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1628 32),(R Z5979 u68 68),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2348,Z6939,Z2348,Z2348⟩,⟨Z3152,Z7593,Z3152,Z3152⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3451,(R Z7781 u99 99),(R u65 Z221 65)⟩,⟨(R u118 Z1140 118),Z5297,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1942,Z6436,Z1942,Z1942⟩,⟨(R (R Z2649 u50 50) u51 51),Z7112,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z378,Z3758,Z378,Z378⟩,⟨Z1327,Z5580,Z1327,Z1327⟩,⟨Z2084,(R Z6730 u68 68),Z2084,Z2084⟩,⟨Z2823,Z7254,Z2823,Z2823⟩⟩,⟨⟨(R Z665 u73 73),Z4024,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u89 Z1503 89),Z5810,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u48 Z2259 48),(R Z6822 u68 68),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3046 u115 115),Z7497,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u3 Z953 3),Z4758,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨(R u96 Z1657 96),Z6063,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2386 112),Z6968,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u118 Z3202 118),Z7612,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3517,Z7829,(R (R Z268 u2 2) u5 5)⟩,⟨Z1184,Z5369,Z1184,Z1184⟩,⟨Z1968,Z6541,Z1968,Z1968⟩,⟨(R u49 Z2692 49),(R Z7143 u99 99),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3799,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1351,Z5652,Z1351,Z1351⟩,⟨Z2142,(R Z6750 u68 68),Z2142,Z2142⟩,⟨(R u118 Z2878 118),(R Z7402 u99 99),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z705,Z4224,Z705,Z705⟩,⟨(R u32 Z1534 32),Z5842,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2306,(R (R Z6850 u68 68) u99 99),Z2306,Z2306⟩,⟨Z3081,Z7530,Z3081,Z3081⟩⟩,⟨⟨Z1017,Z4869,Z1017,Z1017⟩,⟨Z1759,(R Z6136 u99 99),Z1759,Z1759⟩,⟨(R u112 Z2429 112),(R Z7006 u99 99),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3255,(R Z7654 u99 99),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z291,Z3620,Z291,Z291⟩,⟨Z1200,Z5407,Z1200,Z1200⟩,⟨Z2017,(R Z6600 u99 99),Z2017,Z2017⟩,⟨(R u118 Z2762 118),Z7172,(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨(R u75 Z544 75),Z3852,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u89 Z1401 89),Z5727,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2171,(R (R Z6784 u68 68) u99 99),Z2171,Z2171⟩,⟨Z2959,Z7427,Z2959,Z2959⟩⟩,⟨⟨Z765,Z4364,Z765,Z765⟩,⟨(R u32 Z1576 32),Z5871,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2331,(R Z6870 u68 68),Z2331,Z2331⟩,⟨Z3121,Z7563,Z3121,Z3121⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5014,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1832,Z6224,Z1832,Z1832⟩,⟨(R u112 Z2474 112),Z7047,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3320,Z7674,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3417,Z7765,(R u3 (R u1 Z89 1) 3)⟩,⟨Z1124,Z5164,Z1124,Z1124⟩,⟨Z1906,Z6402,Z1906,Z1906⟩,⟨(R u113 Z2552 113),Z7095,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z347 u67 67),Z3697,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1245 96),Z5537,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2058 112),Z6712,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2790,Z7224,Z2790,Z2790⟩⟩,⟨⟨Z634,Z3877,Z634,Z634⟩,⟨(R u96 Z1456 96),Z5774,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u75 Z2225 75),(R Z6808 u68 68),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3006,Z7466,Z3006,Z3006⟩⟩,⟨⟨Z923,Z4656,Z923,Z923⟩,⟨(R u32 Z1639 32),(R (R Z5993 u68 68) u99 99),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2352 48),(R Z6950 u99 99),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3157,(R Z7598 u99 99),Z3157,Z3157⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3456,(R Z7786 u99 99),(R u65 Z231 65)⟩,⟨Z1152,Z5318,Z1152,Z1152⟩,⟨(R Z1950 u54 54),Z6456,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2669,Z7117,Z2669,Z2669⟩⟩,⟨⟨Z389,Z3762,Z389,Z389⟩,⟨(R u89 Z1335 89),Z5585,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6735 u68 68),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z2835 u115 115),(R Z7259 u99 99),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R Z670 u73 73),Z4084,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1507,Z5823,Z1507,Z1507⟩,⟨(R u112 Z2274 112),(R Z6827 u68 68),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3051 u115 115),(R Z7503 u99 99),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4789,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6072,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2390 112),Z6975,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3211,Z7619,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z275,Z3524,Z275,Z275⟩,⟨Z1188,Z5378,Z1188,Z1188⟩,⟨Z1977,Z6557,Z1977,Z1977⟩,⟨(R u49 Z2699 49),Z7148,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z499,Z3823,Z499,Z499⟩,⟨(R (R Z1381 u11 11) u25 25),Z5679,(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,⟨Z2151,(R (R Z6755 u68 68) u99 99),Z2151,Z2151⟩,⟨(R u113 Z2921 113),Z7409,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z719,Z4264,Z719,Z719⟩,⟨(R u96 Z1548 96),Z5852,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2310,(R (R Z6855 u68 68) u99 99),Z2310,Z2310⟩,⟨Z3092,(R Z7535 u99 99),Z3092,Z3092⟩⟩,⟨⟨Z1028,Z4888,Z1028,Z1028⟩,⟨Z1763,Z6156,Z1763,Z1763⟩,⟨(R u112 Z2433 112),Z7014,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3261,(R Z7659 u99 99),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z296,Z3637,Z296,Z296⟩,⟨(R u32 Z1209 32),Z5417,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2024 u99 99),Z6620,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u118 Z2772 118),Z7200,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z3858,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u75 Z1405 75),Z5740,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2179,(R Z6789 u68 68),Z2179,Z2179⟩,⟨(R (R Z2970 u50 50) u57 57),Z7432,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4444,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1582 32),Z5930,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2335,(R Z6880 u68 68),Z2335,Z2335⟩,⟨(R Z3131 u57 57),(R Z7569 u99 99),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z1076,Z5036,Z1076,Z1076⟩,⟨Z1856,(R Z6316 u99 99),Z1856,Z1856⟩,⟨(R u112 Z2479 112),Z7069,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3331,Z7684,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3434,(R Z7772 u99 99),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u118 Z1128 118),Z5186,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1922,(R Z6414 u99 99),Z1922,Z1922⟩,⟨(R u113 Z2556 113),Z7101,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z352 u67 67),Z3704,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u89 Z1284 89),Z5550,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u112 Z2067 112),(R Z6718 u68 68),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2801,Z7230,Z2801,Z2801⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z3882,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1481,Z5780,Z1481,Z1481⟩,⟨(R Z2236 u99 99),(R Z6812 u68 68),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7487,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z930 u81 81),Z4676,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1645 96),(R Z6008 u68 68),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2362 48),Z6958,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3181,(R Z7603 u99 99),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3488,(R Z7794 u99 99),(R u65 Z238 65)⟩,⟨Z1163,Z5336,Z1163,Z1163⟩,⟨(R u118 Z1956 118),Z6472,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2673,Z7133,Z2673,Z2673⟩⟩,⟨⟨(R Z404 u68 68),Z3767,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u89 Z1339 89),Z5624,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2130,(R Z6740 u68 68),Z2130,Z2130⟩,⟨Z2840,(R Z7264 u99 99),Z2840,Z2840⟩⟩,⟨⟨Z678,Z4132,Z678,Z678⟩,⟨(R u89 Z1511 89),Z5827,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2281 112),(R Z6841 u68 68),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3056,Z7509,Z3056,Z3056⟩⟩,⟨⟨Z992,Z4804,Z992,Z992⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6096,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2405 48),Z6993,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3234,Z7644,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z282,Z3566,Z282,Z282⟩,⟨Z1192,Z5391,Z1192,Z1192⟩,⟨Z1990,(R Z6569 u99 99),Z1990,Z1990⟩,⟨(R u118 (R u113 Z2713 113) 118),Z7156,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z503,Z3829,Z503,Z503⟩,⟨(R u89 Z1390 89),Z5692,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2162,(R Z6760 u68 68),Z2162,Z2162⟩,⟨(R u113 Z2930 113),(R Z7414 u99 99),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z724,Z4288,Z724,Z724⟩,⟨(R u96 Z1558 96),Z5859,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2314,(R Z6860 u68 68),Z2314,Z2314⟩,⟨Z3101,Z7539,Z3101,Z3101⟩⟩,⟨⟨(R Z1038 u68 68),Z4911,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u3 Z1783 3),Z6188,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u112 Z2437 112),Z7020,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7664,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z300,Z3649,Z300,Z300⟩,⟨(R u32 Z1216 32),Z5453,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R Z2028 u99 99),Z6640,(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨(R u118 Z2776 118),(R Z7206 u99 99),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z3862,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u32 Z1424 32),Z5751,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2184,(R Z6793 u68 68),Z2184,Z2184⟩,⟨Z2985,Z7446,Z2985,Z2985⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4536,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1602 96),(R Z5960 u68 68),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2340,Z6888,Z2340,Z2340⟩,⟨Z3138,Z7574,Z3138,Z3138⟩⟩,⟨⟨(R Z1089 u81 81),Z5056,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R (R Z1867 u68 68) u99 99),Z6336,(R (R Z1867 u68 68) u99 99),(R (R Z1867 u68 68) u99 99)⟩,⟨(R u112 Z2487 112),Z7076,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3339,(R Z7735 u99 99),Z3339,Z3339⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36894 ok36894)
