import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s29802 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 7896161310237346398232) (lf 909817292870205476) (lf 1138821)) (node (lf 102266259726474) (lf 9150566961834990714964) (lf 102266259726474) (lf 102266259726474)) (node (lf 13758931085) (lf 141303217045614) (lf 13758931085) (lf 13758931085)) (node (lf 69826975031351) (lf 8560054940210190172174) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1171471) (lf 9372026939125384740892) (lf 1071950177990721578) (lf 1171471)) (node (lf 16174686377) (lf 88520081457164) (lf 16174686377) (lf 16174686377)) (node (lf 102762089264516544363790356) (lf 909811792090447880) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3293453) (lf 747678910191550484) (lf 3293453) (lf 3293453))) (node (node (lf 3691192343) (lf 7822338313941447966760) (lf 3691192343) (lf 3691192343)) (node (lf 4094074909) (lf 107762944606230) (lf 4094074909) (lf 4094074909)) (node (lf 6241869901) (lf 127551536955400) (lf 6241869901) (lf 6241869901)) (node (lf 3195211) (lf 91267652698134) (lf 3195211) (lf 3195211))) (node (node (lf 999903581619609754) (lf 9150512902146787754038) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 112713432342661) (lf 1044926383820439590) (lf 112713432342661) (lf 112713432342661)) (node (lf 62129453998121) (lf 882782500697964556) (lf 62129453998121) (lf 62129453998121)) (node (lf 3506557) (lf 8560054946807259938842) (lf 3506557) (lf 3506557)))) (node (node (node (lf 319503) (lf 7600770212876601507868) (lf 882796794214907942) (lf 319503)) (node (lf 12684992677) (lf 9372063002007264231514) (lf 12684992677) (lf 12684992677)) (node (lf 131405666967755) (lf 76973598670856) (lf 131405666967755) (lf 131405666967755)) (node (lf 69827377979451) (lf 8781559984283183562766) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 927837191354318991) (lf 7379517371482252951582) (lf 1071964470836346948) (lf 927837191354318991)) (node (lf 11363716799950966136868) (lf 88520215674894) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 65426781003799) (lf 765703198936973320) (lf 65426781003799) (lf 65426781003799)) (node (lf 3293467) (lf 891794095583313940) (lf 3293467) (lf 3293467))) (node (node (lf 32437673631771) (lf 7822338316140471222316) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341807) (lf 17247977494) (lf 4228341807) (lf 4228341807)) (node (lf 16980353229) (lf 6124985642184786214924) (lf 16980353229) (lf 16980353229)) (node (lf 3359063) (lf 107760327360534) (lf 3359063) (lf 3359063))) (node (node (lf 99517413531813) (lf 7896134307331279798330) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120453701) (lf 93469293559850) (lf 44535120453701) (lf 44535120453701)) (node (lf 8255266891) (lf 76973733462028) (lf 8255266891) (lf 8255266891)) (node (lf 8043492064049366286352) (lf 8781541976481743814682) (lf 8043492064049366286352) (lf 8043492064049366286352)))) (node (node (node (lf 13624254603) (lf 7379481341585722294300) (lf 8781695105466144456742) (lf 13624254603)) (node (lf 131403519221903) (lf 88520215609352) (lf 131403519221903) (lf 131403519221903)) (node (lf 5436465229) (lf 78073512968200) (lf 5436465229) (lf 5436465229)) (node (lf 14020102025499227422780) (lf 747678904554274836) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1220755) (lf 8855364983772758523934) (lf 108859436449862) (lf 1220755)) (node (lf 8120639543) (lf 1157552657113350158) (lf 8120639543) (lf 8120639543)) (node (lf 5973286937) (lf 93466273333256) (lf 5973286937) (lf 5973286937)) (node (lf 3522857) (lf 81371780251668) (lf 3522857) (lf 3522857))) (node (node (lf 8043492070650799079562) (lf 7896134300734210031662) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 17114325151) (lf 1157555956453589018) (lf 17114325151) (lf 17114325151)) (node (lf 14967070879) (lf 76973598752780) (lf 14967070879) (lf 14967070879)) (node (lf 3211625) (lf 7785299990) (lf 3211625) (lf 3211625))) (node (node (lf 12215238823) (lf 9372062984415078187066) (lf 12215238823) (lf 12215238823)) (node (lf 972891882211819716) (lf 141300398506052) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 69826438094895) (lf 882783596853772302) (lf 69826438094895) (lf 69826438094895)) (node (lf 8043735258429244735504) (lf 84670315135002) (lf 8043735258429244735504) (lf 8043735258429244735504)))) (node (node (node (lf 112710479093899) (lf 9150422815860589019164) (lf 891806192895574058) (lf 112710479093899)) (node (lf 3288719405) (lf 108862456250376) (lf 3288719405) (lf 3288719405)) (node (lf 16174948553) (lf 91262015422472) (lf 16174948553) (lf 16174948553)) (node (lf 1056889) (lf 693635711978651668) (lf 1056889) (lf 1056889))) (node (node (lf 99516339658901) (lf 9297942731852075089960) (lf 1071967769908330570) (lf 99516339658901)) (node (lf 67624059232299) (lf 1157532866306408468) (lf 67624059232299) (lf 67624059232299)) (node (lf 52232909840411) (lf 108859570569224) (lf 52232909840411) (lf 52232909840411)) (node (lf 3473729) (lf 882795691481792534) (lf 3473729) (lf 3473729))) (node (node (lf 121508719730843) (lf 9372062977818008420398) (lf 121508719730843) (lf 121508719730843)) (node (lf 1548465) (lf 1157555957124677668) (lf 1548465) (lf 1548465)) (node (lf 2105567) (lf 6272640659568023879692) (lf 2105567) (lf 2105567)) (node (lf 3309943) (lf 738675006787321882) (lf 3309943) (lf 3309943))) (node (node (lf 1044936279962468516) (lf 9372062992111659581512) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 119860593516682) (lf 1044946175029739594) (lf 119860593516682) (lf 119860593516682)) (node (lf 13577380161131920359472) (lf 693632416128122894) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 6715371531134182948888) (lf 765702104525652004) (lf 6715371531134182948888) (lf 6715371531134182948888))))) (node (node (node (node (lf 10000375941) (lf 9371927857734559154200) (lf 1071946879053185060) (lf 10000375941)) (node (lf 24741897609229) (lf 9372081013107238862932) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523139655) (lf 17247977590) (lf 44535523139655) (lf 44535523139655)) (node (lf 1684415537855774774) (lf 765690010166181902) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 43432789811215) (lf 6862945487022662680606) (lf 7453376426261984362564) (lf 43432789811215)) (node (lf 1499317) (lf 1157515273583230988) (lf 1499317) (lf 1499317)) (node (lf 121510330671253) (lf 84670180179976) (lf 121510330671253) (lf 121510330671253)) (node (lf 3490065) (lf 765693306016710676) (lf 3490065) (lf 3490065))) (node (node (lf 5838725143) (lf 7896161319033439420456) (lf 5838725143) (lf 5838725143)) (node (lf 8389107741) (lf 141300532297750) (lf 8389107741) (lf 8389107741)) (node (lf 8389369941) (lf 7919796232) (lf 8389369941) (lf 8389369941)) (node (lf 3391821) (lf 93463991631894) (lf 3391821) (lf 3391821))) (node (node (lf 270367) (lf 9298140897932261146678) (lf 270367) (lf 270367)) (node (lf 112163609419908) (lf 1071947979437228070) (lf 112163609419908) (lf 112163609419908)) (node (lf 136905372803273) (lf 8560181039900245147660) (lf 136905372803273) (lf 136905372803273)) (node (lf 3506559) (lf 765696607235948570) (lf 3506559) (lf 3506559)))) (node (node (node (lf 581671) (lf 8855148809891132719132) (lf 891803991187963942) (lf 581671)) (node (lf 61026184060971) (lf 9372081028500401651824) (lf 61026184060971) (lf 61026184060971)) (node (lf 122609439695047) (lf 693632409685573640) (lf 122609439695047) (lf 122609439695047)) (node (lf 69827243630683) (lf 1044913185855520782) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 26939175854089) (lf 7600896314765679738910) (lf 1071964471373447236) (lf 26939175854089)) (node (lf 12148056213) (lf 747686058359308302) (lf 12148056213) (lf 12148056213)) (node (lf 122060287959238) (lf 91264968343560) (lf 122060287959238) (lf 122060287959238)) (node (lf 3490077) (lf 891794097999233044) (lf 3490077) (lf 3490077))) (node (node (lf 1270064576834273307) (lf 9372026947921477763116) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4228243487) (lf 765700457674129434) (lf 4228243487) (lf 4228243487)) (node (lf 6376087631) (lf 8559955859918876213260) (lf 6376087631) (lf 6376087631)) (node (lf 3440993) (lf 1071965570347876374) (lf 3440993) (lf 3440993))) (node (node (lf 94569275629700) (lf 8043744288718243676218) (lf 94569275629700) (lf 94569275629700)) (node (lf 57729259986953) (lf 1157555957527330858) (lf 57729259986953) (lf 57729259986953)) (node (lf 16980517037) (lf 76974002176012) (lf 16980517037) (lf 16980517037)) (node (lf 9371729694952907980816) (lf 8781559990880253329434) (lf 9371729694952907980816) (lf 9371729694952907980816)))) (node (node (node (lf 11476885643) (lf 7822230220953321111580) (lf 7453367404769078444074) (lf 11476885643)) (node (lf 105015105904783) (lf 141297176444936) (lf 105015105904783) (lf 105015105904783)) (node (lf 5436448841) (lf 765693303332175880) (lf 5436448841) (lf 5436448841)) (node (lf 2089087) (lf 909808493555531796) (lf 2089087) (lf 2089087))) (node (node (lf 46731190542357) (lf 8855419026968287068190) (lf 1071965570750857286) (lf 46731190542357)) (node (lf 8120639529) (lf 141296774594574) (lf 8120639529) (lf 8120639529)) (node (lf 16711885015) (lf 909834881834975240) (lf 16711885015) (lf 16711885015)) (node (lf 3326251) (lf 765696601867108374) (lf 3326251) (lf 3326251))) (node (node (lf 8043618172539877081226) (lf 9298086850338686091310) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 499769) (lf 141297579900954) (lf 499769) (lf 499769)) (node (lf 17114587343) (lf 6272586616372495335436) (lf 17114587343) (lf 17114587343)) (node (lf 3285391) (lf 127551268519958) (lf 3285391) (lf 3285391))) (node (node (lf 57727112241161) (lf 9371873840927309676616) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044953874766045380) (lf 1157536168196784198) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 140203907735759) (lf 1044913185855029262) (lf 140203907735759) (lf 140203907735759)) (node (lf 9372026932528314974224) (lf 7231871364596804927524) (lf 9372026932528314974224) (lf 9372026932528314974224)))) (node (node (node (lf 112709673787525) (lf 9371846795140289593372) (lf 909820591002435626) (lf 112709673787525)) (node (lf 3288702993) (lf 141300800765960) (lf 3288702993) (lf 3288702993)) (node (lf 1522266157846528083) (lf 111055640641544) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 2105593) (lf 693635714394570772) (lf 2105593) (lf 2105593))) (node (node (lf 99516339626117) (lf 8855256902879259574312) (lf 130850071887954) (lf 99516339626117)) (node (lf 67623924883483) (lf 141297176952852) (lf 67623924883483) (lf 67623924883483)) (node (lf 67626072694811) (lf 1071967769371164680) (lf 67626072694811) (lf 67626072694811)) (node (lf 3178821) (lf 1071946878649925654) (lf 3178821) (lf 3178821))) (node (node (lf 8117414157133615939724) (lf 8043681235024925491252) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1515681) (lf 765703206922960934) (lf 1515681) (lf 1515681)) (node (lf 2105565) (lf 747674511876603916) (lf 2105565) (lf 2105565)) (node (lf 3473785) (lf 738675009471676442) (lf 3473785) (lf 3473785))) (node (node (lf 32438747504683) (lf 8855401038958056620110) (lf 32438747504683) (lf 32438747504683)) (node (lf 12249052440094493458444) (lf 141300801126474) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16175145169) (lf 8781388847497343172622) (lf 16175145169) (lf 16175145169)) (node (lf 7379481339386699038744) (lf 8781532974780047196196) (lf 7379481339386699038744) (lf 7379481339386699038744))))) (node (node (node (node (lf 13221666949) (lf 6198817663272125448220) (lf 7305676356389798494246) (lf 13221666949)) (node (lf 103915460059301) (lf 9372026971011221946454) (lf 103915460059301) (lf 103915460059301)) (node (lf 43435743043599) (lf 693631310173929480) (lf 43435743043599) (lf 43435743043599)) (node (lf 113643749955258445145505848) (lf 882783600209592334) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 43433863667727) (lf 6862963501421172195358) (lf 891820486278299716) (lf 43433863667727)) (node (lf 1532087) (lf 1157552656979132428) (lf 1532087) (lf 1532087)) (node (lf 118761551593620) (lf 882795691481792520) (lf 118761551593620) (lf 118761551593620)) (node (lf 3326229) (lf 765693308432629780) (lf 3326229) (lf 3326229))) (node (node (lf 84628054252200188107210772) (lf 9372026945722454507560) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16980091067) (lf 17247649814) (lf 16980091067) (lf 16980091067)) (node (lf 8389369885) (lf 7453124193896525578252) (lf 8389369885) (lf 8389369885)) (node (lf 3162451) (lf 93466407550998) (lf 3162451) (lf 3162451))) (node (node (lf 1319071) (lf 9372062982216054931510) (lf 1319071) (lf 1319071)) (node (lf 5839069255) (lf 141298385207334) (lf 5839069255) (lf 5839069255)) (node (lf 136355549880520) (lf 891789700221157388) (lf 136355549880520) (lf 136355549880520)) (node (lf 7895891089861657165840) (lf 8560172040397571784730) (lf 7895891089861657165840) (lf 7895891089861657165840)))) (node (node (node (lf 4899151881) (lf 6862945485923151052828) (lf 909818389697478694) (lf 4899151881)) (node (lf 61026049810447) (lf 88521021857818) (lf 61026049810447) (lf 61026049810447)) (node (lf 122609439694991) (lf 882783596853706760) (lf 122609439694991) (lf 122609439694991)) (node (lf 13946306041455445885018) (lf 1071934784425279502) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 82209907429036952849072140) (lf 8855274911780210950174) (lf 909835981883523142) (lf 82209907429036952849072140)) (node (lf 1499191) (lf 882794047180668942) (lf 1499191) (lf 1499191)) (node (lf 14899929286) (lf 91267384262664) (lf 14899929286) (lf 14899929286)) (node (lf 3178789) (lf 8781559987581718446100) (lf 3178789) (lf 3178789))) (node (node (lf 102814874558603) (lf 7600896323561772761134) (lf 102814874558603) (lf 102814874558603)) (node (lf 12819325103) (lf 1157533966220705818) (lf 12819325103) (lf 12819325103)) (node (lf 8523604055) (lf 738667307118805004) (lf 8523604055) (lf 8523604055)) (node (lf 3539297) (lf 111056177938454) (lf 3539297) (lf 3539297))) (node (node (lf 30239724216359) (lf 8855419042361449857082) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135754527527676485861384) (lf 93469293887530) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16913399980) (lf 8781316789903305113614) (lf 16913399980) (lf 16913399980)) (node (lf 9297996761853464100880) (lf 84670314856474) (lf 9297996761853464100880) (lf 9297996761853464100880)))) (node (node (node (lf 1155085) (lf 8043600157037493141532) (lf 882798993238163498) (lf 1155085)) (node (lf 131404458746023) (lf 141297579147272) (lf 131404458746023) (lf 131404458746023)) (node (lf 7583965201) (lf 81369363546120) (lf 7583965201) (lf 7583965201)) (node (lf 115457138711701987074490430) (lf 81371779481620) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1243039680132481045) (lf 9298239963929923944478) (lf 108859839381574) (lf 1243039680132481045)) (node (lf 12416639129) (lf 141297176461332) (lf 12416639129) (lf 12416639129)) (node (lf 14564368537) (lf 107759924707336) (lf 14564368537) (lf 14564368537)) (node (lf 3522861) (lf 84667898478614) (lf 3522861) (lf 3522861))) (node (node (lf 33537051025421) (lf 9371900848231422787630) (lf 33537051025421) (lf 33537051025421)) (node (lf 1056817) (lf 1157518573728776228) (lf 1056817) (lf 1056817)) (node (lf 778321) (lf 8781343810401557757964) (lf 778321) (lf 778321)) (node (lf 3482023) (lf 130850071887894) (lf 3482023) (lf 3482023))) (node (node (lf 97318121824421) (lf 9371909869724328706120) (lf 97318121824421) (lf 97318121824421)) (node (lf 1486246157188972619) (lf 1157555959406379078) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 139654084813006) (lf 78073513033742) (lf 139654084813006) (lf 139654084813006)) (node (lf 6862891440528599253016) (lf 747687706016137252) (lf 6862891440528599253016) (lf 6862891440528599253016)))) (node (node (node (lf 112711552835717) (lf 7896161312436369653788) (lf 1071950177185185834) (lf 112711552835717)) (node (lf 11879702701) (lf 130852689133576) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 7784808456) (lf 1744981) (lf 1744981)) (node (lf 3350935) (lf 7305649324896429572116) (lf 3350935) (lf 3350935))) (node (node (lf 7822122132367603810436) (lf 8043618178033072422952) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819325099) (lf 88520619147284) (lf 12819325099) (lf 12819325099)) (node (lf 122060556427466) (lf 127550328815624) (lf 122060556427466) (lf 122060556427466)) (node (lf 3342661) (lf 765703198936973334) (lf 3342661) (lf 3342661))) (node (node (lf 52228882915351) (lf 9372062981116543303732) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105505) (lf 891803996489564198) (lf 2105505) (lf 2105505)) (node (lf 1777825) (lf 8560054939110678544396) (lf 1777825) (lf 1777825)) (node (lf 3244411) (lf 7453232287984164061210) (lf 3244411) (lf 3244411))) (node (node (lf 1342130966965370923) (lf 9371927887421373104206) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 121509793849541) (lf 17247928402) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727597867061) (lf 7231871352502177021966) (lf 68727597867061) (lf 68727597867061)) (node (lf 9371765728147973521432) (lf 7453376408669798318116) (lf 9371765728147973521432) (lf 9371765728147973521432))))) (node (node (node (node (lf 188425) (lf 6715326497336932417564) (lf 7453367402570055188518) (lf 188425)) (node (lf 11611234445) (lf 9150666044325327929434) (lf 11611234445) (lf 11611234445)) (node (lf 61028197523471) (lf 909804095508938760) (lf 61028197523471) (lf 61028197523471)) (node (lf 1153058409375531192) (lf 891790799330131982) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 113811198828687) (lf 7600842271570151194654) (lf 909834884653596740) (lf 113811198828687)) (node (lf 1482805) (lf 141296640376844) (lf 1482805) (lf 1482805)) (node (lf 65426915254355) (lf 1071946878649925640) (lf 65426915254355) (lf 65426915254355)) (node (lf 3490073) (lf 882786896328556564) (lf 3490073) (lf 3490073))) (node (node (lf 972878685320454292) (lf 7600842279266732589100) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12684992669) (lf 10805477398) (lf 12684992669) (lf 12684992669)) (node (lf 14832853149) (lf 639588120685297676) (lf 14832853149) (lf 14832853149)) (node (lf 3293523) (lf 107757643005974) (lf 3293523) (lf 3293523))) (node (node (lf 1351717) (lf 9150485882748046737466) (lf 1351717) (lf 1351717)) (node (lf 13826064583) (lf 1157532867782803498) (lf 13826064583) (lf 13826064583)) (node (lf 1117024664621220008) (lf 909804098730672140) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 7822122127965194256400) (lf 882790197547794458) (lf 7822122127965194256400) (lf 7822122127965194256400)))) (node (node (node (lf 40134926082057) (lf 7822194192156302082076) (lf 1044926379995054118) (lf 40134926082057)) (node (lf 97318524510351) (lf 76968028635144) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092566125297862) (lf 1044913185854963720) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2072701) (lf 78073513803790) (lf 2072701) (lf 2072701))) (node (node (lf 936836693155233932) (lf 7822320294045380313118) (lf 909835984299442246) (lf 936836693155233932)) (node (lf 12416639143) (lf 909815644944941070) (lf 12416639143) (lf 12416639143)) (node (lf 5973385289) (lf 909820588183601160) (lf 5973385289) (lf 5973385289)) (node (lf 3326245) (lf 8781695095570539806740) (lf 3326245) (lf 3326245))) (node (node (lf 120407194820747) (lf 7600959373956556062766) (lf 120407194820747) (lf 120407194820747)) (node (lf 12819292319) (lf 141297579606042) (lf 12819292319) (lf 12819292319)) (node (lf 8523603999) (lf 891789696731103244) (lf 8523603999) (lf 8523603999)) (node (lf 3260771) (lf 111058593857558) (lf 3260771) (lf 3260771))) (node (node (lf 100617059377319) (lf 9150666026733141884986) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107132035271) (lf 1157552660737228868) (lf 128107132035271) (lf 128107132035271)) (node (lf 1957999) (lf 693632409685639182) (lf 1957999) (lf 1957999)) (node (lf 9371846788543219826704) (lf 1044919784133427226) (lf 9371846788543219826704) (lf 9371846788543219826704)))) (node (node (node (lf 1207006483456327693) (lf 7600896313666168111132) (lf 891806190211219498) (lf 1207006483456327693)) (node (lf 8781442908838841073806) (lf 93469293232136) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027448465) (lf 81371779465224) (lf 14027448465) (lf 14027448465)) (node (lf 1153061708313116862) (lf 6272586620770541846548) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 117108257235091) (lf 7379481348182792060968) (lf 111058593923146) (lf 117108257235091)) (node (lf 16711622837) (lf 765700457271476244) (lf 16711622837) (lf 16711622837)) (node (lf 67626206978131) (lf 108857154650120) (lf 67626206978131) (lf 67626206978131)) (node (lf 3350935) (lf 84670314397718) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663781805736280076) (lf 9371927869829187059758) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564849) (lf 141298250694692) (lf 1564849) (lf 1564849)) (node (lf 106390194915959185433296928) (lf 6125057699778824273932) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3309941) (lf 6125057707475405668378) (lf 3309941) (lf 3309941))) (node (node (lf 128105521160357) (lf 9371927884122838220872) (lf 128105521160357) (lf 128105521160357)) (node (lf 119860593524939) (lf 108862456676422) (lf 119860593524939) (lf 119860593524939)) (node (lf 139654017433774) (lf 693632413443768334) (lf 139654017433774) (lf 139654017433774)) (node (lf 6862900447727854010392) (lf 7453250307880231714852) (lf 6862900447727854010392) (lf 6862900447727854010392)))) (node (node (node (lf 7527046280383705464964) (lf 9150566931048665137180) (lf 8781695107665167712298) (lf 7527046280383705464964)) (node (lf 11879686313) (lf 10805526536) (lf 11879686313) (lf 11879686313)) (node (lf 64327135158341) (lf 747682203089190920) (lf 64327135158341) (lf 64327135158341)) (node (lf 3514795) (lf 7305658332095684329492) (lf 3514795) (lf 3514795))) (node (node (lf 7822230220957885309060) (lf 7600959370658021179432) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4094124085) (lf 91270269943830) (lf 4094124085) (lf 4094124085)) (node (lf 120960977551514) (lf 8187953160) (lf 120960977551514) (lf 120960977551514)) (node (lf 3424585) (lf 91264968343574) (lf 3424585) (lf 3424585))) (node (node (lf 86441664369572614550798350) (lf 8855337975369133785142) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 178125984563269) (lf 91264968343585) (lf 178125984563269) (lf 178125984563269)) (node (lf 2900074) (lf 7305793435686459179020) (lf 2900074) (lf 2900074)) (node (lf 3391869) (lf 7231889373497756303386) (lf 3391869) (lf 3391869))) (node (node (lf 837765199746654346) (lf 9372062995410194464846) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 13758980237) (lf 141302814376040) (lf 13758980237) (lf 13758980237)) (node (lf 1675407238955171892) (lf 7231889366900686536718) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 7822320290746845429784) (lf 891802894360690724) (lf 7822320290746845429784) (lf 7822320290746845429784)))))) (node (node (node (node (node (lf 1204357) (lf 8043735262827291246616) (lf 1071946878650302500) (lf 1204357)) (node (lf 1417261) (lf 9371927890719907987540) (lf 1417261) (lf 1417261)) (node (lf 14832738445) (lf 141303217078382) (lf 14832738445) (lf 14832738445)) (node (lf 1684415537923154006) (lf 8781415869095107444750) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 2080514063) (lf 9372062967922403770396) (lf 93466408157226) (lf 2080514063)) (node (lf 16174686353) (lf 141296639590412) (lf 16174686353) (lf 16174686353)) (node (lf 102762974726248130400632852) (lf 84667898478600) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3375377) (lf 7231889370199221420052) (lf 3375377) (lf 3375377))) (node (node (lf 5838675991) (lf 7896134297435675148328) (lf 5838675991) (lf 5838675991)) (node (lf 8389107765) (lf 108856349040662) (lf 8389107765) (lf 8389107765)) (node (lf 8389369947) (lf 130849669234696) (lf 8389369947) (lf 8389369947)) (node (lf 3244363) (lf 882798990016725014) (lf 3244363) (lf 3244363))) (node (node (lf 8191210140627843104910) (lf 7896161326730020814902) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117111478853765) (lf 1157552658723962918) (lf 117111478853765) (lf 117111478853765)) (node (lf 66527500509225) (lf 882782500966400012) (lf 66527500509225) (lf 66527500509225)) (node (lf 3539325) (lf 8781415875692177211418) (lf 3539325) (lf 3539325)))) (node (node (node (lf 581647) (lf 7822131141761518780444) (lf 882796794349125670) (lf 581647)) (node (lf 11611185293) (lf 9372081016405773746266) (lf 11611185293) (lf 11611185293)) (node (lf 114912858300559) (lf 76973732888584) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727732002907) (lf 909805197839646734) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 927837191354310794) (lf 8043600158137004769310) (lf 107759924822084) (lf 927837191354310794)) (node (lf 12416622757) (lf 141296773808142) (lf 12416622757) (lf 12416622757)) (node (lf 65426780905495) (lf 882796790993436680) (lf 65426780905495) (lf 65426780905495)) (node (lf 3391773) (lf 8560181044298291658772) (lf 3391773) (lf 3391773))) (node (node (lf 50029859676187) (lf 8855364991469339918380) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341791) (lf 738678859909857306) (lf 4228341791) (lf 4228341791)) (node (lf 14832738461) (lf 6272559594774731063308) (lf 14832738461) (lf 14832738461)) (node (lf 3318163) (lf 909835981346619414) (lf 3318163) (lf 3318163))) (node (node (lf 95119098552453) (lf 8043708259921224646714) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259987013) (lf 141298653347882) (lf 57729259987013) (lf 57729259987013)) (node (lf 8255266859) (lf 76974001897484) (lf 8255266859) (lf 8255266859)) (node (lf 7822176171160722800656) (lf 891797396399898650) (lf 7822176171160722800656) (lf 7822176171160722800656)))) (node (node (node (lf 10403045515) (lf 8043564128240474112028) (lf 1071947978967466022) (lf 10403045515)) (node (lf 105015105904807) (lf 81366075211784) (lf 105015105904807) (lf 105015105904807)) (node (lf 5436465225) (lf 81365337014280) (lf 5436465225) (lf 5436465225)) (node (lf 14020102025498824769596) (lf 765693303332192276) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1269907) (lf 9371873817837565493278) (lf 108859570667590) (lf 1269907)) (node (lf 3825639465) (lf 1157555955648282638) (lf 3825639465) (lf 3825639465)) (node (lf 8120901657) (lf 93466407550984) (lf 8120901657) (lf 8120901657)) (node (lf 3244331) (lf 81372048687124) (lf 3244331) (lf 3244331))) (node (node (lf 8043618172539944263826) (lf 8043708253324154880046) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 516157) (lf 88521021751322) (lf 516157) (lf 516157)) (node (lf 14967038159) (lf 76973732970508) (lf 14967038159) (lf 14967038159)) (node (lf 3309929) (lf 7919517718) (lf 3309929) (lf 3309929))) (node (node (lf 1384489) (lf 9372080998813587701818) (lf 1384489) (lf 1384489)) (node (lf 1044949476249747652) (lf 909835981346619425) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13503584177088541573166) (lf 891790796242731022) (lf 13503584177088541573166) (lf 13503584177088541573166)) (node (lf 9371900831738748370960) (lf 84670583570458) (lf 9371900831738748370960) (lf 9371900831738748370960)))) (node (node (node (lf 112711552835723) (lf 9297996768450533867548) (lf 909820588720734250) (lf 112711552835723)) (node (lf 3288719401) (lf 141300532297736) (lf 3288719401) (lf 3288719401)) (node (lf 14027399313) (lf 93461307113480) (lf 14027399313) (lf 14027399313)) (node (lf 1056881) (lf 8559982885914686996500) (lf 1056881) (lf 1056881))) (node (node (lf 117108525703317) (lf 9371729708147047514152) (lf 1071967770176766026) (lf 117108525703317)) (node (lf 34638576050203) (lf 891801246838079508) (lf 34638576050203) (lf 34638576050203)) (node (lf 67626341195803) (lf 108859839004680) (lf 67626341195803) (lf 67626341195803)) (node (lf 3506497) (lf 891802890870751254) (lf 3506497) (lf 3506497))) (node (node (lf 103914386137229) (lf 9372080992216517935150) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548449) (lf 141298250973220) (lf 1548449) (lf 1548449)) (node (lf 1826977) (lf 7231871351402665394188) (lf 1826977) (lf 1826977)) (node (lf 3408249) (lf 8560027925209495666714) (lf 3408249) (lf 3408249))) (node (node (lf 1044936280432255142) (lf 9372081006510169096264) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1679437) (lf 1157552661139882058) (lf 1679437) (lf 1679437)) (node (lf 16175194345) (lf 6272631653468280750094) (lf 16175194345) (lf 16175194345)) (node (lf 7379454317788934766616) (lf 765702104794087460) (lf 7379454317788934766616) (lf 7379454317788934766616))))) (node (node (node (node (lf 11074117765) (lf 9372026936926361485336) (lf 1071946879455838244) (lf 11074117765)) (node (lf 11068316686594672508940) (lf 9150566962934502342742) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 61028331806795) (lf 639588113840177160) (lf 61028331806795) (lf 61028331806795)) (node (lf 2039929) (lf 7453367389375915655182) (lf 2039929) (lf 2039929))) (node (node (lf 43433863553039) (lf 7379454321087469649950) (lf 891820483862380612) (lf 43433863553039)) (node (lf 1532085) (lf 747686058225090572) (lf 1532085) (lf 1532085)) (node (lf 120960776315076) (lf 84670314397704) (lf 120960776315076) (lf 120960776315076)) (node (lf 3522833) (lf 8560054943508725055508) (lf 3522833) (lf 3522833))) (node (node (lf 47832447049751) (lf 8855419032465845207080) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685107381) (lf 111061479538710) (lf 12685107381) (lf 12685107381)) (node (lf 6241820701) (lf 8188231688) (lf 6241820701) (lf 6241820701)) (node (lf 3457357) (lf 1044928579017981974) (lf 3457357) (lf 3457357))) (node (node (lf 270365) (lf 9371927874227233570870) (lf 270365) (lf 270365)) (node (lf 116561655931012) (lf 1157555957258895398) (lf 116561655931012) (lf 116561655931012)) (node (lf 136905372803241) (lf 8781541968785162420236) (lf 136905372803241) (lf 136905372803241)) (node (lf 3539327) (lf 7305793443383040573466) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1677860873) (lf 9150296715071022415900) (lf 8781541983078813581350) (lf 1677860873)) (node (lf 25841409253391) (lf 9372081032898448162936) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405532717255) (lf 738668406630367240) (lf 131405532717255) (lf 131405532717255)) (node (lf 69827243630651) (lf 78073110872078) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 26939175837705) (lf 7822257243650597011486) (lf 1071964471641882692) (lf 26939175837705)) (node (lf 101716973625493) (lf 1157516373229092878) (lf 101716973625493) (lf 101716973625493)) (node (lf 14899937495) (lf 1044926379994693640) (lf 14899937495) (lf 14899937495)) (node (lf 3522845) (lf 891794098267668500) (lf 3522845) (lf 3522845))) (node (node (lf 1270064576834289691) (lf 9372080991117006307372) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 8523341871) (lf 1157518573057687578) (lf 8523341871) (lf 8523341871)) (node (lf 8523604059) (lf 666609718449569804) (lf 8523604059) (lf 8523604059)) (node (lf 3473761) (lf 108859436351510) (lf 3473761) (lf 3473761))) (node (node (lf 98967322140804) (lf 9150548933142830039098) (lf 98967322140804) (lf 98967322140804)) (node (lf 57729259970569) (lf 141298653626410) (lf 57729259970569) (lf 57729259970569)) (node (lf 16174915757) (lf 666610811652964366) (lf 16174915757) (lf 16174915757)) (node (lf 7822230214356251344912) (lf 909811794909413402) (lf 7822230214356251344912) (lf 7822230214356251344912)))) (node (node (node (lf 13624369291) (lf 8043591149838238384156) (lf 882798990956462122) (lf 13624369291)) (node (lf 131404458746027) (lf 10804707336) (lf 131404458746027) (lf 131404458746027)) (node (lf 5436448785) (lf 882786895388639240) (lf 5436448785) (lf 5436448785)) (node (lf 69827243729007) (lf 81369363562516) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 46732801155093) (lf 9150566932148176764958) (lf 1071965570885075014) (lf 46732801155093)) (node (lf 8120639513) (lf 88520216494094) (lf 8120639513) (lf 8120639513)) (node (lf 14564384921) (lf 107757643005960) (lf 14564384921) (lf 14564384921)) (node (lf 3391789) (lf 882790193923571734) (lf 3391789) (lf 3391789))) (node (node (lf 1286173) (lf 9371873826633658515502) (lf 1286173) (lf 1286173)) (node (lf 499761) (lf 88521021800474) (lf 499761) (lf 499761)) (node (lf 14966972575) (lf 7305604284502109274124) (lf 14966972575) (lf 14966972575)) (node (lf 3408241) (lf 127551536955414) (lf 3408241) (lf 3408241))) (node (node (lf 57727112224777) (lf 7896161336625625464904) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 108862456348742) (lf 1663051) (lf 1663051)) (node (lf 140203907735727) (lf 1071934784021905422) (lf 140203907735727) (lf 140203907735727)) (node (lf 9372062961325334003728) (lf 7305658340891777351716) (lf 9372062961325334003728) (lf 9372062961325334003728)))) (node (node (node (lf 112711552868493) (lf 7822338307344378200092) (lf 909820591136653354) (lf 112711552868493)) (node (lf 3288670225) (lf 17247649800) (lf 3288670225) (lf 3288670225)) (node (lf 185823237144659) (lf 5503107080) (lf 185823237144659) (lf 185823237144659)) (node (lf 2105585) (lf 693635714663006228) (lf 2105585) (lf 2105585))) (node (node (lf 117110136348821) (lf 9150404808059149271080) (lf 1071984262851182696) (lf 117110136348821)) (node (lf 12685107371) (lf 1157552657516003348) (lf 12685107371) (lf 12685107371)) (node (lf 67626072629275) (lf 111058459639816) (lf 67626072629275) (lf 67626072629275)) (node (lf 3227973) (lf 90167738400790) (lf 3227973) (lf 3227973))) (node (node (lf 8117414157133615890572) (lf 9371846808334429126708) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 2105529) (lf 1157518573862993958) (lf 2105529) (lf 2105529)) (node (lf 1810593) (lf 747674512145039372) (lf 1810593) (lf 1810593)) (node (lf 3539321) (lf 6272640667264605274138) (lf 3539321) (lf 3539321))) (node (node (lf 10994736881380318609451) (lf 9150548944137946316878) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 12249052440094493409292) (lf 141300801159242) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16175145137) (lf 738668412133474318) (lf 16175145137) (lf 16175145137)) (node (lf 7379508360984463310872) (lf 882795694703280164) (lf 7379508360984463310872) (lf 7379508360984463310872))))) (node (node (node (node (lf 13221798021) (lf 6346391615862070296604) (lf 765703201621360678) (lf 13221798021)) (node (lf 95119232770189) (lf 9298276023513268551766) (lf 95119232770189) (lf 95119232770189)) (node (lf 61029271330891) (lf 765688905285599240) (lf 61029271330891) (lf 61029271330891)) (node (lf 113643749955257345633878072) (lf 882783600478027790) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 113811198713999) (lf 8043555122140730982430) (lf 891820486546735172) (lf 113811198713999)) (node (lf 1499283) (lf 1157555955514064908) (lf 1499283) (lf 1499283)) (node (lf 120960574849172) (lf 891802890870751240) (lf 120960574849172) (lf 120960574849172)) (node (lf 3375385) (lf 765693308701065236) (lf 3375385) (lf 3375385))) (node (node (lf 84628054252200188107210760) (lf 9298275998224501112872) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685058221) (lf 141302814277654) (lf 12685058221) (lf 12685058221)) (node (lf 14832853205) (lf 639588118403596300) (lf 14832853205) (lf 14832853205)) (node (lf 3195219) (lf 93466675986454) (lf 3195219) (lf 3195219))) (node (node (lf 1319069) (lf 9372080996614564446262) (lf 1319069) (lf 1319069)) (node (lf 5839118407) (lf 91270270631974) (lf 5839118407) (lf 5839118407)) (node (lf 136355549880488) (lf 909804096046317580) (lf 136355549880488) (lf 136355549880488)) (node (lf 5829873768000938803216) (lf 8781532969282489057306) (lf 5829873768000938803216) (lf 5829873768000938803216)))) (node (node (node (lf 22541666230281) (lf 7379454319987958022172) (lf 8781559997477323096102) (lf 22541666230281)) (node (lf 61026049777679) (lf 141302814277665) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405532717199) (lf 891790796242665480) (lf 131405532717199) (lf 131405532717199)) (node (lf 13946306041455445884986) (lf 1071934784559497230) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 82209907429036952849072136) (lf 9150422816960100646942) (lf 8560199086184591867974) (lf 82209907429036952849072136)) (node (lf 65424767508519) (lf 1157532865903755278) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973401685) (lf 91267652698120) (lf 5973401685) (lf 5973401685)) (node (lf 3195173) (lf 909808496374530068) (lf 3195173) (lf 3195173))) (node (node (lf 120409073885339) (lf 8043618181331607306286) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325087) (lf 909815645750247450) (lf 12819325087) (lf 12819325087)) (node (lf 6376054815) (lf 747674506507763724) (lf 6376054815) (lf 6376054815)) (node (lf 3162467) (lf 1044946171204288534) (lf 3162467) (lf 3162467))) (node (node (lf 3154452519) (lf 9150566947541339553850) (lf 3154452519) (lf 3154452519)) (node (lf 114912455614661) (lf 141298653675562) (lf 114912455614661) (lf 114912455614661)) (node (lf 16107798700) (lf 666610817961197582) (lf 16107798700) (lf 16107798700)) (node (lf 9371783738148436525072) (lf 8781695098869074690074) (lf 9371783738148436525072) (lf 9371783738148436525072)))) (node (node (node (lf 24740957921293) (lf 9371765730346996776988) (lf 882798993372381226) (lf 24740957921293)) (node (lf 131403384938639) (lf 90170758299656) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448525) (lf 1044916484389896200) (lf 14027448525) (lf 14027448525)) (node (lf 140754603065566) (lf 81372047917076) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 1243039680132513813) (lf 9372026940224896368670) (lf 108859839397958) (lf 1243039680132513813)) (node (lf 16711622839) (lf 1157509776561881108) (lf 16711622839) (lf 16711622839)) (node (lf 16711885001) (lf 107760058925064) (lf 16711885001) (lf 16711885001)) (node (lf 3359023) (lf 1044919782924828694) (lf 3359023) (lf 3359023))) (node (node (lf 51129237069837) (lf 8043744282121173909550) (lf 51129237069837) (lf 51129237069837)) (node (lf 96718788214909369626001440) (lf 1157532867380150308) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 761945) (lf 693631316213841932) (lf 761945) (lf 761945)) (node (lf 3506545) (lf 7919796246) (lf 3506545) (lf 3506545))) (node (node (lf 101716168335525) (lf 8855419050058031251528) (lf 101716168335525) (lf 101716168335525)) (node (lf 120410416455883) (lf 141300532674630) (lf 120410416455883) (lf 120410416455883)) (node (lf 139654084812974) (lf 7231817309306648477710) (lf 139654084812974) (lf 139654084812974)) (node (lf 7379400274593406222360) (lf 747687706284572708) (lf 7379400274593406222360) (lf 7379400274593406222360)))) (node (node (node (lf 112711552966797) (lf 9298113862040845713436) (lf 93466273660970) (lf 112711552966797)) (node (lf 11879702697) (lf 141303216979976) (lf 11879702697) (lf 11879702697)) (node (lf 64327403610195) (lf 7919026184) (lf 64327403610195) (lf 64327403610195)) (node (lf 3416479) (lf 738671710936793108) (lf 3416479) (lf 3416479))) (node (node (lf 7822230220957885309074) (lf 8855274917277769089064) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12819325083) (lf 88521021014038) (lf 12819325083) (lf 12819325083)) (node (lf 999920078253801626) (lf 130849266352136) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211591) (lf 882796790993436694) (lf 3211591) (lf 3211591))) (node (node (lf 34636696870927) (lf 9372080995515052818484) (lf 34636696870927) (lf 34636696870927)) (node (lf 9445588753034933305504) (lf 1157533967026012198) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105553) (lf 765688910251900940) (lf 2105553) (lf 2105553)) (node (lf 3277179) (lf 747682206042079258) (lf 3277179) (lf 3277179))) (node (node (lf 102816082665643) (lf 9150666037728258162766) (lf 102816082665643) (lf 102816082665643)) (node (lf 13758980293) (lf 17247944786) (lf 13758980293) (lf 13758980293)) (node (lf 66528305913909) (lf 7305658328797149446158) (lf 66528305913909) (lf 66528305913909)) (node (lf 8043618169236979400728) (lf 891802891676336164) (lf 8043618169236979400728) (lf 8043618169236979400728))))) (node (node (node (node (lf 319497) (lf 6862900449926877265948) (lf 882796791933206566) (lf 319497)) (node (lf 97318390243469) (lf 9298239996915272777818) (lf 97318390243469) (lf 97318390243469)) (node (lf 61029271330831) (lf 76971316969480) (lf 61029271330831) (lf 61029271330831)) (node (lf 1153058409375531192) (lf 891790799464349710) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 783713206245908618) (lf 8043564129339985739806) (lf 909834884787814468) (lf 783713206245908618)) (node (lf 31339638464533) (lf 88520082276364) (lf 31339638464533) (lf 31339638464533)) (node (lf 65427317907539) (lf 90167738400776) (lf 65427317907539) (lf 65427317907539)) (node (lf 3522841) (lf 882786898610257940) (lf 3522841) (lf 3522841))) (node (node (lf 118759605141657) (lf 8855220876281263800364) (lf 118759605141657) (lf 118759605141657)) (node (lf 16980091053) (lf 17247928342) (lf 16980091053) (lf 16980091053)) (node (lf 14832804045) (lf 639588120819515404) (lf 14832804045) (lf 14832804045)) (node (lf 3342675) (lf 1071964470836232214) (lf 3342675) (lf 3342675))) (node (node (lf 160531650773029) (lf 9298059835337991585850) (lf 160531650773029) (lf 160531650773029)) (node (lf 14362935495) (lf 891806195512819754) (lf 14362935495) (lf 14362935495)) (node (lf 8255299691) (lf 1044912086343893004) (lf 8255299691) (lf 8255299691)) (node (lf 8043483056850111528976) (lf 7453376403172240179226) (lf 8043483056850111528976) (lf 8043483056850111528976)))) (node (node (node (lf 9597722763) (lf 8043555121041219354652) (lf 91267250405414) (lf 9597722763)) (node (lf 131403519221931) (lf 88520081375240) (lf 131403519221931) (lf 131403519221931)) (node (lf 8191291231262545068174) (lf 1071934784021839880) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727732084829) (lf 78073513820174) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 936845490254913678) (lf 8043681222930297585694) (lf 909835984567877702) (lf 936845490254913678)) (node (lf 12819292327) (lf 1157536164438687758) (lf 12819292327) (lf 12819292327)) (node (lf 8120901717) (lf 93463991631880) (lf 8120901717) (lf 8120901717)) (node (lf 3211559) (lf 1044916485598543892) (lf 3211559) (lf 3211559))) (node (node (lf 120409073868947) (lf 8855337970971087274030) (lf 120409073868947) (lf 120409073868947)) (node (lf 17114325175) (lf 1044923634571608090) (lf 17114325175) (lf 17114325175)) (node (lf 14967070935) (lf 909804095509020684) (lf 14967070935) (lf 14967070935)) (node (lf 3309923) (lf 111058862293014) (lf 3309923) (lf 3309923))) (node (node (lf 100067236446375) (lf 9298239979323086733370) (lf 100067236446375) (lf 100067236446375)) (node (lf 128107132035269) (lf 1157555959272161348) (lf 128107132035269) (lf 128107132035269)) (node (lf 69826572574799) (lf 738668406630432782) (lf 69826572574799) (lf 69826572574799)) (node (lf 7822338300747308433424) (lf 1071941381495046170) (lf 7822338300747308433424) (lf 7822338300747308433424)))) (node (node (node (lf 1207006484530069517) (lf 7822257242551085383708) (lf 8781541985277836836906) (lf 1207006484530069517)) (node (lf 8781505959783715651726) (lf 141298653020168) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14027432137) (lf 81372047900680) (lf 14027432137) (lf 14027432137)) (node (lf 2105473) (lf 7231817312605183361044) (lf 2105473) (lf 2105473))) (node (node (lf 99516339626131) (lf 8043564134837543878696) (lf 111058862358602) (lf 99516339626131)) (node (lf 12416524441) (lf 1157518572655034388) (lf 12416524441) (lf 12416524441)) (node (lf 67626206978123) (lf 1044943972181000200) (lf 67626206978123) (lf 67626206978123)) (node (lf 3375425) (lf 84670582833174) (lf 3375425) (lf 3375425))) (node (node (lf 85837127663781805736230924) (lf 9150666020136072118318) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564833) (lf 1044925284308811812) (lf 1564833) (lf 1564833)) (node (lf 1827037) (lf 6272631652368769122316) (lf 1827037) (lf 1827037)) (node (lf 3211639) (lf 7231862351899992031258) (lf 3211639) (lf 3211639))) (node (node (lf 828759099802173604) (lf 9298239987019668127816) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 981897982156300426) (lf 141300532723782) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1974385) (lf 8781343811501069385742) (lf 1974385) (lf 1974385)) (node (lf 7379409281792660979736) (lf 765702102109732900) (lf 7379409281792660979736) (lf 7379409281792660979736)))) (node (node (node (lf 7527046286980976582794) (lf 9298140883638609985564) (lf 1044928580226449450) (lf 7527046286980976582794)) (node (lf 11879686289) (lf 17247977480) (lf 11879686289) (lf 11879686289)) (node (lf 46734814781461) (lf 765696601867108360) (lf 46734814781461) (lf 46734814781461)) (node (lf 3547567) (lf 7453232284685629177876) (lf 3547567) (lf 3547567))) (node (node (lf 2080579607) (lf 7822320299542938452008) (lf 2080579607) (lf 2080579607)) (node (lf 4094124077) (lf 141298384551958) (lf 4094124077) (lf 4094124077)) (node (lf 122060489179290) (lf 1071984262045827080) (lf 122060489179290) (lf 122060489179290)) (node (lf 3490121) (lf 1071947978161569814) (lf 3490121) (lf 3490121))) (node (node (lf 105014032031887) (lf 9150485880549023481910) (lf 105014032031887) (lf 105014032031887)) (node (lf 178126521434181) (lf 91270270304294) (lf 178126521434181) (lf 178126521434181)) (node (lf 1908841) (lf 7453367388276404027404) (lf 1908841) (lf 1908841)) (node (lf 3416479) (lf 7305676349792728727578) (lf 3416479) (lf 3416479))) (node (node (lf 102266259734699) (lf 9372081009808703979598) (lf 102266259734699) (lf 102266259734699)) (node (lf 14027432133) (lf 141302814392424) (lf 14027432133) (lf 14027432133)) (node (lf 69827109511255) (lf 7305676343195658960910) (lf 69827109511255) (lf 69827109511255)) (node (lf 8043699234030272217112) (lf 909817290185850916) (lf 8043699234030272217112) (lf 8043699234030272217112)))))) (node (node (node (node (node (lf 1204363) (lf 9371909843336049639448) (lf 90167872995364) (lf 1204363)) (node (lf 26941055131685) (lf 9372026969911710318676) (lf 26941055131685) (lf 26941055131685)) (node (lf 8117504253868195217548) (lf 17247944820) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1684415537923153974) (lf 765690009763528718) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 3154255887) (lf 9372080982320913285148) (lf 93466676592682) (lf 3154255887)) (node (lf 12550856885) (lf 1157509776025010188) (lf 12550856885) (lf 12550856885)) (node (lf 102762974726248130400518164) (lf 1044919782924828680) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3440913) (lf 7305676346494193844244) (lf 3440913) (lf 3440913))) (node (node (lf 47832447000599) (lf 8855364989270316662824) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094009373) (lf 108862456250390) (lf 4094009373) (lf 4094009373)) (node (lf 6241869853) (lf 130849803452424) (lf 6241869853) (lf 6241869853)) (node (lf 3293515) (lf 891806189405683734) (lf 3293515) (lf 3293515))) (node (node (lf 999903581619609742) (lf 9371900852629469298742) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 117111747289221) (lf 1071947978161569825) (lf 117111747289221) (lf 117111747289221)) (node (lf 1621357445551554600) (lf 7453376395475658784780) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3359103) (lf 765696606833295386) (lf 3359103) (lf 3359103)))) (node (node (node (lf 319511) (lf 7895918118056491204636) (lf 882796794617561126) (lf 319511)) (node (lf 6936768500368374268044) (lf 9298276037806919712880) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405666967751) (lf 76974001324040) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727732002875) (lf 909805197973864462) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 1187857) (lf 7379535385880762466334) (lf 107760059039812) (lf 1187857)) (node (lf 12685058213) (lf 725164211931660302) (lf 12685058213) (lf 12685058213)) (node (lf 103367511432038939215052822) (lf 891803990382395400) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3440925) (lf 8781541973183208931348) (lf 3440925) (lf 3440925))) (node (node (lf 50031738724379) (lf 9371873825534146887724) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341883) (lf 747686059164614682) (lf 8523341883) (lf 8523341883)) (node (lf 16980353181) (lf 7453151215494289850380) (lf 16980353181) (lf 16980353181)) (node (lf 3375457) (lf 108857154650134) (lf 3375457) (lf 3375457))) (node (node (lf 99517145063557) (lf 7896161328929044070458) (lf 99517145063557) (lf 99517145063557)) (node (lf 40136939708425) (lf 1157552658992398378) (lf 40136939708425) (lf 40136939708425)) (node (lf 7181262891) (lf 1044912087552032780) (lf 7181262891) (lf 7181262891)) (node (lf 9371702673355143708688) (lf 891797396534116378) (lf 9371702673355143708688) (lf 9371702673355143708688)))) (node (node (node (lf 11476787339) (lf 9371729701549977747484) (lf 91267653353510) (lf 11476787339)) (node (lf 96218744414351) (lf 88520618311688) (lf 96218744414351) (lf 96218744414351)) (node (lf 7583965263) (lf 693635708220506120) (lf 7583965263) (lf 7583965263)) (node (lf 16980353213) (lf 882786895388655636) (lf 16980353213) (lf 16980353213))) (node (node (lf 1220629) (lf 8043735266125826129950) (lf 108859839103046) (lf 1220629)) (node (lf 8120639541) (lf 88520216444942) (lf 8120639541) (lf 8120639541)) (node (lf 14564384981) (lf 93466675986440) (lf 14564384981) (lf 14564384981)) (node (lf 3260715) (lf 738675003700232214) (lf 3260715) (lf 3260715))) (node (node (lf 8043618172539944263818) (lf 8855364992568851546158) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 516153) (lf 141297579884570) (lf 516153) (lf 516153)) (node (lf 17114587351) (lf 76974001405964) (lf 17114587351) (lf 17114587351)) (node (lf 3211631) (lf 8187953174) (lf 3211631) (lf 3211631))) (node (node (lf 22542605918217) (lf 8855365006862502707272) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044953874296258756) (lf 909835987185123398) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 13503521126143666798638) (lf 909805195020648462) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 9298140877041540218896) (lf 84670583586842) (lf 9298140877041540218896) (lf 9298140877041540218896)))) (node (node (node (lf 86321394720901) (lf 9371783744745506291740) (lf 8560199070791429079082) (lf 86321394720901)) (node (lf 3288719377) (lf 111061479538696) (lf 3288719377) (lf 3288719377)) (node (lf 16174948497) (lf 107756703105032) (lf 16174948497) (lf 16174948497)) (node (lf 2105599) (lf 8781343814799604269076) (lf 2105599) (lf 2105599))) (node (node (lf 99516071190661) (lf 7379517376979811090472) (lf 111058862637130) (lf 99516071190661)) (node (lf 67624193450027) (lf 1157533965818052628) (lf 67624193450027) (lf 67624193450027)) (node (lf 67626072694859) (lf 111056177938440) (lf 67626072694859) (lf 67626072694859)) (node (lf 3522881) (lf 909817289648668694) (lf 3522881) (lf 3522881))) (node (node (lf 6936696433977169445004) (lf 9371765743541136310324) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 2105533) (lf 90170759004196) (lf 2105533) (lf 2105533)) (node (lf 1810649) (lf 7305658327697637818380) (lf 1810649) (lf 1810649)) (node (lf 3424633) (lf 738675009069023258) (lf 3424633) (lf 3424633))) (node (node (lf 1044936280432255140) (lf 9372081008709192351820) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 44535388921925) (lf 1157555959674814538) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194321) (lf 7453223274187839537166) (lf 16175194321) (lf 16175194321)) (node (lf 7822176175558769311768) (lf 7305793448880598712356) (lf 7822176175558769311768) (lf 7822176175558769311768))))) (node (node (node (node (lf 13221601413) (lf 9372062965723380514840) (lf 90168141725732) (lf 13221601413)) (node (lf 11068316686594672459788) (lf 9298140915524447191126) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 52232104534087) (lf 666609712007053320) (lf 52232104534087) (lf 52232104534087)) (node (lf 66528440393833) (lf 882783597793673230) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3154370575) (lf 7895963155152276619294) (lf 8781541999571487998020) (lf 3154370575)) (node (lf 1482899) (lf 765700456734605324) (lf 1482899) (lf 1482899)) (node (lf 990910679573102740) (lf 84670582833160) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3178773) (lf 8781415872393642328084) (lf 3178773) (lf 3178773))) (node (node (lf 1253401) (lf 9298140890235679752232) (lf 1253401) (lf 1253401)) (node (lf 12685107373) (lf 141300800765974) (lf 12685107373) (lf 12685107373)) (node (lf 8389369933) (lf 8188248072) (lf 8389369933) (lf 8389369933)) (node (lf 3490125) (lf 1071950177184858134) (lf 3490125) (lf 3490125))) (node (node (lf 270361) (lf 9150666024534118629430) (lf 270361) (lf 270361)) (node (lf 116561924366468) (lf 91270270582822) (lf 116561924366468) (lf 116561924366468)) (node (lf 132506789159081) (lf 891789699818504204) (lf 132506789159081) (lf 132506789159081)) (node (lf 7379382255796850196496) (lf 7453367395972985421850) (lf 7379382255796850196496) (lf 7379382255796850196496)))) (node (node (node (lf 2751602697) (lf 9297870667660967264284) (lf 891803993603883046) (lf 2751602697)) (node (lf 61026049810471) (lf 10805583880) (lf 61026049810471) (lf 61026049810471)) (node (lf 113813078204559) (lf 747675606019325960) (lf 113813078204559) (lf 113813078204559)) (node (lf 69827243499579) (lf 78073245089806) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 44531361882121) (lf 7896044219945569435678) (lf 107760327753796) (lf 44531361882121)) (node (lf 103915996881045) (lf 765700456868823054) (lf 103915996881045) (lf 103915996881045)) (node (lf 14497276102) (lf 1071947978161569800) (lf 14497276102) (lf 14497276102)) (node (lf 3359007) (lf 909808494092828692) (lf 3359007) (lf 3359007))) (node (node (lf 120407194837147) (lf 7822230230848925761582) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341855) (lf 1157532866709061658) (lf 8523341855) (lf 8523341855)) (node (lf 6376087583) (lf 666609718852222988) (lf 6376087583) (lf 6376087583)) (node (lf 3490145) (lf 108859570569238) (lf 3490145) (lf 3490145))) (node (node (lf 98967590576260) (lf 9298122885732774887482) (lf 98967590576260) (lf 98967590576260)) (node (lf 99135754527527676485877828) (lf 93469293854762) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16980222125) (lf 7453151216593801478158) (lf 16980222125) (lf 16980222125)) (node (lf 9371765723749927010320) (lf 909811795312066586) (lf 9371765723749927010320) (lf 9371765723749927010320)))) (node (node (node (lf 13624500363) (lf 6863008536317934354460) (lf 8560172049193664806954) (lf 13624500363)) (node (lf 131403384971407) (lf 17247158280) (lf 131403384971407) (lf 131403384971407)) (node (lf 7583965257) (lf 891794094777597960) (lf 7583965257) (lf 7583965257)) (node (lf 115457138711704186634616894) (lf 1071938082556788756) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 46732801187861) (lf 9298140884738121613342) (lf 1071965571153510470) (lf 46732801187861)) (node (lf 12416639157) (lf 141296774627342) (lf 12416639157) (lf 12416639157)) (node (lf 14564368585) (lf 1044942872669356040) (lf 14564368585) (lf 14564368585)) (node (lf 3457325) (lf 891797393312530454) (lf 3457325) (lf 3457325))) (node (node (lf 15944730714125) (lf 9150539919346505515054) (lf 15944730714125) (lf 15944730714125)) (node (lf 499745) (lf 141297579933722) (lf 499745) (lf 499745)) (node (lf 17114587295) (lf 7453178237092054122508) (lf 17114587295) (lf 17114587295)) (node (lf 3441009) (lf 130849669234710) (lf 3441009) (lf 3441009))) (node (node (lf 89464347826477860678582280) (lf 9150539933640156676168) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1486246156383649867) (lf 141300532396102) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 132507191861423) (lf 78073110380558) (lf 132507191861423) (lf 132507191861423)) (node (lf 9372080975723843518480) (lf 747687703600218148) (lf 9372080975723843518480) (lf 9372080975723843518480)))) (node (node (node (lf 95118293049477) (lf 8043699236229295472668) (lf 909820591405088810) (lf 95118293049477)) (node (lf 7583703081) (lf 127554154201096) (lf 7583703081) (lf 7583703081)) (node (lf 185823505580115) (lf 127550328324104) (lf 185823505580115) (lf 185823505580115)) (node (lf 3187075) (lf 6125057704176870785044) (lf 3187075) (lf 3187075))) (node (node (lf 117110136283269) (lf 9371765736944066543656) (lf 130850071937134) (lf 117110136283269)) (node (lf 12685107355) (lf 141297177231380) (lf 12685107355) (lf 12685107355)) (node (lf 121510733373595) (lf 111058593857544) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260741) (lf 90167872618518) (lf 3260741) (lf 3260741))) (node (node (lf 17044242358287) (lf 9371873829932193398836) (lf 17044242358287) (lf 17044242358287)) (node (lf 1450145) (lf 882796797234806822) (lf 1450145) (lf 1450145)) (node (lf 1777873) (lf 7305676342096147333132) (lf 1777873) (lf 1777873)) (node (lf 3187075) (lf 7231871359099246788634) (lf 3187075) (lf 3187075))) (node (node (lf 1342130966160048171) (lf 9298122896727891165262) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 114912724082885) (lf 141302814277714) (lf 114912724082885) (lf 114912724082885)) (node (lf 9445818464106941382832) (lf 738668412401909774) (lf 9445818464106941382832) (lf 9445818464106941382832)) (node (lf 7822230218754297856024) (lf 882795694837497892) (lf 7822230218754297856024) (lf 7822230218754297856024))))) (node (node (node (node (lf 882795696851353733) (lf 6420178592157042720796) (lf 8560054953404329705510) (lf 882795696851353733)) (node (lf 11611234469) (lf 9372062999808240975958) (lf 11611234469) (lf 11611234469)) (node (lf 52232104534031) (lf 882782497342062600) (lf 52232104534031) (lf 52232104534031)) (node (lf 140754200363192) (lf 7453376396575170412558) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 113810124955787) (lf 6862972508620426952734) (lf 909834882371895364) (lf 113810124955787)) (node (lf 1532051) (lf 88520082227212) (lf 1532051) (lf 1532051)) (node (lf 990910679573102740) (lf 909817289648668680) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3408153) (lf 7305793440084505690132) (lf 3408153) (lf 3408153))) (node (node (lf 84628054252200188107194376) (lf 9372062974519473537064) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685058205) (lf 130852689133590) (lf 12685058205) (lf 12685058205)) (node (lf 14832853197) (lf 8559928838321111941132) (lf 14832853197) (lf 14832853197)) (node (lf 3227987) (lf 891820483057057814) (lf 3227987) (lf 3227987))) (node (node (lf 1319065) (lf 8043681238323460374586) (lf 1319065) (lf 1319065)) (node (lf 1468220762757857351) (lf 141298385240102) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 131957033337000) (lf 8781559983183671934988) (lf 131957033337000) (lf 131957033337000)) (node (lf 6862891436130552741904) (lf 882790197145141274) (lf 6862891436130552741904) (lf 6862891436130552741904)))) (node (node (node (lf 40133852274697) (lf 8043537106642709839900) (lf 909818391979180070) (lf 40133852274697)) (node (lf 91277957943850287122137102) (lf 17247928353) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405532684431) (lf 909805195020582920) (lf 131405532684431) (lf 131405532684431)) (node (lf 13946297033705294348346) (lf 1071934784827932686) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 82209907429036952849055752) (lf 9297996769550045495326) (lf 8781560015069509140550) (lf 82209907429036952849055752)) (node (lf 65425170161703) (lf 891801246435426318) (lf 65425170161703) (lf 65425170161703)) (node (lf 5973401673) (lf 882798990016725000) (lf 5973401673) (lf 5973401673)) (node (lf 3227941) (lf 909808496508747796) (lf 3227941) (lf 3227941))) (node (node (lf 102815008776339) (lf 9297996778346138517550) (lf 102815008776339) (lf 102815008776339)) (node (lf 17114325179) (lf 1157536165243994138) (lf 17114325179) (lf 17114325179)) (node (lf 8523604047) (lf 765688905285681164) (lf 8523604047) (lf 8523604047)) (node (lf 3195235) (lf 1071967769371164694) (lf 3195235) (lf 3195235))) (node (node (lf 3691323431) (lf 9298140900131284402234) (lf 3691323431) (lf 3691323431)) (node (lf 119310502125765) (lf 1157533969039278148) (lf 119310502125765) (lf 119310502125765)) (node (lf 16913105068) (lf 666610818095415310) (lf 16913105068) (lf 16913105068)) (node (lf 7600959357463881646096) (lf 1044919783730774042) (lf 7600959357463881646096) (lf 7600959357463881646096)))) (node (node (node (lf 42333143965709) (lf 7379535384781250838556) (lf 882798993640816682) (lf 42333143965709)) (node (lf 7010555477762724118670) (lf 141298250317832) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027448521) (lf 1071938082556772360) (lf 14027448521) (lf 14027448521)) (node (lf 140754603065534) (lf 6051225691885624573972) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 86321931657363) (lf 9372062969021915398174) (lf 1071967769371230282) (lf 86321931657363)) (node (lf 12416622761) (lf 747686058761961492) (lf 12416622761) (lf 12416622761)) (node (lf 14564270233) (lf 107760327360520) (lf 14564270233) (lf 14564270233)) (node (lf 3522863) (lf 1071941381091704854) (lf 3522863) (lf 3522863))) (node (node (lf 85835946946058649289785356) (lf 9371909855430677545006) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564861) (lf 1157533966891794468) (lf 1564861) (lf 1564861)) (node (lf 761937) (lf 693631316348059660) (lf 761937) (lf 761937)) (node (lf 3539313) (lf 8188231702) (lf 3539313) (lf 3539313))) (node (node (lf 128104447402149) (lf 9150566955237920948296) (lf 128104447402149) (lf 128104447402149)) (node (lf 113813212455051) (lf 108862456643654) (lf 113813212455051) (lf 113813212455051)) (node (lf 131957436039342) (lf 7305604285601620901902) (lf 131957436039342) (lf 131957436039342)) (node (lf 8043483061248158040088) (lf 7231889378995314442276) (lf 8043483061248158040088) (lf 8043483061248158040088)))) (node (node (node (lf 6346382602072256233604) (lf 8043744272225569259548) (lf 93466407878698) (lf 6346382602072256233604)) (node (lf 11879702673) (lf 10805477384) (lf 11879702673) (lf 11879702673)) (node (lf 51132995625029) (lf 8187461640) (lf 51132995625029) (lf 51132995625029)) (node (lf 3449251) (lf 6272640663966070390804) (lf 3449251) (lf 3449251))) (node (node (lf 7822230218758660702340) (lf 9150422822457658785832) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12550758555) (lf 90170758299670) (lf 12550758555) (lf 12550758555)) (node (lf 122060556427418) (lf 7785299976) (lf 122060556427418) (lf 122060556427418)) (node (lf 3293511) (lf 891803990382395414) (lf 3293511) (lf 3293511))) (node (node (lf 52228882915343) (lf 8043618185729653817398) (lf 52228882915343) (lf 52228882915343)) (node (lf 1613893) (lf 909818394999078950) (lf 1613893) (lf 1613893)) (node (lf 1712289) (lf 765688910386118668) (lf 1712289) (lf 1712289)) (node (lf 3309947) (lf 747682208457998362) (lf 3309947) (lf 3309947))) (node (node (lf 96218878664843) (lf 9298239990318203011150) (lf 96218878664843) (lf 96218878664843)) (node (lf 112713566560397) (lf 17247977554) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727329169461) (lf 8781397854696597929998) (lf 68727329169461) (lf 68727329169461)) (node (lf 9297996766251510611992) (lf 8781541981979301953572) (lf 9297996766251510611992) (lf 9297996766251510611992))))) (node (node (node (node (lf 581641) (lf 7379409283991684235292) (lf 8560172046994641551398) (lf 581641)) (node (lf 11879686309) (lf 9372026973210245202010) (lf 11879686309) (lf 11879686309)) (node (lf 100949364644900102929432590) (lf 1044912086343319560) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69827377979499) (lf 891790799732785166) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 927828394321764490) (lf 8043591150937750011934) (lf 909834885056249924) (lf 927828394321764490)) (node (lf 33538661720085) (lf 725160913396727822) (lf 33538661720085) (lf 33538661720085)) (node (lf 65426781003847) (lf 90167872618504) (lf 65426781003847) (lf 65426781003847)) (node (lf 3244315) (lf 882786899012911124) (lf 3244315) (lf 3244315))) (node (node (lf 972878685320454292) (lf 9371729710346070769708) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 16980091037) (lf 17247944726) (lf 16980091037) (lf 16980091037)) (node (lf 16980353237) (lf 639588121087950860) (lf 16980353237) (lf 16980353237)) (node (lf 3391829) (lf 107759924707350) (lf 3391829) (lf 3391829))) (node (node (lf 160532187643941) (lf 9371846811632964010042) (lf 160532187643941) (lf 160532187643941)) (node (lf 14362984647) (lf 1157533967294447658) (lf 14362984647) (lf 14362984647)) (node (lf 7449960523) (lf 1071933684510769164) (lf 7449960523) (lf 7449960523)) (node (lf 6862900443329807499280) (lf 891797394118197274) (lf 6862900443329807499280) (lf 6862900443329807499280)))) (node (node (node (lf 10403029131) (lf 9297933718055750565916) (lf 91267384623142) (lf 10403029131)) (node (lf 97318524477583) (lf 76974471086088) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781650092566125297806) (lf 78073110315016) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727732084797) (lf 693635708220522516) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 936845490254913676) (lf 8043699237328807100446) (lf 1044943972181098566) (lf 936845490254913676)) (node (lf 104465954168998) (lf 88520216166414) (lf 104465954168998) (lf 104465954168998)) (node (lf 5973385241) (lf 1044928579017981960) (lf 5973385241) (lf 5973385241)) (node (lf 3326247) (lf 1071938082960162836) (lf 3326247) (lf 3326247))) (node (node (lf 120409073868939) (lf 9150485876150976970798) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819226783) (lf 1157552657918656538) (lf 12819226783) (lf 12819226783)) (node (lf 14967070927) (lf 76971317051404) (lf 14967070927) (lf 14967070927)) (node (lf 3342691) (lf 127550328815638) (lf 3342691) (lf 3342691))) (node (node (lf 11678318759) (lf 9372026955618059157562) (lf 11678318759) (lf 11678318759)) (node (lf 128107668906181) (lf 141300398456900) (lf 128107668906181) (lf 128107668906181)) (node (lf 69826572574767) (lf 747675606019391502) (lf 69826572574767) (lf 69826572574767)) (node (lf 9371873810140984098832) (lf 1071941381629263898) (lf 9371873810140984098832) (lf 9371873810140984098832)))) (node (node (node (lf 1207006484530167821) (lf 8043618171436002656284) (lf 891806192492920874) (lf 1207006484530167821)) (node (lf 8781505959783715618958) (lf 107762944606216) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16174948557) (lf 84664140349448) (lf 16174948557) (lf 16174948557)) (node (lf 1056895) (lf 7305604288900155785236) (lf 1056895) (lf 1056895))) (node (node (lf 117110136283283) (lf 8855220874082240544808) (lf 8781695125257353756746) (lf 117110136283283)) (node (lf 16711622825) (lf 882786895388745748) (lf 16711622825) (lf 16711622825)) (node (lf 52232909905947) (lf 1071965570347876360) (lf 52232909905947) (lf 52232909905947)) (node (lf 3408193) (lf 747687700647411734) (lf 3408193) (lf 3408193))) (node (node (lf 103914386186389) (lf 9298239972726016966702) (lf 103914386186389) (lf 103914386186389)) (node (lf 2105535) (lf 1157552658589745188) (lf 2105535) (lf 2105535)) (node (lf 1827033) (lf 7305649320498383061004) (lf 1827033) (lf 1827033)) (node (lf 3252619) (lf 7305649328194964455450) (lf 3252619) (lf 3252619))) (node (node (lf 8560118009301034123428) (lf 9372026963314640552008) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 113263389532298) (lf 111061479604298) (lf 113263389532298) (lf 113263389532298)) (node (lf 13577380161132323012656) (lf 693632415725469710) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 7895918115857467949080) (lf 8560054952304818077732) (lf 7895918115857467949080) (lf 7895918115857467949080)))) (node (node (node (lf 7527046286980775231620) (lf 9371927859933582409756) (lf 1071950177588068394) (lf 7527046286980775231620)) (node (lf 16174686381) (lf 725157614727577612) (lf 16174686381) (lf 16174686381)) (node (lf 64327135158293) (lf 882790193923571720) (lf 64327135158293) (lf 64327135158293)) (node (lf 3178765) (lf 747678907507195924) (lf 3178765) (lf 3178765))) (node (node (lf 30238650343447) (lf 8855337967672552390696) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094124061) (lf 93469293232150) (lf 4094124061) (lf 4094124061)) (node (lf 1810525) (lf 127551134302216) (lf 1810525) (lf 1810525)) (node (lf 3539273) (lf 91267250044950) (lf 3539273) (lf 3539273))) (node (node (lf 122606218076303) (lf 9371846809433940754486) (lf 122606218076303) (lf 122606218076303)) (node (lf 178126521466949) (lf 91268122820646) (lf 178126521466949) (lf 178126521466949)) (node (lf 66528037642313) (lf 882782498282045452) (lf 66528037642313) (lf 66528037642313)) (node (lf 3441021) (lf 7453250302382673575962) (lf 3441021) (lf 3441021))) (node (node (lf 95669055742090) (lf 9298122900026426048596) (lf 95669055742090) (lf 95669055742090)) (node (lf 14027432077) (lf 141302814425192) (lf 14027432077) (lf 14027432077)) (node (lf 69827109511223) (lf 7453250295785603809294) (lf 69827109511223) (lf 69827109511223)) (node (lf 7896134288639582126104) (lf 8781559996377811468324) (lf 7896134288639582126104) (lf 7896134288639582126104)))))) (node (node (node (node (node (lf 9799024772) (lf 9298140881439586730008) (lf 90168141430820) (lf 9799024772)) (node (lf 33538124898341) (lf 9372062998708729348180) (lf 33538124898341) (lf 33538124898341)) (node (lf 1695823) (lf 17247977588) (lf 1695823) (lf 1695823)) (node (lf 1684412239320891446) (lf 765690009897746446) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 25840603766799) (lf 6715371534432717832222) (lf 93466676609066) (lf 25840603766799)) (node (lf 12282405011) (lf 738678858970333196) (lf 12282405011) (lf 12282405011)) (node (lf 119311307415701) (lf 1071941381091704840) (lf 119311307415701) (lf 119311307415701)) (node (lf 3457297) (lf 7453250299084138692628) (lf 3457297) (lf 3457297))) (node (node (lf 3691241495) (lf 9150512894450206359592) (lf 3691241495) (lf 3691241495)) (node (lf 8389107757) (lf 108860308766742) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 130850071887880) (lf 6241820749) (lf 6241820749)) (node (lf 3342667) (lf 909820588183601174) (lf 3342667) (lf 3342667))) (node (node (lf 1318945) (lf 9371909859828724056118) (lf 1318945) (lf 1318945)) (node (lf 116561924391109) (lf 1071947981584711718) (lf 116561924391109) (lf 116561924391109)) (node (lf 1621361843598065704) (lf 891789697536802828) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3383707) (lf 765696606967513114) (lf 3383707) (lf 3383707)))) (node (node (node (lf 581655) (lf 8043492070646436053020) (lf 7453376409769309945894) (lf 581655)) (node (lf 1433647) (lf 9372063014101892137072) (lf 1433647) (lf 1433647)) (node (lf 114912858267791) (lf 78066802081800) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727731871803) (lf 909805198242299918) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 9346855575561) (lf 7527109338470707314718) (lf 107760327475268) (lf 9346855575561)) (node (lf 12685058197) (lf 1157509776159227918) (lf 12685058197) (lf 12685058197)) (node (lf 122060287959238) (lf 909818389160312840) (lf 122060287959238) (lf 122060287959238)) (node (lf 3473693) (lf 891794097865015316) (lf 3473693) (lf 3473693))) (node (node (lf 50031738740763) (lf 8043744281021662281772) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228309023) (lf 1157516374034399258) (lf 4228309023) (lf 4228309023)) (node (lf 6376087639) (lf 666609716167868428) (lf 6376087639) (lf 6376087639)) (node (lf 3408225) (lf 1044943972181000214) (lf 3408225) (lf 3408225))) (node (node (lf 98967590600869) (lf 8043735281518988918842) (lf 98967590600869) (lf 98967590600869)) (node (lf 48933166964745) (lf 1071950180607967274) (lf 48933166964745) (lf 48933166964745)) (node (lf 16980517069) (lf 1071933685047869452) (lf 16980517069) (lf 16980517069)) (node (lf 7895990169053459496976) (lf 891797396802551834) (lf 7895990169053459496976) (lf 7895990169053459496976)))) (node (node (node (lf 13624270987) (lf 6862999529118679597084) (lf 7305793452179133595690) (lf 13624270987)) (node (lf 131403384971431) (lf 81372517662728) (lf 131403384971431) (lf 131403384971431)) (node (lf 5436465169) (lf 747678904554258440) (lf 5436465169) (lf 5436465169)) (node (lf 140754468700348) (lf 891794094777614356) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 29139004497941) (lf 8043744273325080887326) (lf 1044943972986585158) (lf 29139004497941)) (node (lf 3825541145) (lf 141296774578190) (lf 3825541145) (lf 3825541145)) (node (lf 14564384969) (lf 891820483057057800) (lf 14564384969) (lf 14564384969)) (node (lf 3309867) (lf 747682203089190934) (lf 3309867) (lf 3309867))) (node (node (lf 8043618171440365453450) (lf 9150512897748741242926) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516145) (lf 88521021767706) (lf 516145) (lf 516145)) (node (lf 14967038111) (lf 6125012663782550487052) (lf 14967038111) (lf 14967038111)) (node (lf 3244399) (lf 1071984262045827094) (lf 3244399) (lf 3244399))) (node (node (lf 57727112241189) (lf 9150512912042392404040) (lf 57727112241189) (lf 57727112241189)) (node (lf 1044953874766045382) (lf 909835985037639750) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 13503584176538449985582) (lf 78070828679182) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 9371927853336512643088) (lf 6272640672762163413028) (lf 9371927853336512643088) (lf 9371927853336512643088)))) (node (node (node (lf 95117487743109) (lf 8043681221830785957916) (lf 8781559999676346351658) (lf 95117487743109)) (node (lf 7583703087) (lf 111059332055048) (lf 7583703087) (lf 7583703087)) (node (lf 50033618231379) (lf 108856348950536) (lf 50033618231379) (lf 50033618231379)) (node (lf 2105597) (lf 693635714260353044) (lf 2105597) (lf 2105597))) (node (node (lf 117110136316053) (lf 7896026211044618059816) (lf 111058862653514) (lf 117110136316053)) (node (lf 67624193450011) (lf 1157536164841340948) (lf 67624193450011) (lf 67624193450011)) (node (lf 50033349713947) (lf 1044946171204288520) (lf 50033349713947) (lf 50033349713947)) (node (lf 3547567) (lf 90165456699414) (lf 3547567) (lf 3547567))) (node (node (lf 8117414157133615939732) (lf 8043618184630142189620) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1515697) (lf 141298251022372) (lf 1515697) (lf 1515697)) (node (lf 1810641) (lf 747674509460684812) (lf 1810641) (lf 1810641)) (node (lf 3449251) (lf 738675009203240986) (lf 3449251) (lf 3449251))) (node (node (lf 1400875) (lf 8043744299713359953998) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 141300801110090) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194289) (lf 738668409717555214) (lf 16175194289) (lf 16175194289)) (node (lf 7895963151853741735960) (lf 882795692421578788) (lf 7895963151853741735960) (lf 7895963151853741735960))))) (node (node (node (node (lf 11074183301) (lf 9372080980121890029592) (lf 7231889380094826070054) (lf 11074183301)) (node (lf 11879686315) (lf 9371927891819419615318) (lf 11879686315) (lf 11879686315)) (node (lf 61028197556295) (lf 76967290437640) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528306077785) (lf 8781532962685419290638) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5301985295) (lf 8043537107742221467678) (lf 891820486144081988) (lf 5301985295)) (node (lf 12550856851) (lf 1157533965281181708) (lf 12550856851) (lf 12550856851)) (node (lf 120960776315028) (lf 747687700647411720) (lf 120960776315028) (lf 120960776315028)) (node (lf 3293461) (lf 765693308298412052) (lf 3293461) (lf 3293461))) (node (node (lf 13745439023113) (lf 9298239969427482083368) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107357) (lf 10805198870) (lf 12685107357) (lf 12685107357)) (node (lf 6241755165) (lf 7305550241306580729868) (lf 6241755165) (lf 6241755165)) (node (lf 3359055) (lf 93466273333270) (lf 3359055) (lf 3359055))) (node (node (lf 270353) (lf 9372026953419035902006) (lf 270353) (lf 270353)) (node (lf 1630279) (lf 141298385190950) (lf 1630279) (lf 1630279)) (node (lf 136904835670185) (lf 891789699952721932) (lf 136904835670185) (lf 136904835670185)) (node (lf 7822104113566684741648) (lf 882790194863439898) (lf 7822104113566684741648) (lf 7822104113566684741648)))) (node (node (node (lf 2751668233) (lf 9371657643955939688476) (lf 891803993872318502) (lf 2751668233)) (node (lf 61027123585067) (lf 88520082333708) (lf 61027123585067) (lf 61027123585067)) (node (lf 131406606491851) (lf 765690004797243400) (lf 131406606491851) (lf 131406606491851)) (node (lf 67627146502203) (lf 8781695092272004923406) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 82208726765350394861289480) (lf 8043618172535514284062) (lf 107760327770180) (lf 82208726765350394861289480)) (node (lf 846777897163456660) (lf 1157518572252381198) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 122060287959238) (lf 91267250044936) (lf 122060287959238) (lf 122060287959238)) (node (lf 3490079) (lf 8560199058696801173524) (lf 3490079) (lf 3490079))) (node (node (lf 120407060603027) (lf 9371756733043346669614) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325111) (lf 891801247240732698) (lf 12819325111) (lf 12819325111)) (node (lf 6376054863) (lf 693631310174011404) (lf 6376054863) (lf 6376054863)) (node (lf 3514795) (lf 108859839004694) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 9371909862027747311674) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877768) (lf 141298653642794) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16913400012) (lf 666610815679496206) (lf 16913400012) (lf 16913400012)) (node (lf 8043618164838932889616) (lf 1044919782925287450) (lf 8043618164838932889616) (lf 8043618164838932889616)))) (node (node (node (lf 7453250302387237781643) (lf 7379517370382741323804) (lf 8781532978078582079530) (lf 7453250302387237781643)) (node (lf 105015105872015) (lf 88521021014024) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436416017) (lf 909808493555515400) (lf 5436416017) (lf 5436416017)) (node (lf 115457138711704186097745982) (lf 81371645263892) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1243039678521868309) (lf 9371927861033094037534) (lf 108859570946118) (lf 1243039678521868309)) (node (lf 12416639145) (lf 88520618328084) (lf 12416639145) (lf 12416639145)) (node (lf 16711885013) (lf 1071964470836232200) (lf 16711885013) (lf 16711885013)) (node (lf 3506477) (lf 909811792090447894) (lf 3506477) (lf 3506477))) (node (node (lf 33537051025429) (lf 9298113871936450363438) (lf 33537051025429) (lf 33537051025429)) (node (lf 466993) (lf 747687708901818404) (lf 466993) (lf 466993)) (node (lf 778333) (lf 693631313932140556) (lf 778333) (lf 778333)) (node (lf 3457393) (lf 130849803452438) (lf 3457393) (lf 3457393))) (node (node (lf 89464347826477860678565896) (lf 9371900862525073948744) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1486246157188956235) (lf 1157552660871446598) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 140203773255855) (lf 78073244598286) (lf 140203773255855) (lf 140203773255855)) (node (lf 5829873772398985314328) (lf 8781397866791225835556) (lf 5829873772398985314328) (lf 5829873772398985314328)))) (node (node (node (lf 112710479093893) (lf 8043708243428550230044) (lf 1044928579018309674) (lf 112710479093893)) (node (lf 7583703057) (lf 141302814277640) (lf 7583703057) (lf 7583703057)) (node (lf 185823505596499) (lf 130849265860616) (lf 185823505596499) (lf 185823505596499)) (node (lf 3252619) (lf 6272631656766815633428) (lf 3252619) (lf 3252619))) (node (node (lf 6641530511650192507012) (lf 7379535391378320605224) (lf 130850071953518) (lf 6641530511650192507012)) (node (lf 103916399583387) (lf 141297177247764) (lf 103916399583387) (lf 103916399583387)) (node (lf 122610245001371) (lf 111058862293000) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293509) (lf 90168141053974) (lf 3293509) (lf 3293509))) (node (node (lf 34636696870935) (lf 9372026952319524274228) (lf 34636696870935) (lf 34636696870935)) (node (lf 2105521) (lf 1157532867514368038) (lf 2105521) (lf 2105521)) (node (lf 2105561) (lf 765688907970199564) (lf 2105561) (lf 2105561)) (node (lf 3219847) (lf 7305658335394219212826) (lf 3219847) (lf 3219847))) (node (node (lf 1342130966965354539) (lf 9371909873022863589454) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 14027432139) (lf 141303216980050) (lf 14027432139) (lf 14027432139)) (node (lf 68727597867093) (lf 6272640660667535507470) (lf 68727597867093) (lf 68727597867093)) (node (lf 7379517368183718068248) (lf 882795695105933348) (lf 7379517368183718068248) (lf 7379517368183718068248))))) (node (node (node (node (lf 122889) (lf 6641539521041959993372) (lf 7305793449980110340134) (lf 122889)) (node (lf 12684992683) (lf 9372081014206750490710) (lf 12684992683) (lf 12684992683)) (node (lf 61028197556239) (lf 891789696731021320) (lf 61028197556239) (lf 61028197556239)) (node (lf 140754200232120) (lf 891790797048430606) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 113811198697611) (lf 7379481342685233922078) (lf 8781560013969997512772) (lf 113811198697611)) (node (lf 102266796671122) (lf 141296640360460) (lf 102266796671122) (lf 102266796671122)) (node (lf 1761367) (lf 90165456699400) (lf 1761367) (lf 1761367)) (node (lf 3424537) (lf 7453367392674450538516) (lf 3424537) (lf 3424537))) (node (node (lf 101165808427156) (lf 9372080988917983051816) (lf 101165808427156) (lf 101165808427156)) (node (lf 16980091061) (lf 141303216979990) (lf 16980091061) (lf 16980091061)) (node (lf 16980353243) (lf 8781289767206029213708) (lf 16980353243) (lf 16980353243)) (node (lf 3277139) (lf 909834881834975254) (lf 3277139) (lf 3277139))) (node (node (lf 1319057) (lf 8855337977568157040698) (lf 1319057) (lf 1319057)) (node (lf 118211393167559) (lf 882798996258062378) (lf 118211393167559) (lf 118211393167559)) (node (lf 136355079848104) (lf 909804098462236684) (lf 136355079848104) (lf 136355079848104)) (node (lf 7379400270195359711248) (lf 882790197279359002) (lf 7379400270195359711248) (lf 7379400270195359711248)))) (node (node (node (lf 40134926016521) (lf 6862963500321660567580) (lf 909818392381833254) (lf 40134926016521)) (node (lf 97318524510375) (lf 10805583988) (lf 97318524510375) (lf 97318524510375)) (node (lf 131406606491791) (lf 78070828613640) (lf 131406606491791) (lf 131406606491791)) (node (lf 13946306040904549089338) (lf 78073245368334) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 97316511015053) (lf 9371783745845017919518) (lf 909835984165224518) (lf 97316511015053)) (node (lf 65424633159703) (lf 1157533965415399438) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901719) (lf 891806189405683720) (lf 8120901719) (lf 8120901719)) (node (lf 3309861) (lf 909808496777183252) (lf 3309861) (lf 3309861))) (node (node (lf 120407194820755) (lf 9371783754641110941742) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819292335) (lf 88521021472794) (lf 12819292335) (lf 12819292335)) (node (lf 6375989279) (lf 882782497342144524) (lf 6375989279) (lf 6375989279)) (node (lf 3228003) (lf 111058459639830) (lf 3228003) (lf 3228003))) (node (node (lf 1324087980348211239) (lf 9371927876426256826426) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 128106595147973) (lf 1157536168062566468) (lf 128106595147973) (lf 128106595147973)) (node (lf 138554572898476) (lf 666610818363850766) (lf 138554572898476) (lf 138554572898476)) (node (lf 7822320286348798918672) (lf 1044919783864991770) (lf 7822320286348798918672) (lf 7822320286348798918672)))) (node (node (node (lf 42334217707533) (lf 7527109337371195686940) (lf 7453376411968333201450) (lf 42334217707533)) (node (lf 8781505959783715651750) (lf 91270269943816) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16174948559) (lf 81371645247496) (lf 16174948559) (lf 16174948559)) (node (lf 140754602934462) (lf 6125012668180596998164) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 99516071190675) (lf 9372080983420424912926) (lf 111058459705418) (lf 99516071190675)) (node (lf 12416622745) (lf 1157516373631746068) (lf 12416622745) (lf 12416622745)) (node (lf 1794139) (lf 909835981346619400) (lf 1794139) (lf 1794139)) (node (lf 3424565) (lf 84670180179990) (lf 3424565) (lf 3424565))) (node (node (lf 85837127663781805736280084) (lf 8855419035764380090414) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564857) (lf 1157536165915082788) (lf 1564857) (lf 1564857)) (node (lf 1056849) (lf 693631316616495116) (lf 1056849) (lf 1056849)) (node (lf 3178869) (lf 8188248086) (lf 3178869) (lf 3178869))) (node (node (lf 128104984289447) (lf 9298140907827865796680) (lf 128104984289447) (lf 128104984289447)) (node (lf 120410282221707) (lf 141300532691014) (lf 120410282221707) (lf 120410282221707)) (node (lf 1144046262788145326) (lf 7453178238191565750286) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 6198817661073102192664) (lf 7305676355290286866468) (lf 6198817661073102192664) (lf 6198817661073102192664)))) (node (node (node (lf 7526974222789667537028) (lf 8855419025868775440412) (lf 93466676314154) (lf 7526974222789667537028)) (node (lf 16174686383) (lf 17247928328) (lf 16174686383) (lf 16174686383)) (node (lf 64327672045651) (lf 738675003700232200) (lf 64327672045651) (lf 64327672045651)) (node (lf 3482023) (lf 7231871355800711905300) (lf 3482023) (lf 3482023))) (node (node (lf 7822230220957683957892) (lf 9297996775047603634216) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 855787295844155546) (lf 141298250317846) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 999920078253801626) (lf 7919517704) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3408201) (lf 909818389160312854) (lf 3408201) (lf 3408201))) (node (node (lf 52231030431771) (lf 9297996782744185028662) (lf 52231030431771) (lf 52231030431771)) (node (lf 1459212463857270853) (lf 1157536166049300518) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 9445732885817342951584) (lf 765688910654554124) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3342715) (lf 747682208726433818) (lf 3342715) (lf 3342715))) (node (node (lf 102815948431499) (lf 9372026966613175435342) (lf 102815948431499) (lf 102815948431499)) (node (lf 14832738507) (lf 1157555961688080488) (lf 14832738507) (lf 14832738507)) (node (lf 1675405039931916340) (lf 747675611656667150) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 9371783742546483036184) (lf 891802894092255268) (lf 9371783742546483036184) (lf 9371783742546483036184))))) (node (node (node (node (lf 188431) (lf 7526983236581629083676) (lf 8781532975879558823974) (lf 188431)) (node (lf 103915460010125) (lf 9298276025712291807322) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858300615) (lf 1071933684510195720) (lf 114912858300615) (lf 114912858300615)) (node (lf 69827377979483) (lf 909805195557945358) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 927837190414786698) (lf 6863008537417445982238) (lf 1044942872669470788) (lf 927837190414786698)) (node (lf 64324987297813) (lf 1157506477624295438) (lf 64324987297813) (lf 64324987297813)) (node (lf 47834326425623) (lf 90168141053960) (lf 47834326425623) (lf 47834326425623)) (node (lf 3277083) (lf 7453376399873705295892) (lf 3277083) (lf 3277083))) (node (node (lf 1269787) (lf 8043618180232095678508) (lf 1269787) (lf 1269787)) (node (lf 4228341815) (lf 10805526550) (lf 4228341815) (lf 4228341815)) (node (lf 14832803997) (lf 666609712141336588) (lf 14832803997) (lf 14832803997)) (node (lf 3424597) (lf 107760058925078) (lf 3424597) (lf 3424597))) (node (node (lf 160532187676709) (lf 8043699252721969889338) (lf 160532187676709) (lf 160532187676709)) (node (lf 1646665) (lf 1157536166317735978) (lf 1646665) (lf 1646665)) (node (lf 7449960491) (lf 76973599244300) (lf 7449960491) (lf 7449960491)) (node (lf 7379409277394614468624) (lf 8560181047596826542106) (lf 7379409277394614468624) (lf 7379409277394614468624)))) (node (node (node (lf 11476770955) (lf 6862972507520915324956) (lf 91267653058598) (lf 11476770955)) (node (lf 131403519221927) (lf 141296639508488) (lf 131403519221927) (lf 131403519221927)) (node (lf 8781650092566125265038) (lf 78073244532744) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 14020102025499227619420) (lf 738671705165316116) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10403094675) (lf 8043708244528061857822) (lf 1071965570347974726) (lf 10403094675)) (node (lf 3825655833) (lf 141296774299662) (lf 3825655833) (lf 3825655833)) (node (lf 8120901705) (lf 1071950177184858120) (lf 8120901705) (lf 8120901705)) (node (lf 3506473) (lf 1071938083362816020) (lf 3506473) (lf 3506473))) (node (node (lf 6862900449933387776138) (lf 9371846805035894243374) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 17114325167) (lf 1071945232335880218) (lf 17114325167) (lf 17114325167)) (node (lf 17114587355) (lf 1071933684510277644) (lf 17114587355) (lf 17114587355)) (node (lf 3178857) (lf 130849266352150) (lf 3178857) (lf 3178857))) (node (node (lf 12215189671) (lf 9298276008120105762874) (lf 12215189671) (lf 12215189671)) (node (lf 8560262142083443769540) (lf 141300398473284) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129856700463) (lf 765690004797308942) (lf 62129856700463) (lf 62129856700463)) (node (lf 7896161305839299887120) (lf 1071941381897699354) (lf 7896161305839299887120) (lf 7896161305839299887120)))) (node (node (node (lf 112709673787531) (lf 8855274910680699322396) (lf 891806192627138602) (lf 112709673787531)) (node (lf 8781505959233624260750) (lf 141300398063624) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027432081) (lf 90162369576968) (lf 14027432081) (lf 14027432081)) (node (lf 1056893) (lf 7453178241490100633620) (lf 1056893) (lf 1056893))) (node (node (lf 86321931657349) (lf 9150368779262130241576) (lf 1044946172412493898) (lf 86321931657349)) (node (lf 1531963) (lf 882786899482673172) (lf 1531963) (lf 1531963)) (node (lf 67626341195851) (lf 108859436351496) (lf 67626341195851) (lf 67626341195851)) (node (lf 3440961) (lf 765702099425329174) (lf 3440961) (lf 3440961))) (node (node (lf 121506572230797) (lf 9372026949020989390894) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548473) (lf 1071946882073083940) (lf 1548473) (lf 1548473)) (node (lf 1827025) (lf 738667310205927436) (lf 1827025) (lf 1827025)) (node (lf 3277175) (lf 7453223280784909303834) (lf 3277175) (lf 3277175))) (node (node (lf 1044931881915957412) (lf 9298276015816687157320) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 119860459298954) (lf 141300800831562) (lf 119860459298954) (lf 119860459298954)) (node (lf 111225898279995991730552880) (lf 693632415859687438) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 8043492068447412797464) (lf 8781415881189735350308) (lf 8043492068447412797464) (lf 8043492068447412797464)))) (node (node (node (lf 7527046286980976582788) (lf 9298239962830412316700) (lf 1071950177722286122) (lf 7527046286980976582788)) (node (lf 11879653521) (lf 1157506477490077708) (lf 11879653521) (lf 11879653521)) (node (lf 64327135043605) (lf 891797393312530440) (lf 64327135043605) (lf 64327135043605)) (node (lf 3244301) (lf 747678909788897300) (lf 3244301) (lf 3244301))) (node (node (lf 47830836387863) (lf 9371846801737359360040) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107771) (lf 141298653020182) (lf 8389107771) (lf 8389107771)) (node (lf 6241869909) (lf 127551268519944) (lf 6241869909) (lf 6241869909)) (node (lf 3162443) (lf 91267384262678) (lf 3162443) (lf 3162443))) (node (node (lf 855771900802187406) (lf 7896134305132256542774) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 117111747322053) (lf 141298384912422) (lf 117111747322053) (lf 117111747322053)) (node (lf 66528037642281) (lf 8781532961585907662860) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473789) (lf 765696604551594010) (lf 3473789) (lf 3473789))) (node (node (lf 102266125508746) (lf 9371909876321398472788) (lf 102266125508746) (lf 102266125508746)) (node (lf 14832738501) (lf 141303217029230) (lf 14832738501) (lf 14832738501)) (node (lf 66528440148023) (lf 765690007481827342) (lf 66528440148023) (lf 66528440148023)) (node (lf 9371873814539030609944) (lf 909817292601770020) (lf 9371873814539030609944) (lf 9371873814539030609944)))))))
set_option maxRecDepth 524288 in
private def p29802 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdc41b780bca3d719ac33481d50b2547968e9837c8e671ccc2bc51338af244cc1e64bdf86f223b40cd49918d461dec34a498f8cee1d3a4c5c66b0b5d261600582ae92fb298c52f83a314dd259601f800690a7031424a46c18cf61b023f8c56f06e20dac08c47ad83420aba37bc041000d0a86025800680e7199433489910cd6199c2b785690b5e01cc25d84bf130a25f41bf848a80e719ac33385af0542199433489911326196c2b785690ac201cc06287ad0bde17c44c289650916039c075837507e60dfc3f8885312fa063428883090dee19cc351877902ae190408f84f3131613a44c3c4eb17bd1bde332866b131e113433489910596063432d856f0ac21a5437b876302220eb430884a30956261a3d6c073018a0a843328669132219ac4c786671326196c2b9837106de4794429818b0a220c248f18643069e1de43c086730cf21d2c35485e102b6114402880bd0f594796039866b0cce16bc2d882a10cca19a44c8898f0cb6479430987650cea1d348c987ad23d309bc22885e0a3cf0c0c32151e585960b143f880e112c901ce33586670b5e16c4332856906e20d948f291e710a601cc0b551e78542199433489910cce264c32d856f06e20dac8f182cb023a1fc28f2c6650cd2264433389930ade15a42f7848f1309478e18485110c26190c3b191e18ef61de28c9c57306e20dbc03580bc890717bc25d85090c26120c8c98762a3bf19a43358592a2bf15e48af873291db1adc36bc7230ddd0a86332866b131e19a44c8857d12fa15fc476857b0cce264c32d836f06d616c42d791df06fe26142f7850903ca06640d0896506060b1415086430dae1d9c3be51df8cca19ac4c78669132215f44be857b0ae615bc1e4469b8cf61a6a577caef0c1a2baa8eec1250c4e2d328edc2a9035947660b391d78186001a8eac37923a715e437491d18eda1cca8e7c66b0cce16c28e6c56906e20d940b580bf02d1472e17a8296a393055c8e3c6a90cf21e0432151c597b6103c60151c3a2161c5288bc3e7222d47062b9856f001a0f228dfc043000d46f614f819ea377080c88251b98cd6199c2d7461b8b16186a8dbc2790342076a41ed1b705fe0bec41e51b7906e0c1c43144b78cc212dc2938558a35f116c8d75195a32a056a8cec5610cca46728dac35d0ac2060a8d9c3150326036c0978166a3630cdc0dc82bca35f0dfc1e04145807a001a0a1c145000a050a8cfc4550a7a46a48cf857707a646b6266838ca3570dfc28d8404a353144c28a838ca34f02fc07746dd8dba0d4a8d2c59f220b15e488281eca33f11548cf8576a34707040ed51a1834207928cfc3b5087546762e9843ea33700f403a51998cf61cc28cbc6750ec946562ac86a30ef61c9a365c77b0d95464e3bd871c8e5b19e43968558a3230c1c286820d07d61b3c386c72f0e191e163c38784a31f401c2739000a31b04ac544c7150d3b1d7434e458f8b1e186a543c279062606845448a8706e5462e13c8313034208925b2cb6516ce0dca8c4c195230215bc1b94117832a045a0bfc19102fd2b5e1bf83c895ab2b5456b83728faf06440ca87d696d72da45b58372a30f0aac0e981aaa30b03bc8a084d189a2460256dc2a901dd2b6656c8adb06e5449e1e6912703dd460e0ca84d5023546060ca811aa2ff1044845517d8e061c528bdc6a122f31c8c3ba5177861245da328c65d0ca145de32f851106a6056c36e91758ef61a8a8b9c6630bbe45c61a9874f0ea21b82557c71513eb1d743b848f58182001a479c7870e411c3e3c3870e8e6b1cd42bc48ef8cd6199c33289fb0b7a27d2317c22d04662aba315c5690ac2030c27a46238cce199431186250c5618bc51146298cd619a447a88ef0afa23ca311c6670cca18a44db8623138518a6314861d13691bd639186f4939b19a42b78569092a11fc4e6516f880e4462338c6710d9145b61e8912703e11af633886bca2d7003c003498d8cd619a42c08583131945a633586650ba11c0e3ae87028d871b0c0cd866f0d69459e23c914c8d7319c435c51658b3e44320f5d10703d5458e1f1837ca2c319ac3339146a2bf19b4358819ea2bb19ac33383f50b5d456e23c915988da455e1be9155a22a1c428a9c011000d452e33586672295037606e80068d1b1db43465151829a04a28a7c49708dd1c6639187188e731ce42bc514d8af211b439cc7390e2f1d2438b514b842a16c28a4c3b70b21451e1f985aea28b30042078bd6a287032c5765141801e03da89fc00f0026125289ec00703ee06b2069c14d01a544ee0108029156d44e639c8578a26f1db435851358eda19f2899d1030e0544c688381eea25f0f8c88f512d8b3a167c5cf512b8bfe27e288cd11907a144a62bc840f0e7644941e85117879e445c1bc51278d8e44963918704a2472d5c0e38be2a2432d4c0e38bb8a23f44641e7511d801a444a87bc59f21ed2d8e5b181c717f1446e33686e906f544668848702a22f1bfc88ac76d0dd1255e335866512ae25642dd83d0a22700ec003511180522e72379c76f0de5443e36181eea21b15e488281f0a2171d7436151098cde1cde39b8578a1ef43dc883c579220b1b0c881c75d0e6d4406012802916111aee3b786baa1ff2c5c1168afea1fb19ac33282470ba543ee11690f98b3e07c287bc22d03e143d65d2822d17ed43ce24b8468a1e30dbc1b581b903b9) (ReplayFast.packedGroup 6 0x2241cb89f692e300fc01e8b2b12fa2c9a4b5c66b0cca15a41b88365050e0304061896f02ce2b4c063888092bf25c44af914b12d5257e57d866b0cca2bfc4be8aa313a2257c87f84350bad274657d8aff12fa2a8c332866b06de0d7412b89cf886a17424bec66b0cca0dbc1ae8081045609544af4971a2022bea4b5ca4d15f619ac332836f06d6076c57b81c5122123fe33586650ae646742eb4883831a045405a88698d2e1d9c342480d940a03ac4b747cb9422041403947bd81d61a8c25b88808f731994335857306de0dc405d87c90ade1584223844f13ee27748dc843b07ea0f0233bc6670cca19ac5148669144e17bc2f88a0501ce25ba307c36f06d60d941ae918889bb1cbc34c426784ce1782204c3a701c60e8c87a8b8281c72dcc5ce822d17a1025e33586690ae615bc04b83c10b22038a1d3cb99177608b45b7430394ee0e945de40e38ade15cc04b83c100be19942b480950916273a06cc047000d025e33586690cca15cc2b7856106e20dbc1b5801108120f1c1c4838b07e6100405e8097144e27843e58445122a078c07180d914c60c0c53980dd08761742181c6690cca15cc2b085b911fe10e44fc40d98cd219942b48561075200d45478bcd1792203405380d9156e001c02184f31662139c51040e386de19a4332866b144e15cc2b783c713c20dc405e87cb04de063c22680c50cb615a42b08bcf14de2fb454885e1074e029c01a874b0e9e2b0440686730cee036407380e30d461cac00389711106010c181851102ae13cc2ac84dd144111162c091fc812f00442b9856f08120f1c1c5838908020fcc33586670ac2111421d84390b620dac1b780dd03c6025a06ec66b0cca094c2e940978cd619941b783650ba6025c126822501ba06aa222c66b0cca174420485730ade0f1c008838b06de0dc41c48401017a1ef41f9866b0cca23544be89dd0f72063c13784450c1e103c5e9860d17ad183e5f3860d17d11116332866b13ba111432d8bff17a22f942ee85f10c1e10343a7896b0cee03ac39588690a2215624bec66b0cca15f43e4897d075223fc539497d8cd619945e98a630be200d44b780e7101523fe1d4840f14d123565e78be3081e2fda3dec66b0cca27244fb87bd0afa29bc5fc80350be21ffc073896c881319ac334859100be19a4332856f0812281c3e1d1af2371154e05f91be858b17c416284810aa6184a33ec66b0cce18fe1f185ae896f0c240ad440980be15ec33586670cca196c2b785af0b6245848d79193140a1f0c0c7845104de17843a786770e5604e420489fe890317c48f344098cca15a42b0840909e2280a204c503096d02568fc920c80bf025402f85ef0ade15cc1e08a77177a2f4c1d289d0869b19ac332834d0afa47fa1a6c66b0cca23fc4ee40f186de0dac8d040e58afe443a06ac66b0cd2164202fc09500be0352070c55902f2102439240db8ab2035e34b87670e5103563328669101a19ac51385730ade0dc41b783c113c2113406a80bd0f9600d48fb897c81ab19a433291b900a20fe400480d500c2001c06d89710bea0d3206ac6650cd2203425e80e10a1211c4062865b0ad2158444180f1061202fc09c919509e628542938a2080bf03843348665012a46e428480c50ae615a41b880d511060c2424085f512e2035c07280070cfa235431f840500c6017c8cd803b23691c7633b86868cfb1994334866b144e196c2b9856f0ad215841e089e10972113431f840500a200ec8ca843b0a6e27e231fc6690cca15bc2b983c113c2012c31f8b2d16620e945284481812a120231fc11f0cd219941b883d7008e28848da812311a9120633486650ae615bc5de8bd3078229dc1d289e0869b2f4c334866502722fc458d849f142903562b9856906e20d9406a80df000e0184202804b02d10386334866503160634441880d01c228d42fa8970812b46e433486650ae60dc41b78401069a02540c780bd0f9502563348665069a15bc1b58095097a460440644098f0e1ab209cc56f0ac212a204ac6690cca0d343358a2723720fcc1ba85090cb615cc2b08409012a12042ac4095a37200441f9834d0c7e19a433285730ac202fc04a8a210272235429b89f9237e10ea09cc0bf0272001a04ac6690cca15cc2b085290a5a27e446a843b012a001a31fc6690cca15a42b0863f09e6288231fc6690cca15841b8835d0a5a060446a4481888a11444fc87cb087210ec04985d28813142406286690cca15bc2b485610e4e19cc38e848109e2288423384a914290d368dc840107e60dd41f18509018a196c2f784bb090a1c7438f86730cea1c9c3be86430c7e0d3418483070cb62f4c5f38a970b4210241e686ff0cda19f402e4409881210342ac49d197a619942b7856117e212a458d849f13a148365da8bb90752297a905c0110719482608a899102b51d6e3b7875aa40f19b4358819aa40b10f41ce5203807a46d21c8c39106f547e64be83ab23f1480605e87c8a3ff160c48848ff8afe23fa8fec03714dd47ee33386650cd228ac3358a290ae615bc1e489e30afa00d453745ff8cd2199c3328a2b0bfe285a8fcc3a5179d166633586690b321994513880b122227742c1803914dd47de33586690ae615bc8fac3c10b21450e2f89142a3e72f9c2728c06a3e30df4476c8ed033919ee33d868aa21f00cc537466f8cde443a8f7c57323db)) (q (ReplayFast.packedGroup 6 0x2b433586650ad215841b8835d023e060446981230f790dde08a899102ad02b63358665015a2874315866b0cca19dc08f8485140a0dbc1ae836506d6462402586690ade15a41bb85990b22001c89f81e486ef19ac3328677023e1214502857306de0dc407580bd0f9202b4025839f0ce628fc535805508da001c38883830cda297c37483768ce719ac3328677023e12145028669144e0dbc1ae836506d6039c8c4880b0596130c025866714520c24288818b0cb615bc2b0810f02ae1a8c33987630cea15ec30985f112de12ac14487ca8ceb15cc2b783c90706001a242c6650cd219ac513836f06ba0d941b5918910160b2c261857306e203ac05e87c90cce28a418485110316196c2b785ef01922bbc0ab86730d4a1a543b18675022a184c38f80350af612144ee8375079102b6332866b0ade15841b8835d015a14a4296852713ee234c5088185085a12a233cc0c3028d02b626b86770096047c33586650ade15a41b8836b0cf20464056880b019228141ef83f309291de611285b08cf3135c33b811f0cce19943358a29061214440c580c502ae1aa433c87810cee012c33386650cd628a418485110cd2289c32d856f0ad2190c1ef85ef07e6122c50240ad81d619ac332856f06e20dac08c8a7f015a202a33bc0e701d619ac332856106e20d740c088d30ef22874091852d150a19dc40580fd00e602b4063896f169a199c332866b1452189c14289bc815b1994334866b144e0b2c261866714520c24288818b01d6196c2b9837106de055c35186730d2a1c9c08a8559015a480233bc6650cd60d742b083710302234c091866714520c24288818b0cb615bc1b58119018a19dc8e447798ac215a427a43858cd619940088381070a27745028a8315ed07de1b2836f044a03b633586670b6d039e33386650cd628a41848511031603ac3348a270cb60dbc1b5836513a219cc351877901ce1204321864112de17bc50382af140a03140768157023e2b4c4948225000e199c332866b145215a42b0804d03ee25c2569c203239d25c64de84f712e129460268006946b011400340e793a219cc35186670cca19ac5148511031603ac3348a270ae60dc41b780bd0f922bbc5028aff0be225bc51a84b700a624a40d08a5113ba16640738af694a31994335857313a219cc8dc8aef140a15bc5288ad6946b19ac3328aef140a1a8c2b78569018a28d45694aff8cd619944e886730ef2199c51483090a22196c3214ad38cca19ac1b8836b0ade031408e880b018e25bc2b9836f01d602f43e489dd0b322b4c0d0805312512bde332866b0ae60dbc1b880eb017a1f242b7836b023a292401a880a95df199433587790cce28a418485110cd2289c32d85ef0c852a0e33586650ade0dc41b580c501922a0a569c6650cd615cc1b7837101d602f43e4866714520c24288818b0ade0dac0ad8a3f018a00d4541c11d10152946332866b0ae60dbc1b880eb017a1f244e886730ef2199c51485110cd2289c32d85931506014c49481a1090225ba4e8c6650cd6062c0758669144e15cc2b7856906e20dbc34a89d11016130c16581130222031406480bd140a1f2401a89dd146b12541bf91b893a315bc1b8836b023219dc58d460f8ae615bc1e4801106fe03da075c60f0cce19943358a290cd2289c075896f0be22c6a4b5c18d0a22031c25b460f8cd61994307880b12d6234c07f8a1112bf15bc2b084aa81d72744332866b12d6234c307880b01d6257c0038287146a2c6a4afc6650cd625ac469803b007a2b1c5a2816d163503ae07586650cd6199c5148669144e15bc2b485ef091e28123dccb3d0c1a2d22241caef15d903ae24189d10cca19a43358a270c1e202c16584c3031a01443338a29018a030415480eb000e00ec3dc81150d2a19cc35184b71102018603091b88f7319ac332857306e20dbc1b581e50176244401987c8890727444af86650cd219ac513860f10160b2c1b583650af647ac1578a07018a001c01e804109061ee450244838cce19943358a290cd2289c32d85690ac217bc2418b4517ce139c3dec4f314391ee6334866b0b221ee41db856f0ad2122a3dcc6650cd615cc1b7837113a2257c8f58a07000e00ec05d87c900820dac1b282af01d603144b588d30cd2289c307880b0986063402886671452196c2b087b9087627dc29b80890ab22b1c39385ef0ce61ef45024509831a4822075c6670cca19ac51485110a1222040758a04949b1d9c34b49d18cca19ac307880b0016002400686670cca19ac4e8496b92d6280c003800912d619943358a03000e0034005860f1016199c4e8ca290cd2289c2b7856906d60d944e84a038ac20dc41ae80c303010c0e1818bd292fb002405f80068dbf1b7c1a9496b86e200ec901495f8cca19ac307880b12be25ac4be8a03000e03043338a290cd2289c2b4837106ca29344b785f115da031c06181671101293633586650ac20dc41ae8287018601cc0c080fd11a528d607e8072940f0dac1b280c1055d280e335860f0cd20dbc1b5800b03b616642c991c093a312541578a05228625ba4bec6670cca19ac51485690ac20d941ae803f007600f402082f709ee2b344de89718c4e28724b5c95f0cca19ac307880b0ae615bc2b0837106de0dac1ae8081030a234c07f80fd02da2844039896b12e2001c005800d03b602ec2cc87c90782) (ReplayFast.packedGroup 6 0xdc42b7836b0236203c26182cb021907de52f8a770cce19942b7856914d604be24584791411043605686650cce15cc1b7837101761f34137818f00de03141ae810d022a1a643978753025e15ec8fd88d30b7207dc8a5825a83ef16e433286670ae60dbc1b880bb0f9a15843e49161087904be05686650cce15cc1b7837101761c7a052c05513c901be333866506e215cc1b7806f01761f32037c0610cce19942b7856900de0144005812f13c6029457680e5076e12545708a0908f22ba2072c6670cca19a42418a2a814b199c3328051025e278c1b8836b0ade047440780a500c219a451580ad0ad225c444280c9141212541db891101c904be332866706e20dac2b7811d101e19a451580ad006a0c0c53b880b149101be332866706e20dac2b7811d101e0664056856906ca05ac03788850192031c5048973092a04bc0298055125627940d0837f122e477c222412f86ea199c3328669145602b41b5835d147e0c0c01989e3122e0dfc54380ec80c3199c33283710ae615bc2b4836f06d60d9405d87cd00c204bc08e816b101e221403780c914121f0c345412f8cca199c2b9836f06e202ec3e6866b0cd21bf433a812f03ee1642097c0c106de0d7433286670ae60dc405d87cd0ac210fc3e4825b025e19ac00381f50b6107de33586650cce15cc1b7837101761f3437e86750cd21f2c2c9857b00c202b4228826f1456196c2b785610b7223fc87e85df03721d3c4c98751058207dc3b491af141212ec30884af0bfd1f2e33286670ae60dbc1b880bb0f9a19d4335866906d6076c2c946fd825e1994333857306de0dc405d87cd0cd615bc2b0835d0d160f1c8f587cb11fe09542e8843b009a23d2345c0610cca199c2b9836f06e202ec3e68669145602b44f1857d01aa2b0453780a71521055633586690ade0f044f18591012904be33286670ae60dbc1b880bb0f9a04bc008800f23ee19d2097c0610cca199c2b9836f06e202ec3e6856f0ad20dac1b2811d02d6203c442812f00262204037ca7f1492029c54f40618cce19941b8856106ba01840c288d680c301bc0048061008223d2030c06f018a199c3328061110a0144056857306de0dc405d87cd08a209bc2b48561087627ec0aa811f024612a627b8a2288cf0fd4020807680df199c3328061110a01442b9836f06e202ec3e68669145602b42b7856106d60474407806f025e0dd418189e308ce00cc48b8911153e02244fd915d0875119e33286670ae60dbc1b880bb0f9a0184442812f0ade02b43348a2b00a20dac08e880f06ea0c0c4f183c700de19ac52489110b250c0e261845104de063c2be8035016a0ec434586e70df904be332866706e20dac2b7811d101e15cc2b483c1092a278c504803501922922037c6670cca15cc2b7800d00160f04417830313c501863338665025e0184003806f00da21f4495412f8cce19944b789e30ae60dbc1b880bb0f9a0304333866506e215bc2b4856106d60d9408e8167101e04bc01a848f0952288c5358a0908ce285a4b7c5730ade0f040068061000e03042b78573078200341b8856906ca25ba4b8c3710ad20d94062896f82ce24a601e91d692230314333866506d60d9444280c9018e28244b9837f055e068403f48d3815a114433386650cd228ac40784c30596063432d81150d321cbc3a985dc9103199c33283710ad20dac1b280c502d60abc44280c712e521f6333866b040616da432c0c90a161422422caeb055e0a7c4b9480b8cce19942b7856906ea11fc40547cb8ae615841b7835d0f9520be33386650cd228ac2b7856906d60d941578495101b25cc2f98a089017125450447cb887e09743e4c6670cca27ec05689630b7e199c33289fb0cd6258c2eb808b15851ef63a987ad8e5e1a223b1c26f08a202c238fc65b23d21f32374c74d23d11ab63e680e581ca245a343c3710ade0dac34346a9901e043c58946a3893a129c50b4687823a203a341caeb177211ec5f6467797da2c4c24f8a1682ab063c044853701621a0c34387870ea21ab435381790686055233ac0ad0cce19942b9856f06de0dac0f283c7122e111622289e2896f062c18484b68ce7091405144b78a22471c25b44858cce19942ff8485142d19b605f916a8b331cbc3544485820a2c72096c12d10fa2194093882e825b04b445b8123136d0e160938b4c859315fc1648377a2e21782096c1250242233a075c21503c9037e33280df1089039e17481ee81bf199c332896312b2477449b40ad81ce03ac54b91b90cca19ac2b9836f06e203ac05e87c901ce15a41b280ad110205a40b5856f14ee029c563804301be202c01a89dd06ee004420283c1085a0f84096809c86ef1994335837101d615a41b280ad110205a402191cd000d037e07586650cd602b444091cd06ca15a41b8816b01be001a073c36501d615a41b886650cd602b4440816b0cce28a43348a270bde17c440640ada3721994334866b144e0dbc1ae836506d6462440582cb098615cc1b880eb017a1f24056866714520c2428880e70bde17c4502896f090a46ac4ee8599006a28fc1bb8053018a1eb449440e78ae603ac0568569080a0e1433286690cd6289c1b7835d06ca0dac073918910160b2c2618371017a1f240a586671452196c53b91e3152e043c01a80330af6014c57689dd122224a48d580f101f10dde0c58376890b))) (q (q (ReplayFast.packedGroup 6 0x251c4a2857d12711c7e4f785bd13d11bf610185b08dd31dbc3a246ad880e0f42354ca0d0c42283a34cc73d0af11a5e512890f0b06276a349c66700e625d430f89768d1718b431380608d1344445b54687a37616c233bc5a5226519d62d2860e8c231694893451d8cca01844ac8627126d12a648d85bb12310e16115910481230dbc040835d04b60f2c2b4856106ca0bdc27b8385012224c44d182310a6502461e585690ac213dc1b88081236a105c29988af012224ca1c2c3cb0ad2158427b8371010246d433386650a3a08c420b84a9129625244a186210709183e1f191328bff0e8c1bc45df8b8216fc0564533968213ac601451d96820ba460144bf8112022c44d44a98cd6199446188c10b7a2262242c2a92281120e27584458b42447a1e2c939139216f44e243c38b8615fc30243ad88ca0a0c05d4383878615b41e241f788b614542bb416b8a3a191a0abc19302d505561b982a3044903e6184864081e703e400180f28273131c2a184550aed04be0c582fd024a055a08dc00f035503b60c780550a1e056a06bc18b060a014c0ad40cb8596130c2ac80d7022101be265811880c31994333857306de0dc406580bd0f9a063c03786691456196c2b7836b0236203c16584c323f615ec09787670eca1a5c309806113c600d452f8115018a202a030c6650cce0dc41b5856f0236203c2b9836f019602f43e6806f23f619a433585930cca199c2b9836f06e2032c05e87cd00de0dac2b7811b101e47ec1e0806101da15841ae813923d60af44c984ab090904e62b9836f06e202f4022856906d6076c122809f085a10148dc412f8cca199c2b9836f06e2032c05e87cd00de47ec2bd80ad0cb61ba2076c0ed019704bc0658061007623d2097c6670cca032c030803b02722214097800682730d942b483710196018401d91d8819701bc0058009019504be03786670cca15bc2b48495141204bc0648686823b2fdc1168b8281db199c4c5857306de0dc405e806f00c2199c335856f0ad20d941ae8405008e03b4216809f22d2095c1cc83c923d61de2076c6650cce15cc0aa806f80c202043338665015a196c1b885730ade15a41b7836b06ca01bc2bd830303ee04e401d804302d222140c580bd0f9a09bc22891e90ea61cbc34480b30ec601544f280ed0706047440780350192278c8d78a0881db1994333856900c207dc09c804306ca0dc401d8169110a15cc1b786690cd601bc02280bd0f9a02b40c580810cb615ec8f487530e5e1a243b18053125601544f28005060615bc0768593235e462c07b438380c207dc09c803b14fe2bb433386650ad2010c1b2837102d22214022806f060619a451585730ade0dbc1b580bd023a29243e6880f006600d402a8053122e278c4f2892b235e462c40641f78cce19943348a2b06e215cc2b7856906de0dac1b2800d002600440b580bd055e047444287cd12e6203c0638aed149217cc01a8a090706278a09cc007018204e4097c6670cca19a451583710ade0dac576811d101e04bc50485f312e60a1c501899315a203f446b41398cce19941b8856f0ad20dac1b280c5023a203c0978a09019222144b8816a825f15bc2b4848e81db035403740a58026001a037c06f014a2f3c3338665027219da052c06f0cce19943348a2b015a15cc2b7857d078e278a037c37500c2199c3328669145602b432d83710ad215841b2838f014a278c226857d097e0eb451986f90ece1ca403780ed223a001c5488043008e2cf40b48be3110a054c2ac84e1095103b603780a50ade15a4060848f071501be009806e81cb091410040a58cca199c1b8856f0ad20d9405280c301821fc424780e502ce203c50480c9110902961b586650cce19a451580ad014a15fc48b806100de004c1b8856f0ad20d9488e8007008605a4442812f023a039440780c9018e28240768972825f0dac1549184814b018403780130cce19941b885730ad20dbc1b2812f01820aa488e8007017a2a4402187cd02d2221430780a4825f29bc333866506e215bc1b58aeb023a1aa2037c0610cce19943348a2b015a0dbc1b5836503ca245c2bf8b5d088a00440608007223a01145488225174a082449540618cce19943348a2b015a0dbc1b5806100de07dc097830309062b02181c66b0cd24522097c1f715662b1c33386650ade15a40978abe83ef0dc42b7836b023607da160c00912c907de33286670ae60dbc1b8806106060b0405d87cd076e01bc2b7856106d60d7440781f70066245c0ed81850956235c2428087132606e44b140cb8cce19941b8856f0ad20dac1b282af023a20bc24a8973101e2bb40658a08890715fc0f289168583199c33283710ade0dac24182c08977089420285b6890701bc33386650cd228ac05683710ae60dbc1b580bb03ca1ab2181c303015a199c33286691456278c2be80d514dd11165fc8b5d0cce19941b5836510890c0e333866513c60dc42b9856f06de0dac05d87cd006a0b0608d880e821b2b1c560860d159103b61bf80f101d901be08686650cce15cc1b7837101761f340c7806f018a01841c7856f0ac20dac1ae811b030a203c46b80350066278c48b82c1072e27ec3e48089154603f48d889928583199c33286691456130c165836b06ba285c07f85331636044434987870e42129430685ff1626264c8f582bc821b199c33286691456) (ReplayFast.packedGroup 6 0x15e4881874681d309641ac825e80e7166c394406d8f0e1b4a02fc7cb00be15cc2b0806d0822013435483710ae60dbc074406d8f9601b45ed8bd117ae192c5eb836b06ba0af449c8072882301b43e58bdb17a22f5c325856f0ac2129c5e686650ad22f2427884e51182283a036c06d0c5610443e5805f009a15842b986a9887e1aa2208c9030f9610442b4856109e215bc25387c28d530f7433586690ae615bc1f991f4882315a42b084f10ade129c6008411158518ae03687cb06ba0dbc12e85610ae610fc2b4862b009a0f844b782008c5701b43e5835d06de09742b08573087e15bc253862b1806237c487871e8c571aa44a5406d86e215cc1b7804500da03a6122891701ca07f414786ef000e236404d406d8d6201142b0805f0cd619a42b4836b06ba01b41f084f50c560bd40ff82bd0b2646dc14b406d8d62241402282f503fe03a403649058ac215a427a87cb00522412358c7cb0ae6158421c86b101ca19cc377c3710ac20d7449846b18ad2158427887cb008a252c354890705ea01b40ff46a98ac215cc3e5843900521aa2086c6b10335017e0868bcd0f962f442b9856117b62f5c2cd864b00c215e439d87230dde246c21f8ab712e201341ee83e307e62ed41be847b00be2b924b8cbdb179a19942b48561179213c444084e513e1246e3e5810d22022dcc1b885730ac20d7448d824501ca10e44a0893185ea0602339c0450ce5039602280e491c30124300c2f504010436880810d172a1f2c60188e10ae6158448d843f159a1064300491b809a09144bb82009207008c56646018ade1584253866b0cd230245fe88df0c0227ac38f89e90afe06e448149078ae6158421c8beb238a241a470c10d181223848808b950ae61f2c2b084390ade129c4b8890f11be246c483860103720bd449849078ac215a4279856f094e2fac5fa88df120e2d324b8c56f0ac2129c2b987cb087209145f588df238a246a470c10d0f96300a300c6010cd2199447049458cd2199405689f90afa2722382c63722f21c12495c21903fd243e440840f1575236603380bc8f8723042b987cb0ac210e448788810bbe103c55d8be9048a192c3e146a98ad21584278856f094e23645bb840f121d043649589730d5201342b78561094e1f2c2b989770402091421f88c112e2043420c894492ef01343e585730ad2158417a829109ea0f8421f8917848a0702354c56f0ac2129c3e58573087223042b4856109e2199448786a9081e0bd45f489170c96283a4b9c56f0ac2129c8808b83172223644b8860d171d24ae2b78561094e1f2c5fb8c01125625c43068bfe92e319a433386650ad215845098a150c42187c4d58a0b12df0bd427a46298b0218a24aac59b0b422f924a5c7cb0e9d250602280a281d30f4c8dc406d818615a41b5836506ba051c00382bd00da03a414b47cba1fa199433585d3049a1f2c010894092932e745d283a31731180633486650c0244ac03946018bf618044c049478cd2199c4ef861f13a91d1630686068b0719ac3a289470b0615fc4e249478cd619a44f98581138d250e2f789508ebf1d243af47738e921dca49ec6690cca2e0c5c88b950c9602b44b0857f11c524c633586690cce19944d089e913de27ac4f689030afe18845fe48e191c227ba495c92b1801246e38f89451805211633488448e8b19ac334874491bf2f6c4988c0891b3250c5c84881927a246c5e84845908a220446f857d11b1251633386650ad215844f789ed121e188427a82f51341250e5b9849d16fd25060118b72927b105c20c8bc892732dcc15b8b0881d303a40ab4931893a2fd2208c5610ae6020421f8c0317a22f944958411121d24ae5e8849d17dd246e2088be49233167489446b18af247443584917922e261c59c491789d2139459a49158ad2158427846938d261a2c33380730d2618844c449058ac215bc2558665172a2c9c5c58b9115f624145bf49118c9604b246dc66b0cce02b450d8621136123463068a0090ff135c23747c9869a16f443f88da83630d343e485bd0362236c5bf84e9164d21fe33586670b7a187c34b88d110fe048c59e43c58cd619941e2490f8cce19944f689ef0c3e279a354c6670cca1aa434589af0c3e26b2485c75d0e8d241e27389e6920b192c27484a1141d23fe2cd864b0ee123e6325863691d70bd427b48e98b4213ac1e846a98cce199435489a88ee318dc884877091bb13a440648db8cd619a44e98a190b06242a422c66b0cd22112460c8c111ba2f5a460c8db11811c7e33586650e3e2502472c20903dd23864bf85fd13d523765e684a11611236e24e84a31621234e113910c91870d3433586690d2e188431489b90b06265a34bc66b0cd2199c34b41b18cd6199c0d885bd121e187c48548c197e6127c58e473d979e009c589434d8cd21994056834d0e7a16044f048998c6e2abc23748818afe160449e487d8cce199447188e10c3e236a422c95b11ba160c49d4777804e2bea364c6c90c6e1b643bb482f893a203639c846e8f9319ac33487c9131a25e42bf897a9017168c88647f180522f3a3e5d13b15551f26335866911d223ac2be88e48f872fa45e486650ade158458684af094625523b4c74f17a11d962d286670cca252c4a486210c3e45b23a7c02917151d1648289070afa23e239ec6690cca0d3448a47298c96171a390c66b0cd2)) (q (ReplayFast.packedGroup 6 0x15bc2b983bf224e15842048439012a0f12491cbdb17820e8c5fe491da24e2fdc8938bbb17a20e8c02f8ba908122f942d291d30cd6199c31f8378897719ac33385730ad20dbc1b284ba8953248c254891c9247177c3358665124616f4492467d80820fe41ee440991fa10248b091270ade15cc1df80950cfa0f163358665078a177c49d85bb127d44ae02f87370af2442c36b81ed173219741bc48fda2c247da3b4c59b0e7b08240864409a24e102433ecbd1003a29ca204c36500be19ac33385b106de16bc1fc82250ac215cc893843f008e458420481a3000e080c33e873d0ed21fc614981c08ed31da437780e323491da602f8769074600a45b7476986de0dac1b2835d00522dbc5b5859f23a9102689381bd22761da489587f10ade15cc1df866b108a0d3420485bd11f944ee0de91270ed244ac3f8856f0ae60efc0d98844a257017c0de867d06de0dac1b2835d16de2dac5c18b730b3e44a61d191d4a24f19ac33285d2a2230dbc1b581e4a21f19ac33385b706de0d748b483dd03ea096a884c2d30c31440e0098388956703a412d8273037d2ac65588ab30aed440600d802518c943fe051809d21eb09d405e4ff38036332a7e5c01b1cff00946334c7d803631f272dcca300323bca4bdc22712f537d61cf839a99233be45f6c01919512b4e0148ad2979b34f400c8c1a976b478436e4b9d894211aa5c7c1d5037d2d766fa8017169b007c6374b418036305259ec18101452ce600d8cde966f0c4c1388372966b006c0128c6a966300a48604b2d873a2c9e1cc84c709552c76693847f1b3d2c6e59c8b3706e52c4630685869613094c55d4aff88f239fa57dc01b19b12bde00d8c6695df176c2c24a078052281a576c20303dd2bae0138f3e95d300947944ae5874a3212570c0251e292b5e10191da95a7006c63f4ad188ae0e6255dc1d503792ade16a81e29547139c39b85790e061c644b94a9f92e21d02548c49707392a1e263854709552a1600b8ca49507329453fc0191de929ae0059112949311ac513c39f092e0e6a4f3c9e70e0d28967f980271dcd24ae1db892a943324ac1e84a1787c60f3a03fc07f000201ea50ac2d30c2d0ee621283b9073119be33786b49427006c64c4a11804a34c2506c3b707111d9e1cf876694170b7430b4a098052422a503c01d19512816006838894030f444fdd17d08d927de013801d18bd27ce0eb81bc93e33a5423e908e93df005c6e049ed9f2a11f472d415f8282064c0af857693d711f4235495789ce255a4f4c01b1921279e33881ec93cb0ecc1cc49e3876e0e624eec1c50335276e11881ec93a7009c4e8c01d18c1273635783529393006c64942b5856a0acc37249c7876e0e6a4e2cfcb004e3b724dec4c90c2d26e61cf8471071526be0098719224a139c3c3846d135b0f8c238838c93570f242af84aa93430ac40e181be932f0eac63f49938c1a17da3aec75d0af126361139104855b0ab40d6498b88a245ca4c4c525063a055a4c3c1d10379260619c818492ff12742508ee28ecf1d9c1cc497d8396066a4bdc2b1038125e639b910b03da089c4bbc733226e06f40e1819a92e71d041e88971892e1db24b7c4e707320e6c203849712af0f448be87409297070c0de49498e321ada49cc253037924c621a83988d8707040df822703861b0a495c40707311b0e36181ec923711ec3a4490f833607b4483c1c3044e06f2482c03d001a001a481c60d0e6a1d6c30348ef88f211aa432d0170ef7009c779476f80260e323b6c40707391d9e20383cc8ebb1c6423547578e721d023a8c01303591d268ab846a8d5b135c356474189ce11ba39fc5dd0593263c392426d84da0b220aac31302a91cee0c591948e5f16744ab409183ce0242065c18d0195102602f84088e47197c8f146fb818a273225ec4bd10c90b1633082c48dcf062c8bb465d80be252207cc65f01f11206330848081c7017c07142678cc6099a04bc09700c1193e01e897c8c3719a430d458f8cd2163a309c6610c2505660c5815882b7062c0ad464d8cba19320c7c65d0c9d02be0c780ae816b063c05a40b1831e02c22f0c6630bc104560c68114822306340884113831a044a321c65f0c85190632f86408bbb198c2ee46d58dce1b52368c6e70da11aae37386aa8db31cbc37d46af8e5e1aba348c6d90d211a8639186a08d1f1c8c34746818e461a02385c7510e151b363a886cc8df31d9c37c47098ef61c2234fc7490d3d19fe3ae867e8e631dbc3a0472b8eda1d5a393c76d0e7d15e639d85788ab31cc42ac47258e561562371c7270ab11b86392855886a71b8c1a941898dc20d4a0bcc18902f102ce0c780b282d7199c0b54467801a119a037c19500dd237e009838a8ec7063c3b1412f8a0a04ba46cc66323d11f2e00791868f87177c47740bd832e02f205cc197017102ee0cb80ba82cf064c0b34165832605920b4c19302d106160c88184830306440c045ed8cd617b23c3c5a5079d04660ca81188c3319a430c46178cd2185a30ac6690c29060e0c881828cb3199432c46578cca195a32ac6650ca9194e33286528c8f199c3234747807e24aa1d6c19707591ca628c91b28e3f01341f046ef80be2e72372c3530ab2466437246db8db60d4a369c3530dce1b92358c0251dcd1aa621a839c8c5707b40d9819a882312741b8c4e507a2097e8be846e84b3) (ReplayFast.packedGroup 6 0x37e272846e815b139440640918af2449434c86710cd6199c89983d107c61a2c57685b680c31d7c89c405b8cd6199c2d783e30232016c2ef80ad07e60184896913314d200645864061812202b418186670cd601840de85b106de0dac07540ad80c2070433586670b6216bc2b98569015a101403880630526001a056c09100c2070402d80df023219ac33385af0ae615bc2b4856107f2060c558823117320134204406180b6037c08c866b0cce16c42d78091224e15cc2b785690ac201841d38b6f043208cc2028ab1085a1d3a030c0610232199c33585af0122449c33486650ad215841f9830309e2038c0568b9117062ddc5ca8b7f0c1a192c2728a2081c716744aa8bea815b0244181811900b608b4333866b0b5e0fcc056866b0cce16c41018b9f042a1ccc891920716ad02b6333866b0b5e046402d85df0c1d0186333866b0b5e037c5de83f317ce046402d85df07c6113202dc6690cca02b40e083d300c225841ea86670cd616bc28e83f317ce100454b81190b3a024418180ad037a16c410183e306de0dac8f78a7703ca452c5d581ed0d8e1a04892805b079a029c20380e3158d147606f81190a3a2efc3258bc08a3b02b40e080df0cd219940308961177a0f562f88289125d02b6334866507a6258405680df01220dbc1b583d5177e0c0c2c18bfa87ab0f4c06f86670cd616bc04883d507e60c0c28e45838afe078c471451d8cca15a42b084f112b214748f98bf08a3b19a4332896100c217c4306892f17fa0a2c28e43d58cd219944b080610ade15a45de848b12850f4e06f81190cce19ac2d783e301220f4c5e08c09180e0fcc1818beb17fa1674306893b22650f4e08c868301be199c33585af0ad215842cd864b177e0fcc5f484f109ca15e4892872e83630f4c2784183808e10b48f7809e81bf199c33585af0e420fe41ba81190b6202442b9856f0ad20d943a783d307aa10b406f821504021804148828b02d2070431791df0b060f241ae8561030606c41198b830f922e520d8cacd03622b02317c36f06d6468a2c1c56906ea15bc24586690cce477c49e85830c5e1a0c23c894d129e17c4496468397e6192c5fa462f980e2d8c43e45838cca018449788e312a217d45b140df81221c843a7842d0cce19ac2d783d507a615a41ba856f09160fe408c85b1040619942b9836f06ca089406f80c30cda001c0d191df037a0f242c1884517fa2fec341864b12a1160e1b7836b06ca0d74317858316d5037e33285690ac20d941ae816905ee060c06f877704622cac3b2812c8eef0d742b081830cca2b345648911154d037e1ae836505ee15a40b480df234a1d965d9864b175d1d3e2b0856f01221d36255839c8e430dd433586670b6216bc04891270ae615bc2b48561080a01ac0388063000e280c04d84a989564812226c59d2265046689386670cd616bc08c8be522c22eec1f18c0117fe2fbc23c837d0dda1c5c5ce8b1682330f2c89380910ae6158408c843d12be0e7208cc119224e2e2c00d8a7288130a441004119837a449c600866b0cce16c42d7919312be102401d80710232026a204c09107360e7c0e183cb0cd6199c2d791270ae615a41b7836b080a271c5fb81e522962ffc5d4860d0b4a0f1639a87310b0d038e2b0835d013e028404bc0430301024604b912717a21d3c02f866b0122199c1b7836523d61de404b91270812038c4408ac3012247dc2b9856108720f12071d127012e02448f58b6123ee10245f286690cd6164c0e1805f0cce0dbc1b280e3089a0892071c05f1752169433586670b6e0f8c20083cd15261bfc1049206812f02442048573224e158421c805f06de0d9425480e323d6089404b87210dde2d541048a8e8e431c8400e8a3f04122952390c01d14b5038e071826780521dda071d12704ce102439085730ac210e40714721881e196e5b9801b14c5160e118822d1555038e37780e30eca2f6a254c66b0122199c8fb844d880216ba1e2c03b223a280c051426788122f2400e8a68812f19ac33284a8812310242b991270ac210e4048809717c904761169104812f2f245f185730ade29a41e383a9078902468938097123a15cc2b084090872024400082671586220408e4307841225e2133c091000a247488e8266858b0f8c2db4267a24e010c2b98561081210e41b7835d017a0604050411d95862fdc5e885730ade0dbc1e38a7301760e241d484010f6a029c5494091a24e025c5fb891d0ae6158420484390ade0dbc1b5811d15862204048800700260f1c0f285828123017c5d485730ac210e40618090823b24742b9856f023a003420083c7071104762b991270ac2102421c91ed013d025e2048573224e158421c856f012e0f1c1e241199406001a078c70907d5025e2048573224e158421c805f073e24fc20780970e422e943b28bfc812f24fc2078573224e1584204843900be25145d2811d037a256c02f8ba5045208bc51987c30cd2199432d856f06d611342de826713f21d543a5874d23c2465c162896d012e03c408c89250ffe0c1c16586d292b72ff4056864b17f525162b991270ac2102421c87c3127e103c1cf859d0752251453d861f223124fe1cf8573224e15842048439179e24fc4a28bdb0c962f5a49fc6ef0b3a19ac33385df127615f4056895d17b61884886493b8bbe19ac334866512b616ec4b0491d923a)))) (q (q (q (ReplayFast.packedGroup 6 0xf3614f819c858b08248de4091812229bc00c8b12828b15cc2b78145079a0b14203860e858b02440a282c5174a025409e8be2879b02441628145174a02545f1813d012a101c8b488d4828b19ac33485730ade16441e091b907c60b140a291eb0cd619a42c981c3012a199c25385b1040612a41e68bdf0b4a2d5a254cbb70b4a2e62253d1b907c619a4335859300b60b140a281b923d6199c8ea8b9916a61bf436143cd97be2d42162c0950cd6199c2b985690b6216bc0eec219080906d68a5911081c716940da409181c645a4203809103ba016c09e8bb321fa09345ca8021159904f602d82270cd6199c2d28699226619c416240e3879a0244604809500b6300c0718c070c1a129c39a87310eb6161c0e1813d05622c842508744894f02446048c070c1a025460180e300b615cc2b7856100be452c5b387350e62161c0e38b95048a12a21e6c09117e90776048809517d5024604885a300b6089c33586670d0d06d64f383cc828b016c335866506de0d7412b89cf04a90246048857b00b615cc2b78145036a473c0fa800707920e048dc41b5828a016c3358667036a07cc2d841b5812a24540a2914b0af6016c1b7836b0e8e47345018143036a129c2ef81dd21e243f43498c0117ca17f429985828bbf19ac33486670bbe1a2c30f89bb137e15fc47b45df8cce236c2c1857f121a188447845838cd2199c25dca1f0c4226ca253c623012a192c5f48b4909d6236c2dd9118836b06d43328143025a1ee45a24145975e05145d541eb84b201ca0dac6690cca288434589c0828b02545cf85a10cd619940a2864b175217442038095173e168433586670c7e44ca0a2c60d06de0dac1b2835d22721cd43af87310c0a161c15881c3037e06d45b5413d86de0d740df8256812307ac3bb809500b619ac33486670cca024409e8bb717d22e7c30689df13c2188430e89990af207cc36b85830b6d04f604881eb0eee15ec33486650b4204f45cc8bbf229618344f087350c961cc45dd858721fa44845b7413d812207ac3bb80950cd2199c33285690ac20dbc1b5836506ba04f45d784a70c1a277c4f086fb0c42251c56c899909ee00240a2413d8b421ddc04a86690cce19942b48561027a18344ef89e10c42251c4758998827b19ac33385790dae0de41f183e70b6e086454c40918bbe079c2d18399080e024409e44a7812a19ac33385730ad210142d7413d83d61ddc04a86690cce19942b48561176e2fa430689df13c21bec310894715ce266427b813d0c9e19b425d41eb8eee025402d82270cd6199c31784a70b4616c410187790d1607aa3bcc7650802025433486670ade15a42b0836f06ca089446f848f09e227544eb82a90be225a23b2c66b0cce0dbc1b285b722060e240068224894f19a433285690ac2129a317c05b0cd6199c3b285b103e618ba3b2c09500b619ac33385690ac216c40f984f10ec91dde04a8be70b421cdc3818777142e46e23bbc09517ce13945f8462f8d16199c332862e8ecb199c332899513b218844eb462f933a187c4cd44a7894e2eba2f9c5a30af21a6489286710be5177e02f85df1756168c04a85790d3244943388be70be7168c02d82270cd6199c0f681f104061a2c50b85b68bbf017c04a866b0cca177c5f48baf0b42024420385d12289177e04a86690cca15a42b084a78c1a27842788946812b19a433386650ae615bc8b085df0be6017c47e83bf012a1d943bb85a3174a2ebc30689df0c3a278204ac0950be615bc2b9916111fa0efc2b485610916129c31788c1139518be2f985df0c5e2f6c3b2877900be11e45d1859f17de10cc0118abe812b17cc47e916101291de68b4805f1766167c60147778cba168c4914765a2c217cc47e805b044e19ac33385af0b620f8c101912a8c5f45842f988fd00be2e6402d82270cd6199c2d785b107c6080c89585a3178117ce8b0805b044e19ac333862f0be62eec3b2914b0b622e6410191a48ecb45842f9862f17762f042cd8b530cd6199c34c86b90b62080c0cd81c323be2ee44be8a5e8d07166c2bc45f380b618bc8b085730ade0dbc1ae85f32296096c12b842d23d6183e1e483988be7177c307866b0cce16c410185af07c617cc341837d08f22fd2341c6830bbe199c33585af07c616c4101860f0be61bc435c819b0386477c5fe897d14f51a0e2ef86670cd616bc1f185b10406183c1b2836f0be60dac1ae8b648be7166c2f98b5908f247922f9c6690cce19942bc87330dae44dc1be819f08f217cc2fa86831455183e31786670cd616bc1f185df17de11e41be86ed0e2e18bc5f7846b092e0e74216860e8e5f10b433e462f8cd6199421585d08bbf301c02d862f0bbe10ac5ff859b080e089c39b890b00e630122efd161180e2ef402f88fd17a62eac5fc83a30b461cbc8e985de8e5f168c02d82270cd6199c8dd85b68c5f301c8b48bff0b3645845de805b06de0d74317825b221e017c1f1872e8e9f070c101819a8c5f301c8b48bff0b3645845de804707ba0f8c317872f87321c861cf91d48d931b240f846818ee61b12317cc0722d22ffc2cd9161177a23f45e9912917f1183e561801f162d177e8b08bbd0b070f8c1bc451d88f21d72204c47908d10f560f281bc87a7086401f81fc874f0f9c899414582760512162c1ed04060b120c1d1e10dc50466021813f00ca026a075d1d306f5) (ReplayFast.packedGroup 6 0x24f4204434d8b360d323cbc47b22b11e362cd91388dbf065c0c88107885a0272066c0c30f8502161d28571032e064c2b5819512c2021400480cd0f2e1e3408380c9092a1eda083c0850012041c5674693949a1b7a246c343068a1a4c0ad4107819a065c0c8879f032a03ec3c640cd810a00240668a4500322b3a066c08512c2041c0058009032a064c3e985710ad61f6c066848d0ff11fa6520801915411f6e1b48363032a0abc3f5410792c2041c0158a5c820f0004042800b020e1f6c0198a4a8fb7021400487db019225842b881910ad603ec24a88b88fb70004042800b020e00cc0c88193103a03ec5254107820e0da40c8819306da180c40e883303b61f6c0dc884f01fa00ac52547db8326064440e8197013621040438a41021e2a82083ca53021e2bd2042c19703221fa43cf8969020e22843ed87e3111606e444b80010136021453e47e98fb603ec54047e3806628ea3edc197032206543c687db12d2041c4b687ef0fd206e43f1802d147525e6203809c820f2a040c88195020e04043ed46038192031c301496d8002065c0c8896c92d325a4545496d844e021c04d8a7c92d3006c51d4961801a28ec00c8a8092770b5416681be86270c4c18b85b480631a3c36b80d100620dea2c3c3ab0c1a0dec49d858692bf002c11181ac92bb0aa408d495b89d211ba4aac2ed06e521a609f851902ad12c616584c3022621a405944ad89621574256494f859e09cc0dc81e2929b0084542494789d211b24a2c4cd098a0e6a146c28d0359250e2ad85670879087e110821d06e5086e10d821f06e524fe235893da2aa0dea49dc6d70e85237e023842d07b904e61cb81392206146c46f493791262b442f6493587320e7426383c8925f09dc3a28893073124b621983dc924b127c23549238d221bc248ec1bf066e0b3402d48f787920e6a168c2d1037d07d60fa823703e623da48ac24306e507d60ea8001035207d455d491383aa0b4c0df48f783aa07f40ff8b8f034e090c16688f681ab084c06a466d842a16ca06ac1fd03fe19b406a453f8a7e195a475c013009a23540d681a903fe0c2c475433b8a920cea09cc1390a86237c26285769223004c1c683df2206133429e851308aa15da486c8810e3e23f61cc839d03ef14ec0fb48e387ce0de2460c2150b690356005821301aa230447181ac91ef0c2c1b948f5809207fa476c4e508d9239e0ff81fd035206b446a830b11cd238e18588e291d705140fe88e78662238e139837291b7148c0ab48d5835a0b540d448c387560de2460c2130016035416a81ac912711842f6489184a60702443c51b0aed1cae108836106aa07ec0ff8001008a06b40d4825d062e07543954881809a0f7243ec453087921ee0228245101b20340724845893a255a3ffc237050206f21d4c24703f907de26381f6826706f43ff820080f708643a3807b07520c3c099800902cd204e026813d101b06f43ffc1fd065e0b3c18647fd8a9615342ec430d84f20c341b947e1859e0dca3eec47f06f5165e0ea85968f9311b4348871a8f8706440c982f5027d1ee60cb81910f211ed60078193032a030456d4791848a026a3bcd15508d91dde0cb8191032a1ff43c880890fb91d9600983170b4e05ac1c647598b6216cc18b87498a42191a3a2c4570b9a09dc2f6472b8b6a1bf62d886fb88ba17b2377c24703810dbe05e80b904ea0dba2c7c2dd0b1d056628891e122ea1b2c320815905d2082a361c5450675025e050809f0a8e0ce404b433b8676195a34bc3f307b90166015805885070a0c05e469393220442345c3bd0b2d1a2612383d28d0f1004502466d807e07f419881fe8cd7178c334833f0ba119a62f185d48807100c333c5e30b65016e02d8b3682bf016c0af41f780b607da09cc05b0271055602d81548ccb016c8cf457780b615da1b9c05b06e5197624e83948cb717b413b820f841e07f2317c4712299113622688cc8c53048c4314623926a24dc30f893284b309642e345f98bf211b438c87588c1f2524236460391da0dea2fec42d07c117ce23e914c8bbf11e43a4458390da22f4090899e8b03204c4498125112115ce250875c8adf1cc43ad85871342181a2b4c0130351158638c83d1080e453c1ce4533892e45bc1ce44a985d207c2253c88711ce03fc3f0444d936a048443d44398092030c0a443a9807e01e21b7c04503f90dae273846c812311e41bd406180c20242086c20302190d9600488f486bb011c051434d8c962262181c4a11019099e88a837c836b187c45b4145809a07fa034c069017904f6026820081c701041fa83dc81bb12743ae40d58426002c0d4409580220e22048c64b0c05017e395873280b719ac333805b012a02441cf80d500be2f8c0718beb0b6207cc0da834d01ba230c310862881c7025402f8beb012a017c5cf85a30cd6199c2d88203012a017c5cf898d00b503761cf86690cce1a5c2c0857d1225017e02f8091073e257c1cd405f80be2f6c02f85f30ddd017e07180dd22d20354048809500be235420783a914e5017e09e80e301ba45a402f80d501220e7c32e876507c611345d440dd812a15cc2b0843901ba10ea071c05f00b6089c335866706de0dac1b2835d04ae45a48dc85b1080e0f8c10180e30d110356048839f01a90246335866706de0d940a280910606017c2d885af080208948f582670cb5)) (q (ReplayFast.packedGroup 6 0x23c44d8861b0b56188c4cf85f10986112c02a896703420abc062815b0e761a940b88a4d0221021e0a8844d0a22065c3d78191115e158c2ba82d9136216ac4cf844b00aa032438e870b01620fa4040808701120f2c49989a30b9a10f2064c1970f5e054422682d9136216ac4cf814f032a1fcc2b8856b0d4e03b406280c9091e269a16cc65f029e065c3d781950fe6064445780e10ae20da40c380cb0c461864193857b11b21d5436982bf142e15ba0a8c3630ad6191a0a7c0e106920d2c18281510602053c184891f12ce26d42d489b10ec6065c3d78451032a1fcc2b880b511061eb426187530c4617842bd82d88ec7065c3d7819500561fca1bbc26f08a20dda384c193032e1e6c42e80e104d209bc41d85a90d450b2622882c911b11abe371870907d11a8e0c8819310ee0484464462381c2188c4d9444d81c206440c9844c8c7b0db41ad81ff03f6011412e463b842a07ea311c191032621e22b7c0e10322064c4ba889f0246213229bc43f07b112ee30681cb07890f56306856e828708248af411d8b3e0472070c1910326050c07084bb164903860c8819302862d2c0708b2907aa089c09e81fb1666080c10a85a112ee2c8a1eac1910326050c0708b2901ca158c1ad865706d20db429b82470c4e07ec10a83d48a6f06440c98143154a03845948b3f0a6e06440c98143168e05e45a54537880e105c38f8b32897706440c9814301c22ca40cb8021154a01144bc81910326050c0708b29008a2d2c5a3898d167e08040f5c22702f3166c0f540e18322064c0a180e102f214dc5a585710ac60da41b1856b06b6191c5a18b470cae185c3138b3b0c1a12ec510417986c615ac323856306b605e432b87b082f314dc07081910326050c5a5856306b6195c2dc86230322064c0a18b43146215c41b486a302f21864313c5e30ba505e61328191030e065431e82e505c2189c40788d7145614b4043863b02f118f61328191030e065445b87f7138627042968087065205e431e863b85962732311c1910326050c5a1857106d21924316852b0c3e188c45a832b010e05e435787890ca2185c3fa453781c206440c981431696158c1b1856b06b619643d886470a6e06440c98143167e2d1c325863b0d47188c31389628c7706440c98143167e0da41b1836d06b608c45528a3f1666139458d45378322064c0a18b3f0b462d1c32589590ec608c488c8aa5147e2cca070c1910326050c5a583630ad61f343d886471016038429b8b3f0c962d1a29bc3630ad61f34323880b0322064c0a18b4b0f62038431686210ae20da429b8617143d14de2dc83630ad61f34323880b0322064c0a18b4b0f62038431681950c42201c17082e51462061c16585371196286a29bc1910326050c5a185e3167618345a340e185c20b940c8819302862d0c0f3857106d2061c0ca8b470c2e1a8c313863b036a2024510860d09860b2c59d80e10b72178c50e826f1315038611385a303ce28c40c3836d06b62cfc12d81eb010214dc22380e08d4706440c98143168e28c42b8856306d2065c0c3836306da0d6c0ca8a23101e221446b8a2b0a0a14b430684c316762c6c2728b331376096c02381070d462cba4ddc5b90bc61cfc514480b8322064c0a1880b1695218e21983e08feb06440c98143167e28c40c38195136a218c3fa89bf0a0a18342618b3b0e7e178c4dd480b844e202a3e6c56306b6195a3e3c26f0bb91cfe13784510e7d1f1632586088f6701041fc83de8f6306440c981431696065c1b1856b0f66191c3d847b38322064c0a18b4b032e0d8c2b587af0f8e188432387c48f631ec4313861f0f651ec63d8862d0f9928fe023819703222762501c2470379097e12f83ce919f139488f41b5836a189c31088ce836b06d44574763844e065c0c8840701421d8a4ecc22701351d8e0458aa489bb1a6c33d8a0282e706441cb842b114a15f45f040cb84de130c1658309019605dc0ba817106a61eb426e89d881970c24288845104de130c16586e50ab205cc0b7867b0ec605340654327832222bc1938a1712e928ee26e87ad09822812519c57106d2185a4fcc191063e285c4514693858e09ac01983530d261eb44fc4a178ae22852502c035089e280e08a89f9829a02d2349c03304d61a4c08a49e78322064c09381250c4e20b24f0c19703221e7413788b093bf06440c988b3024621821fac19103260fd23ecc19703221e7422884471162172445447d18322064c0ca87d102461f624ecc763029a0442465c26f08a21b4c3aa85dc90f321e409088ca93af048428888cc8fbf06440c981950fbe04843ea46298322064c30f83f58c5222d2071c3f5001a038c1ef88df0cca0e224eac9450aed273e1cc839d073e125c49f49a18412066a4cec02500522bda47bc96d11ed266e12281bc9333151c0c042d985b2186213dc27b017926461f983de931b0934100496d873611541ce4969863609c4112496192b613a48c648b987be114c1f048a188ae17b23f0c22312be10043b2c5b30eca16d2300c2f50092003c15482970c0207fc0d58271066e08443f0489788e203da02cc059019d222e23d837b0dda1c5c3f5484f85ea0512420c54d0cad20ce2cf85788fdf092411c83728fd711ec23647e58b4213942368aaf0c691f6e34b853d07bd1f4e1db85948f8712841a647a38f4600d43f2479f88f2) (ReplayFast.packedGroup 6 0x6440c9836d06b60204119825d1029035e0c9819703221e4c22781950f9e13042b185750f5a1b6405983af01020e3c20c843f1041032e0c881950326038404381270f9e065c3c9803304d60b1c22888d90ea61d543d686c1016600840e640a981c2021c06483690ae218642bd80a90b1e032c0cb819103261f443ca881b10be2154137845111b200d43a987ad010602ca065c3690ae2021c30c857b01c2065c0c88193032a049c3c987cf10522074137845111b2130401a87530f5a1b640598023075d03260c8819313be049c41540a98ae20da40c980a90c362182054c08701c215c41b481910326049c30d882a810f03842b88369032e064c043885d0f360324135826f106a1a8c054861b0c4502a604380c901c2064c42e81970f3609bc35180a90e121134134883b0b5621b4286844b069e0d440c88827032a1f540c384c30196044c07e817110a21cb43c084810512212a065c08701921c242268193032e1e6c134883b01c2217413786a30b5621b4286834b0d2a478406b8640815705b40ba80db022502a60c981970f3609ac41a8265108609a441d81950faa0da42ba836d006a02ac05488670b1a07940f185ed0446094c53e40c98326065c043879b0322209c0418193010e06543ea81970f3600ac2b883690196064c0cb80870f3603240c88827032a1f542b88563096203fc255887481af158c1ad819103260384226808710ba188432b812c8197185c31140c98326021c42e8191104e0c8c0ca87d5032e1e6c0708571030e155c2aa844b08a2111c2c186a310de16ac2d3844d107a032432087830da60b1c15f82cb106a2144311858b2211032607085630322064c1ad8621015f04b42e48658810f03840cb8191010e1f7c09087a10196035c064834505ce27e431184c301da11344eb80f90efa1dfc526871d029e0454089814d003e02ba0a7c0e1010e04840c881970f421f7c06580d701920d1417380ed13ae113407c8781147622ec3bf898f0642226c18f88a30066223c4a7857b0b1a236435140ed81c2021c3ef81210196035c06489f90c46130c0c88193064a04b4190889b063e228c17181970f420bf42b181870aea03b43518451029e16042d688bd00aa143c0a987530f5a1c3439680b107d2105404083cb117e173c21e4153832e06443d084510ac60d6c08887c6829f1144029820b0d9e1b2c3d6874b016a1784019857b129e223a076c56306b6022206bc1970322038404381210f42064c331865f0d4623342d385a9117a01fc02a8a2e8197065c0c880e1010e04843d0856306b60994137889b0d4602240cb819101c2021c09087a104de1a8c0c982690b0216ac45e80550b52275c22682fd0fbe0da41b181b501f22a6c3c082230b3203b44b580c5055e2272064c0e1010e1f7c06484c31466188a064c19101c2021c09087df01920afc16588a3142e188a064c1970322038404381210f420bf43ef8571030e064c2ba81890da61b741a986cd0e16263c3c19175147622ec06586930192035c37289d70a1e142c2c188c50b4e0dfc35183c90af60dda06bc0e1010e04840c8888f1176065c3d082fd0aea0db42a7814f0bba1a8c2c685ed01ae113432081b50b92172c25f88be81af065c0c880e1010e04843d082fd0fbe064c2d485a70b0222f4029820d01ae180c1f5414f8102064407080870242158c0c9857506b616e420d88bf087e0e5c46385310cb204b2064c187010e0bf436e80cb0da61e0c0c4898f0e3a065c0c880e102421e842b1819306b60324058854f00a601542c085830b5a16ac22686a30c821f1c0da81118b721962065c1970322038404381210f420bf40c9844b08a2160c35185a70b5611342c0805302b103260c486e50e3a054c0584087832a1fcc0ad86230cc2065c3d78191115e03840c383630ad6021c4d880cb0191021e0c888af01c2158c0c9835b010e0cb4194812d126602262e58658810f06543f9815b0c46130c33081110112053c0cb87af030e064c2ba836d02ee15ec2f681830da6021c3c1891f00a62a5403f85a7089a14443214183832a1fcc0ad862309861984044814f032e1ebc0c888af01c2061c0c9826904ca247c49981510b56172c226899f025a1444321844b0a72060a0bbc6610e46184c4da876b0b521b4c134891e82b70444044814f032e1ebc0ca87f30ae20da40c38327146e18642bd83771362186c478803314e904460ca87f30596188c16388f1069e15c41b483630ad6186c4d8864705b21132044c3630ad60224064c647136902260cb87af0112247c0298269032a1fcc0c888af01c21444088862309860b2c06480c50dce05bc24640c98222188c2f789a70be2259c0ca87f3059603240cb87af0112247c0298269029e03842b8836906c615ac157849503320dfc106899514761b3a088c1970f5e022448f826905b226c432f814f032a1fcc070857106d2061c30c83270c3616244788995058e28ec1a940c9832e1ebc044891f04d20b644d88053032a1fcc2b883690326267c03f80c90c46186c3f188f08193065c3d7844b0112247c0298269029e06543f98191115e03842b8836906c615ac2f885ef09860b2c4b389a701920314157849503320dd48c840c98a22197c37381770e7502260a781970f5e06543f98191115e03842b8836906c60544226865f0a22021c1a7826b04de))) (q (q (ReplayFast.packedGroup 6 0xc8440a80cb01921b441718347032e1e4c2b1818706b6022c392898f0166207c06b80b50b01035e02b820a8167022c0c881930b4e16b40598828819706440c983630ad6140c323882c8167064c0cb81910f260db41ad80cb0bba20442dc81b90c7a095a057c19103260384055812d0152021c0418125032a049c3e784c3032e1e4c330856306b602bc3aa80b30b020bec13480c90aaa140c280882d103e169c41481110bb903263c18191030e064c2ac8641011620b2059c193032e06443c98187016615642258451103e16ac41440b38322064c06440af815203840438083024a06440ca8193024e1f3c16581970f2619840c380b30b0202bc064c5030a0220b42d6881e815f03840c98191010e020c09381870152198409281970f2606543e782cb01661604055812d0986158c1ad80af105a02d62d480ff105102ce17d82690da502be05480e1010e020c0928191032a064c09387cf0596130c0cb87930cc2061c17f86410da61e0413782690e5a20a42c0844b0b56207a055c0a901c2021c0418125032206540c981270f9e0b2c26181970f2619840c3862d0a560c94055882d0a060bfc32087810f061cb4369844b08a209a440f88290b561602055c083064a021c295862d015203840928191032a064c09387cf0596065c3c986610ae2061c2ba80ab0a0213fc40f88230b4e16b4414858104de0bec1bb86d30af615f43c5881d031e19341bf85bb0bf60efc4108397104902ae070808701060494093808b064a14ac31680a9032206540c987cf098619840c386e10f0a19342fd88250ae2158c255408b8326065c0c887930896114440f85a71051020e04380e10116048c3e880b501c2021c055808b0246064c280885709fe216c0cb8795015e217c05487d1010602ca05ac193032e00ac3ca40b3832e064c3ca845104de0b2c26185710ad602cc34287ad149a1d4c08a88d9018a15f424a837f10a902ae0cb8193010e038404581230f2a02bc42f845104de14b405487d10596130c33081870ab219ec01580ab016502be0cb8193010e038404581230f2a14b405487d10596130c33085630322061c1ad80ed015e20c406485590e4a1cb433d869b0e161e0406d883704d202d442b85a701ae0fd441e861f0dca04b419486590b9620fa06dc0ed032e064c3ca87d10596130c1b4836306da16a41fa8481108e068415780c5022a00d40f2858d10a902d60cb81930f2a15c42ba826900ae02d41f5803506ea21542c683c881af03b40c985ab0b4e20f432083f48193021c070808b0246064c0578831032e1e5405487d1059619840c8844b088e113c42b885910aa16ac2c6883701b609a4096832d02420322057c0e1010e048c076819703261e5429680a90fa20b2c26186610ac606440c3835b01ae112c223885710b2169c1fa81130c3e02ba089c1230326065c3ca81870fa214b407680d70896215c2d383f50b5620f4019826b019219040b7877d149a044a076c1930a0614041fa85a710ad035e019826b0156156433d80b28193065c0c98795030e155422588570b56169c41e83f50da61e0c320408b8152038404387d10596130c2b881970322064c2b5879d10361414045888900660324096814f0242112c22888a7116216ac2c0830500a62a6c25e85090802214c45540c98322022c44480a9010e03842b1835b01921f6432c40c98fa206440cb879d006609ac0c9881b0a0a0b2c2618661030e0d8c2b584dd0f06156427180c8819715fc46c408b8322065c3ce80e1032615d41b6808b13c209a41328581112a16ac453844b029e035c2e585ec8117021c0c88193103614140cb879d015203843e882cb098619840c3808b025a14ac06588a501da04840a7844b08a2111c45388b1115216ac2d387450b020fd444a83050c820cac5da414f81c2021c0c88193025a0484295881b0a0a02a43e884c30cc2061c1b1856b0e5a1e04064412186c615ac323862881db06440cb879d030e15ec2c680ec819700d422784dd0ab1022e04381910326206c28281970f3a02a407087d10596130c33081870196022c2bd80d701db0b2445840d78ac60d6c06b408b8322064c40d81970f3a15c40c3857506da048445885ed01b616e43ec85cb11521b842ac88950e1e19ec34d808b083a28141c780ec8243158c0c3835b01ff044439f40cb8322038404387d10152158c1ad855109c214a429388a9115a032c06d88b10cb206440c9881b032e1e7416585710aea16e40b987c70ea628ec076c3c71149036e2ba836d0b9217b2065c1910aa2158c1ad857b0196178445880d78bc61962065c19109c6064c40d850506c615ac3a591e1019303e432383f48153038404380a9024a06440918a33116502a604380e10ae20da40cb81930192186405480cb0fa21e5406d80d708a2113c42f858910a9035e0cb81930f2a20c4019826b01ae02ca06dc19703261e5441880330322206c0b68a4a81af065c0c98795106200cc13582c70322206c29683690ae218642bd81870ad61a143d6867b149a1be43a985e110be162442a8a2d09820ec42ac811506ea13fc062849510b5032e1b48571010e18642bd80e1032e06440c98363032a049c3c987cf10220b1c1358033019620a42c485e3103a29c453a84c1089e035c35f81cf039a066406d80b30d0a293408a80c5053e0abc40b40db835e) (ReplayFast.packedGroup 6 0x1e560608e528f2703040618e648f2310ac3aa4789844e0b7c09e478588de135c1ed478381823a4a3bfc0c31db51df60618ec88ef300846e2476b818239223b3c0c1018639aa3b1c0c1018639623b0c0c31f51084e10981ac8eab10641ce475388f215ca3a5c4eb079d1cfe0df828703551cee00c8c848e5b00646744729957607540d5891d03511c9622d89348e47006463c471d9276016a387c00515e207dc75f470b886a094c2ea451b800a049c28d420d80420832384c0251e61032e14981510422032a37cc01f1c691b9e0128eee8dbf030c76646dd8182030c71e46d9803631aa369c0c31da91b460618ece8d9f005c63446cd802e31aa365c5a515451b2623d89cf080e1932360c49712b51afe00b8c708d4f11bc8aa83788be311ec2f8461b803230da199c61b06651a9600c8ce489a30f9c26846a38b3a1a6234dc47f1d111a5600c8c2e82ff06440bf824302651a4e11890f88d0b10942bc467b803e3772330c4e70b3a1982331c59d082e4462330c6410e322a7c88c464d89ce190e1e8917d0fd519062ce85788c7b13a48a64629803e10d46fe4623800a0b8a310c0c11ce1187e06180c11cb914a600c8c4e812f1aa421a8253112224e429480968c37044c1268435026a250230cc7190ec1184e00c8c388c07006464a4601804236ca171c11105c517ee2168111121917c638d86f1083517be23d841c860311ec18085ba8697007c1a5418f86fa063c2364301873e0c0208ac0050d52094c4488435022a028a2f0cde916be1782199c005086a044c354824d01460ccc4cc45e1885a2432171c8df085a0b8a2eec47d08d9173e06080c31cbd172e0138f168b931c2c39245bb88f603aa036c06d046916b6273857922321c642d5c3930e8116a6012903486d711e41b544d189a2034a2d3c0271ded16660138f068b1f009c69e458b81863b422c4c54b0301160e0e389a08a4711ec23c8522861f009c69b416582ca0c3c2c0c31903fd155e23d85568aff11ec23c8d2a8afb0ac4377457b804636e22b7c0271d91099613287ea8aaf11e47474555804e3b422a8c01d1941144600e85108a9f122c079453f803e3c6229cc0271e0514c60138c648a5b030c765452b804e0074632452984fe1432291c0c11c9d059e0b383de8a37091440689168a23009c638450f804e3182286c1bd03820b3c0f2450b838e0f32193c479064d142600c8c328a0b00746134503804e3c22280c949079913fe7718019192513ee66b80191e4513e61d287dc89c7009c77244e188fa334226ec027003a31a2268c92306f9132679284c380323362260c01918a112fe00e84bd804e31aa249c0271e89124623f91e4891b006467044819e5e0064671446589d2166c8a6445188f211ec753444f803a310a226c33d0301112e15c81c082cf0f8c2ff40798052370a03ac07500f2148c0b344398d6e109636b91250ece0de220ec6d70e32106e524837a88330f841ee853b0a2a13d21a3c01d068d10560138dbe87eb474c06b426f84de389c2d18dfc87d7064c0cb8074877f168c399423f847e06ea1d8c4e70e820e4c1e8407d8e5201f21d7c59f0d310dfe6e68377803230f21b7c2510381082e1978372839b07341054367865e0d221a9c6b9044e252c0ce43518ace250c49a434f9b760d2e00c8c2a86930cc40e04347804e309a1a2c33d03090d0e21285e50ba90cd60ca819301dd09d613a80ba865b006452043299c2e009c6e343278ef20dea192c4e7079d0c8e0128c26863f00946d5430980520952182c2e921f50c06164839a84bb09c412e426589ae099217fc5130a360f7a17ec5a507a10bee31c85b685cf10ac1ce42bf8af21b5c16482be85c723f41f042d9873e03aa165c0251b7d0b2624b875c858f00946e642bf9bea0dea146c4930aca1242141c9fb079d09be2d085a51c1109b61d180ea84d313942d0914c84cb458c1ef4255804a370a106c0251b8d07de2158399073a0f740fb83e0841736bc23f8e2a83c310ac33e41df880e19f20e7c55d09e903de07784d101ed073623c847b1b6506d68a691e5031f135c1f183de80c3166c0304189865e25520c3c5a30d91057e01e815e8307198413640e38082038a03dc03f00f504ce09981c082ef24441ee40b188a602c2057c26f015d05d61f987da82e7030c300417184f60dba0b7c8130381056e11b898682b307841b381de82a7008c4a6415180060a32083c047020d053e43d8890824f01143dc4125808a1e42091c2470bb1048617a843881f3144407c411586722662089c0451319044602386de81ff0d0442040cd80920332076c4c914290386232828281b70cd429f40d787560dea065c1bf0382074c0e88914819306a400081fe816b01341ef40b38bc6164a058c455071102be22880b10f7a1f1a055c4fb0ab613e2054c5170c8d022e138825481130c4432340878016088c0d440838ac606440c9835b01c2021c0418125024e02ac096808b0112153c2a885291042054441682ff0c821dfc4c786590326065c0c887930b7217243e3882881170d8c2b5864713cd02260c8819301c202ac09680a9010e020c0928195024e1f3c26181970f2619842b1818706b602bc1a18321102a032c045882d0c821e043968451011220a2045c0a90cc203840438083024a049c0c8819503261f3c26180af068602ac096831f1032)) (q (ReplayFast.packedGroup 6 0x16a682289471ee9146e800859b1ff905fe43785a11f7d04b63118005018604b40bf851b0f221d5414a840703fe080410182270be21ae42fd85a9237a178400f8e371c7205e471845e19ea63d540bc8f4c8b5317ec2d4801f0bc237ac0bc8dec8b533bb477781791dd1146e311812d02fe030c002829503fe080c37c86c90be21ae423d801f0a3616a48de8e230d9638e22d4cded0d96379228dc623025a05fc0618005052a07fc10186f90d9217c435c83330a360c043b091bd0b5219842d090ec8ec304b431180c302fe0a5437c8333060200140ff820311361b262f886b90ec246f47aa86c91e6d1d8677786c91dc91be62f8800503fe080c35c847b0df246f47b486cb1ebd1be67d586cb1f8505fe3118151842a05420b2c0c1159e217a096c6230df21d8441487630c46030c05587610df2001414a820101821d1c0b282930ece1bbc0bf82430caa04b400f8db51b6e192c6d847678ec61d8437c80c1003e36b43b38db28ec7188c1998005052a080412486550a36030c05587610df203043a381650ec611e44e78099025a1d9c75a8eb70c963ac23b3c859004a214a3b1ceb31d8218a475e47618c46001414a8201044e030c06087db0ece399c23c89cf0d96101c2e781790f221e4a37cc623000a0a5410082270186202c3ca8523139e1be4203876b02f21e443f946c98b421b22387c59b106d1be63ca85230d95190e10b82ef03fd18a62ce88a88c47188c37c86290e1e1e6c321801f0ec210b470488b31c051d8643d83008e1f18a438786230182190c74687830b3613a41818e908c531be431180c30c8600143c8881f0c521e6a387c6f90c46030c3b18f7d102a3e0c4598f888df3188c37c87610e1e1b24413c59d0b4242023b0c6f90796190c387879b0d9210d443c470f8c46030432187830b42209a37cc6230ec611ec0618f890d97168441e46238c861b2c46c86230f360c042cf85a30df210b487146238182188c2cf85a30e1e1fd2311c7610186030414a88770c46007c6da81cd0ae521de1ba828d015621da415c16d12c11d86061882b003e0c042cf87610c46376a415c0c301821e4c2cf882a91b3169455185a5018603043218301105723c473446cb818603043218375000a1e44055882b0d960a5414688770f36007c21a826f060121de7598eb708f22362365c00501861e44365882b90ee173c3cd8435105521de06180c10b4a21dc23d879b107a10d43d848779cd621dc73348f18ea6399a03ec7b307f2088c03e895e91cf1514329471b89ce1c6c3838972900f10d435482530732131c1a183c88c87190c403884790a23c34410c59b1e25201e321884706022084403876a830f192c0c348078fe6167c2918806908f190c47383cb108e0c02473c7f30cc21b72321c375000a030406182950f2202ac291828d0c861b447838f3b11b313a4473464381820dd41468523000a030c3c880ab052a23c447988d90c8523ce2d285a11e2523c641086dd0f2a139c473c2e9134d2366203879a8c871934321877e91af178c2ca48cd8b421a62465c0211bfd23261fc85b4918f006467b48c58b4214ca45fc4e70b3a453245dc019188122de00f8dec916b166c47c48b38b360c023ecc59b0fb11c2e2f1870a8d4f135c1f186a691632a248a848ab88f622ac1ee48af88f610b446f88ab87c20f8c26b88aa915b318c00b8dbe8d2b007c34a48aba2ae1faa454c4e70605186627287c50c3211ba453c0191979229600c8cc291470064645489f83aa06a244ec01919e5226e00c8c9f0b3632623e7c7cf0b3633121d4c2150751225600c8cf88807088c201488f911241dc2cd90709113168c2cf90e8910b220c83185a120ed220e2d185a521b51be62d1859f0df121ee836859b20cd21e600f826e90ef11e441e48759a9a16846ab480d901a166c2d08eb0901b3adc2ce880c90df16742cd8fac90db13b41ef483d89ca20f44e74561a24a158220dc4790835219e23f90d6894b23cc252453389ca14cc0564861804236da42fc003000a0854473485990b20e7c4b7485d8b4213948b3432789d20c9a42dc5a10c871394321485988f224f41b5485798be005c6dd485589ce40da429ce810b4239ea428c59f0b463d42426c5a31e75212e42585a10b363cd2425cf3b0b3a3d42423c8471e1a167478348478b3e169479a48438eb206b2420c01718e920fe272883d880e280241dc0c31d8d20de23d8806906b11ec2b94831804a3c22416c01f1e751d3e1498295037e1d3c0a2410d821a07e2415c01f0186375a414c0c1000a047c3c88623052a1d541008407044e007c6d88db702f236d2413ce910aae15ca412c4e910470ba447f48218182390a40fc0c11d0d207627482e912b60424095481b885a0e723aac0050ea920660798ace902f00940108dce902b00143c84813803230fa408cdf7003e3c02407c0251e0d20367df80bf1d7d1a9e1cc839d073e125c3534097886a24e404b870b0b1a0e62405c0c11ca1201e00281b48fef030472047f581823ac23f9c0c11c991f8e0618ed88fbf030c7ba47dd8182030c72b47db8186030473447d9a2721d7c3e247d59bd6007c77647d18032007c61647cf9e1a006465f47cd84220ab23e3c01718c11ef62b3855f08b613d41ed47b9803233b23d8c01f1bc11eb600c8a648f43006465c479d848e04ca3cdc47b139d) (q (ReplayFast.packedGroup 6 0x80218ac45f0b650b3618a815684170b34105481d8bce1d623e4c23d130d034e23e87c901a505a607780f50a3e05a2199c0450666001a40accef00323cea3aac01b19dd092e1258754901b203440a84e709d2427240ad0a709d64252406cf991f1e13947c647ff8ffe174a405c80b1ed23d842728f5e9017463c27584e91ff51fde4bf849f1fed1fd64ea843e8fe70134178824304011f3600981aa8f7b1ef481f8f7309d640c23dec7bd09d213947b847bd90aa3dda380c04d03f901ce38086e900e516060248581027d073e28981cf091d1e6e3ca901b204211f473b47958f2a2bfc73e479588fe11ec81d46db964e12b22c4c21103fd0be604d8589013d0b0e17c82c30db51e2e17a804903f11b5636a878a84ef0cdc13b83728f27043c06847918bc61e362d985af0f070c6c0b544c58a26131429d85768f030f9c1e7463189ca1684318477d9bde007c77843258e8245f4192476b8a8610f23b3c55120211d8e1c58389098a221a119d04f0466403a34dc4790d351876005861c8cbf11543de4119800604620bfc3cb02fd12de32f84b681cf168c0734761801e1f32254c5a30951190e02486428eab08ec1b9474f87ce3642387c01b19ad1c3600c86f9989a003c64946df842a0512099c461098e0f02093c245024e011409940d5807e035236ed1810aca05a2369c01919651b2602281fe8c9b013410a81ff0b6616c41fb808885c7011c171463f802e31fa2c8c5e30b2101f6001800500f9050e2cf81428c7b167424c414f824e053a312c3a30c47127449f46218c7218820c7c479031d188610185b48317030c7d240cf8316033a0c6c47b0721033e0c680ce8c3f11ec134461d835606b40e9821a8c13007464f446b893a11aa2f0c4d70f65173e71a859d1c4d17260128f2e8b530074631457d893a0d32291cf050a33006465b437b99be0064795416589d2459a096c3e7223d01e61bd8079025a059203cc519004e0dec03c80c11c861e542d184e90a46453228cc37b00f203040968eab1c8e3a142d1873722721a7438b881c86f71464013851906f611ec03c877d0efe168c1c8451986f6030c09684659d9a006463f437b80f20dec232847b004e14647838f3b0b4618f228cc8f30b5911961bd80790a32009c23d846510a20e46399875d222a0e42232cf1308ca3c3228cc005115620dc21980270a32168c0118dd08a33008c6df437b88f601e4096837b01b6453427ec4fd2176169483044fd8b46168482b437b825a01e41bd88370937126c866859f20c1126e2d1859b20b50dee00288ab086601e4096883701f2007c6fd85a31c3903e678285a31e5d036e27484e7217501e603c812d06f6036c07c849b09fa03040138ea889fb01e41bd80db01f2126c061812d07d2009c23d812d219622fc85c449b825a3cb44058f390fc6212c7a7840f0c9903e606d80c1025a03e431f43e9804e3e9207cc0db00f20dec07c8027025a1b2441b40f981b601e41bd8f570e1e3d3a06dc0db00f20dec09680c3018203e424d85cf1cd6187c40683e90f25126e24d84a1018213f475b86291d7d13f64ad87390b42166c3fa449b8182391c3b5884b0fe6126624e840f12ad03e606180db00f20dec096847b01f212640138f9b02fe15ca24cc6d110961dfc36f86d307d3103c20840f988f6036c03c837b01f21274013884b0eb90dee14986ee81f311ec096837b01f10e8627490ba86f712843ae801f06f62f6470e90bb029e18a4866437b8b42166c5e28e15029e42d207cc47b025a178206dc12d01b603e40b2c6dd004e187a07cc0db00f203e40b28027025a0304228416580f2036c07c84a1004e11ac388913700f204b40608ae310be1d3c31040f9818204b4723849d0f2a256c3889137018205943a78e3e81b7030c09680f901b61b7c00e8c5c81b70014455840708f60f2c09684ad01860dec24e891b08d60f8c3898717016a1bcc29e865d09ea0e8427e82ff0a2e146406d437b81f20014455847b079604b425680c31e5e2c1c58189470e2244541be837b07c6112405a853d09ea13f417f85170a32251c38b80db07d2126c24c85c887d3251c38a869d0e2e13a489c83e9029a4544312887281b727f44389139029a036a07cc005115611ec03c812d095a030c250891b08d60f8c3898717016a1d6c29e802709ea13f417f85170a3227f443880f91f4e44e42cd861d1f4215f430440f988f604b4256891b08d61c4488a837b08920f8c05a83cb029a20dc06dc3e90e1a1e0407c861d0c4a27fc06d89a480f301e431185a88c7f3aa4013880a8c47030409680250052391a2d4c079025a030473c80270fed01e603c85a908f604b401280290bc33cbc1348f228b5304b42f0807908f604b431184a108d61c5c01385a88c473c041348ef68b5340bc81385a1227101e614a85a900f2205c089862280f316a40028293115604b425680c30c4610cc21786f9025a008403c45a9818616a41f180b5000a22ac29e84f50a2e0a54100863f0b9a188a37cc47b056e128448d898307c60bfc330c4f50169188e3118661106d1b26865859b21a5198609680250cc200a479746618b3600a4794462388f604b406185a907c602d426b87eb0e2e17843118efb0f1a3c02311c4a1004e1d742f8d02b0b3640ba2f0ceff004e40b22d4c47b12360df437687170b52128476389471e01) (ReplayFast.packedGroup 6 0x1fa42d0805480c701c4031407789ca1e5a038c02b032e064401280190fd2049452b40638aea15ac01f88770809016601f85710ac6065c0c881930aea15ac202805902be000c8cd405983ba022a029c1970326000c09d919b0e8e022a01fc02b0ac6065c0c881930ad610ec03b8053023e021406384f70106016403f803f03e6026c19640598056065c0c8806280a701dc21d83350322064c02c8053019a030c0258a8d028201c426b81e1095d014e029805980ee10ec01580c7019a0162063c197032622cc5464077810a134443c82af0056065c0c88077024a031c0128b24818f02142688879055e01dc0cb8191024a03ec06385630ad613dc0158195004a2e4c5bd87bd0b420c9408187fa818f0abc04284d110f201dc0cb8191024a031c01540fb80560f9c0634077805601dc1f3877680ef00ac3bb85630ad613dc0158191032a01dc4548aa509d622f407d87fa80ef01dc01544d1810a10ec0668611107d021621d8335005606440c98053019a030c025814109ae12bc24a8084895f2ec45d0802b174e1f0c5d640538ac60d8c2b5835b03de13d40294495808e24b2157c2af08770fac0f3808b06c615ac21d4467841219bc4d043eb87d61fa221dc6470b690fae08883718056009c46c8a60866b0b7c0f742af972e0abc491802a855f06440158197024a0cb20f7c0830ac606440c9856b09ea13c40618886818f00945ba4063804a2a2c0928062814316841b84085803e2ab203bc01f1595018e00f8a7c80b30064527405593b207c2029c0b505ed00ae58c802b00a62a0402c8055007e08641f5405580a62a04015805900aa00ec3a6405986d20d8c004898480ab065c0c9807707d6119c5804053832e064449e8aa100a6049402c405380aa2c2c029893d154200ac14c8afd00c61ed457a40638b4a065c0c88209033e1adc35a9125221607bc12b82df044e020c35680a080ab24f402a8aa080a724f4550805300ab04442574053959e00ac02882990ae2065c0c985750ad62c2c02a8b01092a101423f83e709a21eec4358af300a60334045892080ab2c2c02a8af300c613ac58f406380aa2bcc567802b0532034c5874059923a2be202ac36900560d8c1578013127a2504550402b8e9a016402a802b16020214587807922b2135c087405980562c04042806300aa0df437886910dd619fc2a78acf15e6053402c8a4a80ab00ac580808500c6153c56785710ad61254063819307c60f9c02a80571616212441c8047053e0f7c1ee8af509ae10cc10a8b1515fa167c2f98b0e810b00ac5808193032a11c423f881880c700ac580819703262a042a7803b159e10ec57a829f066a0444582806316020214525443b801601da19ac02b0a9e2b3c2b8856b092a2c0423f80c70076065c0c981950fda23e4045807700fe002c1f18af5149600cc8f8402b961e24f401540c7832e064c0ca87ab0f32031c3c7402b8ad60cd42b8848f159e11f45508a4b00562bcc066843b0c2100ae525802b0877044421d402b823e158c0cb856b032a2c2c27984e70f8200ac4014941818646fa233c46701150cd600880c1066924f600b8a4a8a9f15c40c9856b032a153a491c02516d92476012801b149523e60cb819111f2049448e801915f1247600d88f99496065c0c8812511f1246e89b83cc922b11ec49f48bf88f61d72087c1910326043a0e4c1c9117e2e020e4c1c503922d6a488c20913b902162b88575071e021203bc1970326018e1f5806300ed02161e0808491e3082489848b3811601fa44dc3f30711221e025813e8117022c308c5630322064c2b5887909e2030c087c0430281022e04582030ae2158c2ba856b021e12ac1ce8407087a221c04182df1166070404485cd0b5e0f8c44d8611107d221e2b1856b09e11dde00f8ab8821f043c257ca4b08770074582410f910e1ed42b88563095e15d421d802714c22ad45ea8ae31796043c250877691b30064582489b9572005c532483f955a005c52c474d91e2292a12bc5a503d9022e045825716e2009c57c4257811600a40128b04811721e444387b50186022c44d80430e9a2ae454e8acb04de2af441f8ac48117095c443835b0102022c0108b7516d22e1c2d2835b0f6a0d8c1b6836915aa158c32b8b9316f62e342ec883f88fa20fa459c5630ad613c414880829137158c0c881930ad613c40a0425784ae2364021887986b60d8c2b1856b09e621e212bc89b06da0d6c2dc8257032e064404d88b28e9b15c42b1874c91fb167c4ed488786da0d8c443822490ef158c2b584f710ed23e60128a5691e3005c550432d803e0cb246cc89b116507762ba856b03b922fe0e581c9169d22ce550802515511fa63f488a9802e007c525403980721e3a44dc0170042295a43cc2f7010521de04185710ac606441b1857506b621e2038cb9b004e2bf2031c06300e2226c1fc887691370dd42ba856b0796101410c83cb110f15c42b1819106c615d42b5835b09e2020c43cc29502be0bda43bc00700f22f72439c487091215da438c27903c521be0e981be90bf074c15187cc90b3150c2554855837e09cc0e0411b83aa046a292c525063a191a429c27f017920f61ab8355055d0c5e18b8646906f114c290c4050a4216c21d0c8371f360e848584837906e43142758f9c906f139c2728fa688bb117420248298632089240fc337065e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36f400d8c268f8f008400f87c68ef300943bc47fb879a25244f546138c263722168c2db05a11fe600c8c8886af0d5c0f247f58032393a3f7cef1003232823f6c7231d8d1fa60128f028fcf168c2d2909c8faf005c63247d3803e3c523e0ccc700323c523dbc019199d1ed67908303215d140628085dc8f5b009478b47ab853e050a3bac01918610d6e3ba835a8f3b090c0414799803e37c2378c019196908ce00f8e0c845708ac3788df0845708cc1158231203d0f561ce839f07a91d9619c81808657344c1048de6846b0cac11a433583320cd235ac5a1119d00fe2af803e8bef1d943a8418988fa062228ac3570bed10462d0841085ab0b5435a41b1836214523cbc0c32395015600980548b1308dc3ff456b85d61622081c2cf0205145628a856a8113145c044478f846e083a3bbc3af0ce223f23b1c92f03791d360a880068c2f000c0e444a380060014051809d0c2e128c87a42498492080230bc0050c2e43fa394c1e502b20b3c0e045458a8615142ec45d18a8615142e8471d80523a9a383c20902391bc6707822d1bf11b8e23d80dc87d30fa476c46e1804e3bb236ac02919b5128e22f8388861b0c34251902d093e40f2251c4a1094640a2252c4a50dc11ade0138e788d6b09e48d044058aca15b420246ad84fa17b234dc3f3235a226a04ac3f30d2e05d404a460f808e057a20dc6d70e32106a2fcc4e91162251a13bc0e705d209da0cbc5f90c42062204ad20b012a11540cb41898c1e46f203ec5fb009a107c4c881750d2e01c42a6851303110106020800b00fa001a337d10b01cd19964e88ef480b3093402281fd00b2027a32cc05910a6118c1c441c9876e072232bc62d0b8d113604e844d013d194689a911500ba0df40a588968c6f18dc7278f1d08f63d0231bc6371c9611fc78c463788fa11e472241b18aba15940d8429d87b20f7402584f4807300a46474037853a1b92019c03300721eda019c03700661fe219ac637066a32b231bc1c5038e33ea145c0251b810a0e145828320e51896009817287db0fb4042461d8746245220fc41f13c90c2e185836710aa187202fc05f132517e623e829f0bf1187649d80828c2f1154231809c8c2330bc00f8c6283eb108c1ee41c987360e640fa81c88bfb0e6c42c83988a97152c04c834483c316840f0451f83861f32245c2f7052d11661cf84792235024e22c8092875b147c245436d88f218920b1c16301ed0c560df81ab06da06f205dc3ad062a02ea2fbc3590576078a2c0c01f1e2d15ee013857a8aef04442bac2b910dd016e151805a8ae3011c2fe453d873a25b429e8513128a02120c8c30b032115ae29e84530109134e26986168393150c0e445638e2a1c0c50c44f3938e278c1db82758a8613ca049c09304e902c63d9867d0a7a0fe4006889b01620e3426691a901090f1630683c48a9f082412b454d885603ea27bc3f31e3113ce00883890716114c0cb410b87320e6c229810a89a3026c1b180a2898b13141d18ae4898b265c7cf44af8baa0cfc2e843d5892e0f52253c3a30756336221dc05f0bed0fae8bf8e0c87a30a041678082846b194436a8234879f0d541b0825a867f0cfc32b43b58b5e25a42d942dda2921f4c16e89bd138d0cbe1e3838682070cbc08143118622020a1b9c2810b1a224a02cc45f00b10d260d681ab052e0d240814371802606f40df87cd06db06a419b802a86d301240b742118bc61742045c6971322022c44d40fd81fa08440ad87f310be020a1b1c45910a50d6e31b81f10c92089c2ec43418ce20eba19ad04103963f3a196cf151e4e0eac633430d9dea3bfc24e8ef885df009c78842af8b4a459a145c69b209611f474142838aae414213bc6c70d4204a2125c0251c9d087e0128ede843714f41ce419f8412067a105c54d0682053c32c41f785de1602039c59b082e01cc1e841f588a607ce1dd838883df0d7c16a816883c3139488c41dd805200846fd402b80561c720edc02b049507260158762832f00ac4394195805609da0c9c02b09890646015820a831300ac3fa417780561872065c02b019505ce015872882df00ac3ce40d5805603520afc02b03ed038e01580e282ab00ac0b9413b8056086a09cc02b03110446015821e821f00ac3f7410b805604e2082c02b03e9040e015830c81fb00ac47540fb80562432078c02b02dd0336015817680b700ac02d40c780560552045c02b0cc902160158576810700ac1b9407f88f20a0a038c02b07e60e341c38001076e0ed41d9817503ee26442bb85170b5e16d413e889280d71684272825e80c7011c431405980d609ea02ac21d050206a201fc04302fa43fa015c371007e158c2b584f10056030c08787e8807b0fcc34b8001071100ae1b8802b007a004c0f7805505160a5489e402b807a15c42b1836906da12ac03f81db00c601c402c802a80ff158c2b884ab007a0da41b689c703ca06fc14881ee80c7158c2b884ab007a0da41b6835b057a076c0318071938e07245368a53038e295a031c02b03220654253405980b2042c08287d680b300ac0c881950fce03f4446405586c60d6c17b81ee80a703c4371403d87d600f201fc1110fd100f601587ad00e2018c02c84d7007e0f8c01e83cf0f0e16845d8403d80c615ac2ba803f080a00f402c805300e206440c9813f05be1c1c338802b032e064400c8a7914b2) (ReplayFast.packedGroup 6 0xf2625080de8727035c2a6860f0e523dfc3d8839307921a6435c8c831cc23ebc33ac1cb07990f2630783b713c6101c1e48675070d0f261db89450bf90e4e279827519063ebc1cf84ba86f332247da80170396377439e88ee81af247406b860f06f23f1430784e50b4215e488c87190726037a1bcc88d11d50b0611e89f281af1a4c232891d0c1e035c4628f9881af1bb448e81830c1e035c09382c11f8a377c7e085a109ca198c03f8fbd07ce1a246aa42c1824e183c160845907910b0603c860f1f723f0c23c82c102fe1a2443a83e706623b6a160c05f23ca0a7c1f382c081af035c1bc87290af21b5c38c8839073e02443d848dd882e078206bc72900f2201c06b84e511ba3e1c7de88330d461c6445887eb1aaa19ec73448dd810223747d98f83190e01e40e583ab0e7a03ac6a8847b2226002473248dd89ca01e434183030d6a1c641f387eb11b9035e39480791f123efc7dc86410d461b5c4588c8d124211ec06b493d89ca0c0a490cd570cf639aa376c91d030624f409386ed1242183c0bf83c908f215e407585730e320e7c41c8eda927b183c48e872910be1ec63fc8ed68d2724747ad860f1ed2202c3d846578b421a6433887350dd208c43498663082e195a497c0271f4524b63e8850c92473e2c0138eca858339ac1608d56833b0ebc88686b905be067414c82969243377c00f8ed8923b320c00c8ed0921f228c76c46ed8dda1bba382c5a10e0a0bf2486c2b10fb1241e8a684710b21116623c84e50b4223b438884590ac523f620781e091f3100490548efa23a354a475c0271db5237671e8d2f0cf636e23d8c7b11ec9236620381e08c7f18fc6ea4591a25e0e32243c6b5135a09a21c5c0110716164446b84871415233e013858a915b103c20841c5838a1cf244cc1e1080e2a4406f488d8b421fb241cc839073510961f384249073125c06f47ed893a02b23d8c5a122cd18b62078259845a168488691190c5a09622aac5551f391aee1f391e48c0b080c0fd45c387ce12420c1c7b10fd9047639a875b0dd21aec325822d023a18142e1910d030606da3d8c01b004a31722b7c56f1ef51ca62d085a51f11060e10382e503051c8601d83648ddb091c31346eb848e1b0c0de85890e51189e313833b0cd1042e08591028d9311e406e46b7837a06fc11382b102f225c43ec467b8012444a1e1c1c3037a06fc11382b1078519ae1af80f68c470e9431144f9a3a613e2099c1d50b2604cc2cb4653802607221a9c59b02f20d4c34c460f99020064767454d98ee006476242bd893a240a0ebc08303ae0af22a4c9a1226e0efa27bcca5004630b2247c6b71c81117e446901888b7152432944538a860212226cfa521a613a4861443b8042382216cc2d9073110be618801f18c910ae10a86c8884745f44764421938e278c24b84070141106623c843a87ef32a467881c7192d0f661ec8421085d00f622b8461007902a68a38991015216ca1f8c42310710c6e2d985af01530c6c05443ed914200f21ebc55b0aba123a034c27f08be01a20a6c14d04ed0ed686282e91f390e5e2b3856d091e0ecc1c3845313c90d6e001838a867f113405e90f506b22cf2173c3f107d9064e03883f3083e064c4c883d900020e5c44d41f5808e07d2119c2150ea1084633386690bc619ac1268111076905b617483d682bf057c307854d0d2a22b20afc16d0856183c119815f07c2012c1738497067e0d6c1fb829d04210fde00f8e1287af168c274889886b73c8414e8eca867f10ac1f983d882bf057c17342119d96007c6e9415f82be14ec27a85670aca10ac1cc82110a7613d4289842b08320f5c19f838c846708cc0afc04b02bd08ce307823306b60de63d88eda86b710ac173837906b60f621e4c67b1dad0de6215839907c6168c390429d89d20a72119c42b04660f64173835b8a761b6a14ec5a305d2256c44c87150c92442c2ec8227095108ce1fb842b04660e6426382e684670f8c0b6842b0c1e0e64173839f08b6125c0428545044e0de437586ed22161c5c25488ef0466007c71c423389523d520b6c42b04660e6417384c707b2116c0b68375042108ce0af804b02da0b9c29d84f50ace0dd42158399098e084610883c882db05b4215823307b20b9c29d829d0a2601c478c423389ee05b6307816d07e608ca0b6c42b0c1e22041ee83d90096135c173853b053a144c0388f8f1c1a429c825816d0b460ba4095869f0d421b141ad433f8002057a108c42b0cd208442f1833f0ba20b9a45ec1d103a6020a459c3af1163082435c8671121d0b4e02383f30d3626441c691a9091d03b607682d309a60e6a454c3c5144e240a44bcf2b08f23c9211ac5c1046909662ce8258911b4094272901a910f009469e462388f2188a43cc0271a8521de69c88738032305a107c20f010521be0148d8c90d700946a043ad8032308a07ac41b106503be07a80ef128a0eb2431c49d11b91b0e361833b0739217e20d857890b311e41c84849920e153a21cc3e70b4a10e421281c30d8e06f4113854e887316941f384391341177e23d84e722b10cc625085de86230cc418840a38086028a231c46301791f461ac87d084eb0e6413a839a907f0ae40414039803a00e241cc4310109206616881169007007c792442f885e02123ffc01f1e7d01be168806e8fa309fc17c47c78f8e00943e847c78f8e)) (q (ReplayFast.packedGroup 6 0x3b92032ca650186010c4a0881b085a0e6404e84c7095613bc0be803f00ca050249bc24511c10a8606182a08303157c0c047638ec60a0449b4a778732197c49a4a75a2a245ec45a4a73803e317a538c5fb0f8d29be736847b1f9113fe4fb84fe8a7b064c4c8853d00e129b6275891892cb00344b241eb83d623824d6c00312c511162728445135a453221fc69702ea02a401e843e8e8f3f9c7f78a6d1fda1d1c7ad47058c9613ac3824a6d9fce12747f64a69993200647744a65992a0064772470585d21c12276c04b132202a4276803d07da1ab41b086471309298e26b899094c30a9c07b4a5f80060014165808a8e8f192c0b6432f85ea1d1a107c1db041d08661fc82190b690bfe1f9899102ea13d42b2856705fe0cba52eca5d2016167c7f14a5d8b46166c7ef4089811216d24e4c9c5139200a44e24a5b8e32226252ccb4d1875295e6468c250c9e316a52ac0df14a712847794a4fa10e289c6ba4a4d803218da4b8c8491b050d36272864b069a25c43824a4b80020722290c5e30a42199a524c049017f02fc8a94a45803e31aa520cc9700323b9a51fc0191df128ee65d80191e1128de00c8dc6944713945114a3384121dda513c4e507ce445c513806a8c93101c324407389ca01ca518c6851a4d212634c873d0ce2212204ec043073a0274517c17d0db528b6012884a9457106c6e64a298b421674874404f92be06b410a804e94470f9c8ac4a218d0a367a50fcce90b3633ba50dc01b192924b64968cc2943333b400c8f38942f0ba42334a159e2e282e00c8cc8940b1f240414a0185d245424ffcca713fb006477b49fb93ae3bba4fcc025003631d2369c6d31e0127ce00c8f0093df006479a49e7a0da1f6483349e5991e006476e49e1847a09cc0de49a1804a23cc78342138016084a28dc9a10a35260e4c190330b3640da4efc01b18bd2776473845b0739192632485d893b7268c7ec49d98b4a21ea2a7cf3b1dde153c6a249d78032327a3b6c4970eda05e24dac01919891a7e1f38482811b443489c869f011a04aa168c2d1230121ee4da887b0b3e438a4eac23105d245924e8d0df120643924e7c8d3131d27360af8f06938703c407d8227080e05e24e0c0251ba126fe0128f20937b168c18349bb89a6164a4dac5a310f526ce4598f34934f166c459435790aa06fc1ab8ab290e306ac43881ac8a3f0a6428f49a58b4a168482a48278b4a209a4d1c5a50b423f8a4cfc3cb133d26862ce85a12015267e2d085ce932f0064669486985ea01240aa81210ad621a24cac4eb0cc5264e104897c8d0b0f9c342498f838206f415881c3115126367758f0f116235021e1c7371216183432580610786125c6fa8b109317169466249878bc6199c2d7c5af0442191a3a5c3e70e9514d600b8df8869315d41a441d7859e075a11ac53504691f461f9878c81530fcc054427384e61f420f7c2db03dd0fb644983ec843714ec10d498587e616d23a5c5a10e95065e23e819692f725ec0bc41238dde1b0c09149838b4216748214979802e33524bbccd500323c82378c6f11e0525d6700801f1e1524ae49588e8904713ac41147998f323bca3dbc8131b9d1dd63ba8dc08bab006464e43338f6e3c6a16ec5e305b909ee4f78c6480cf0ccc21a8931008a09342ea809f03fa1184033827a884f109c4f249738036009462f496d805242c24b5ceb10cf636524b4c003120d259e06180d692c7139c48344bb87c612ea4b0c01b1979256600d8c4a92ab006c631494d838e1cf24a5caa301ad25262f98f2a928b00a4844494380521c3a496c0191e21248600d802518851ca600d8728923b006c624462b8d7219c4315490f80363342477c01b19d51d5e24e875691d700a457046f780361bda43ac02904a91fb61f3915a836708242d286990e7a19c40d98256829321a40a4432380420c8a0f8c5a503e11ec600d8c688e53009463146f7804a31a2376c5650bf91bae23d8eae81a70a7c069469388f611e475946758052272231fc02915f5181605f82a08b2316cc2bdc39f15dd155600d8c128a9b008461d40598866016424a44bb873e0e2222bce290b06344a1f4c02105150e4e00486f685a70e7c58842cb808e025416942c3835e1f1a13ac021059509560128f048307008412a406d80da0b0a0bfc6050335035e1c980d7030609d41ea83790c1e05fc1f443d58dd61bba0bfc60f02fe0f521f4cfc51f7a3ec446e8dde87ab0f5448e85790e32005c2a643d59bc236e449e8dd886f3266c12280451259035e0c180d704ea0de41c9c3930af618fa1c9c183024e09d21bcc12705ba271c0e489e308ae00042a1816f087902b624f80ac84eb0de413a83e90c1e1ca41c98027094202b47d343939d9a1fb476d43798aaa09d648780d70c1e1ca41c983d50d261bb413a87b10af21a6438c86b906f2139441c85f3073e398c25d8c4486f3323473586751f7109d606b83d50c1e1ca400880c104ea0e7c1bc887509ca15e438c81e10b22101c23890f3073921d664684bb1f710de6307872906f11bb64e384f313c6125c20386ed0af2078438c89eb1cd51bb60508fc28d271ca47c48f8518f613943498f81039617cc1e28e59073e09d2349cf8509e617cc72c43d58306183c39480d71ed2202c7b286931ec617cc0f087351caa101c1ea82748d270edc2798e550ac617722a6cc8d18ba) (ReplayFast.packedGroup 6 0x34e401d82730c4e1432246c48d1e59130e6c7911d2121125685a88ff217100de24a8037007e13f42618ea91d3e24f472344c389fa130c27284cf06061232267c4e509d90bfe32584a10c32040415882fe898742e4791857308fa42da24ac03f0901122e1818f2e889f449438c85ab11d111360e081bf044e070c0ce440f881e1c12218c01d197d10460138f5687e316944ab864902d90f6e48c90ee8763009c79c4387a24a1c641d84353804e16a217fc819038220141278654846f3c1c7888f13115a3c3201fc4bf046e27dc01b8939058a009c49c81c3007e139422785010a210b160e18027058908de25f82ff029a009c11b8411107d0bfe01b84dc85cf365c3ec8d94858b3ce47248f37093a1fea132c0271e4108de207886c82cf0074677414d804e00fe00e8c74806f00fc06c8069006e059c24d84ff029a431482c81759f3a430c85f864b05d20ebc3b8867109ae039c10487b31b0d053606c8069093605d48668ea51f4213a40a6914d08f642320bac0d900d2126c0ba90611ef6417c274818986063c120bac0d900d2126c0ba844d1d5205348a6847b212105d606c80690936011c0a687332272445438b8189104a39740ba8f8a83133aac849817588f609920b3c0d900d205d4575817502ce007467b416782ea140c0c480d900d200dc0ba888f13ee00fc02387350de6124c0b387b30cfa135c20388ff05d208dc7c741678e66445439b910b05360ba407388ff0412135c6cd81671af90a6e1838d4e82eb03640348037007e06240ba829b20fe43bc2d182c48537127414d849510a2187445b4175831200dc0ba82c50b36167c84342c5803a334c62c847b117d05d624e8769093a44e438b817510fe1eca14dc29b01ba11ec85588631f250a6e75f88631cc908be0df81c110aa0794127835f1276122a0c4c037007e053602382fe806f00fc06c8069045e13fc0a6829b006e431482c8f9d218642fc17485e111fd00de06c80690936011c31780370f6619f426b843109ea145c464820306063aa40c490ce853705340bac01501b1053611784c9223a0364034822f093600fc023899102ea0fcc34b84d709ea101c28b8513228e26141c385db040616340a681bd09da089c250846f0e261c54374910b0b8a433482d80e71f4105367d2844d20be434c754814d1b1d08be25f822f0536036403487b309ae0b9c41e429b81b201a44dd80d900d227dc1f8883c845f12fc4fb80471322135c1f980270a22065c227422989d20ba40c3403f81b201a402384cf09fe00fc1178229098508be01b8f28807f00fc06c8069099e13fc24d8047223a08bc261848d1322135c181422f89363c147938d3918ce072c39e403f81b201a426784ff093600fc11790c91e5242fc8658753211908be06c8069008e00dc114905921163a8486083af08fe0a7c348879319b108a606c806909361ccc89c8229226e1c5c82f8ea92122433c16287eb0bc2363a114d1390e2e12842b9822908a23a52114c47b13d6423a01bc49b1e5e3c147238f25160e2c0c78a8f2d08f6208432591e501d61cd43ae84d70a4e13641f18449096a1ba41ed84070b8e0d4c114822f053600da01fc4cf007e1322317cf290032337201fc4cf223a0364034849b008e26441f9803f09ae0ef4317838689db252472344cf897e036403484cf09da1a2c41e48b79d1a168c75f4851a0f2168c875468b899e0364276868a8ed3166c2cf8e9320f6187482a468b8ed20052276c0d900d213b2267c9f7099e1a2c06c8069111e009c45b8f188d17036403489f7099e1a2c41ec02712e51a2e4fb84cf0d161da641e87b28d1727dc26783f1804e0fc449244cf81b201a4023911d07e600fc1de8387099e1a2c0e18769111e009c784873d1a791da64c884d70ed2009c72688510be63d323b4c99109ae009c28885011a3e394c3b48e42937727dc44780271e120c1c69e49739e9e214431b80dc924b1a642bc8719124916564dd8594924b25cc14180dd124a3c424b9c0270c6e03744588d4290db00746374495a156168c8274069808e10cc1298069092921464288f0c907b135c173c027107a18dc38c82e72299208689c871706061fac72343f18b36167c78942e79066208201fc047007e10c41f882e710d900fe023803f05ce0f7245fc0eb01ba0e8c67f48b798d63d0427c8e4a907f00746394069813e01a40de483d88da009c31b44c5822216ca11bc4c5003a197464140658b7201941a541f795463f62032c97300ca049c4f240f1818603c43f9884f01f608dc015854b0f2e07dc41f406580ca29023eac671060914ee2748856867f11ec1644073885a011c071833e80cb0194039802513c90b26164881a80e701944ef8edc80cb297427f8065079614ec4a580731fc6378c7f08edf082e0d3625080a080e71f540618073094222dc1a6861905be0ac414b81c1107a2aca45bc8b700e736ec777823100e514ee03283cb14ba13fc29d894a90af0ba43e1453b80ca297427f89dd10ae275c2ea84a1117e139432580a10c32101c080839d0db601bc29d8808917f128473988bf1fdd275e7778e3f0c3e3b8242bc4ff0186447442b8a65080e175425080a113ad29961ce803f0db5215e7778e3f09ca17cc775406580ca0d2e1a5885680cb13fc032809c828310b407184a2813b0b8c8008fd91ffe035c40582e90f86))) (q (q (ReplayFast.packedGroup 6 0x127c050816d12a626a411a810304c2249a1b9c86307610b460c484fd20c21cf46c841898312059c01388f28313059c3ab841081b7049c05180db025606248449047211a208c8484189824e0624390837283130b44824412ba12642748558499215d036e09380a3223a036c27481090256062482f412b90c641ac47e907e821313a41748373092a04244788d8e821304244118d8a82130ba427488e50d8e1b1435087190ee604ac4ad88b502123ca21b9c3730502218c47e8da686e70ba443188f11b2d036e051829101b60c0624590d28523059c273875707b503ce01f80bf0156049c40580f3060212b406b812705223f5c4ed8fd9015a3b7a148c89105d227dc7fb897f052226a2180c0d7024e27dc7fa8fd71fee208c7f840f3a00240347fc89a3105d02fe093803f006e03640238365002201a40ae80bf124603cc27485a305d20c048468d7921220c3e472868111690c061808d7f0afa3602180c5a311ca1b1400e8773199e22d466942e7921a113205fc03701b2004405f8fd485a3413c456905285030ba4472844f0d8d08de24f849d1e71075e008890681e714e482340bf807e00dc06c801100d23f943a38fe8807f00dc49b864f007e025c1718a650146101c07980bf03ae08dc1408d6f074e418a140c2e3050210e45e642819b26269c86a4237a0ee368c21c90da83af24dc04b80a31abe0e9c7fd40bf81e624dc01f82e3012e028c01b864f008602fc8258fe71afa212484a40f3806e193c01f8a65080e24dc1718097014603cc0eb823705020b441738a4f20d50b9e05184a1127a419c4bd89e685a33c3469a8f07084a1a0a140c28105a20eb421c87b885a3128416880a11b2a25ec17342d1887222c41d7872c85030a040f08d3a850310e44d94237814608dc6bb83a720d908de11b82d10032309211bcf3b1e2610e46a241d781e624dc04b80a303ae27ea035c4a100d5075e32781d70baa193c0eb84a10142180a0ebcee51a620f9c272807f1dd503ce02180bf01e6075c02180bf046e12844cb42378142282a0ebc1e11e2d03ce02180bf12ed00fe01b864f126e00fc0798139097e41641838d868273223c44280ff80d20362079ca25007f00dc32789370272075c01f84fd013614641838872807f00dc3278937029a08dc1298939007e05f407f80f30a1a0a042e94237804e028c11b83071a7623f469f425f804e3c5c78d88ad1e3d075e09c803701b201a4327893703ae097c187849b060234e46c787531b190c061b9830120be1d4c82e4373937a3c12187c30f004e303c6a186231a810c3e01389bd1e22318c3118f0e84bf0364034825e860322c400c83af19b9097e0a6849b20c243344598d9083af010c32780bf03ae089c0ae87c1061e036403489370a72168c10481ed0ce2009c1d78f1a83af010c05f815d0f82193c02181bd038602fc49b85390a920c3a0aec14d212504e601b864f060200dc49b8043017e097c1298939007e05f407f834d01e6143414085d7080e27dc7718ff10fee0282079c8910576094c225893900860b040eb8139054e05740798146869b18247fc425f94ba27dc7fc8fe51dc635747f884e50fee0f9c12f4301806e031406c89f70e1a3b8a17fca2921b6166c86a42fd8a06416217dc49321890b4621c88148203028c8368d991166438a035c3e700d503ce129844b01ee01a427885650a260b4407940a3904e21ea04dc6991e0a22c469c403f8086028c04d8363037900de093803f006e13047254037807e28ec01b8097007e040444e8f3e820300dc04b803f111e040403241e989d60ba43258705030e101c2df8227073228741b981bc8203040408f81e9118e3d0a0f4c64b075e1adc22691390d72070c158877303361f641018497073a0e6c20383730cee05e41f181e905f618ca08fc8951e8904664248da282030b8c86d90d9075e1adc35c81c3079a435a037c6a51e6100fe01b809705c600fc06b806f02021374743410193b22a8c75a8eb11d6e13a442b8e4880df00dc171803f01ae025c03784dd10f641b427485f320d101be06b809713b22a8c40a84e905d201bc3dc88570e5901be79c88ff1e6900fe01b82e3007e025c080806f1d223a1c7498e43104e24f2037c2e313b20bf408f8119003231640378c54823313944a08e4d1ca21adc47f81e1109211340dc82df080e347c08c8a2f0739047e08f8e5305fe3a7421c801914ad0bfe88e88491a590bf62948e48820300dc04b810105fa209c17f84e506020d34181861f20a50d3688e8a65080e0d3445243018c3e108478142ff936a3c4a17ec2e304371e847834101806e0b8c01f809713b2025c276830105fa006421081010436125c250839d2152101c42d421b89ca037c2b1839f122a333a080c4ed00321084037861f19a501be27289dd0942192c17f8619014201bc08084071012086c36d4421a23a236453242fd85fa139430f85f31e390bf62728097223a1084532840705fa1bfc89291370c823d1c69f899318dd0c0604b84ed0602144418080191a1a20d466a4511a23a13b400c884918490c064248d45223a0c0479044f59166365a276c2e309da13d400c8ced106a332227ac2e309da447400c8ce918321eac67544ed9e6a13b469d911d06023c5a276c7ab1e6d13764138aa2807f00dc04b806514d100de01f80370991133e49c889104a6) (ReplayFast.packedGroup 6 0x5c3084103802e2912080c01f01ff005c63340bd803e3c8a05bc01f0a1102be0328ff4807f00fc07f409da3a6230a03ac0b700e9025e0328ffc80df225c78a406b80d61d72031c9850d5a451a01bc06300de053c01b80c1017e025c17f8245000a245c4cd828f0386043204bc06f006e030c12287f3027a0a3c0dd83d3029901be0318a3b006e02740618063012e02bc06b80bd020201bc46388231139040605e809d006e018c04b80af0186035c79f8f3110463d0a05ec063023d02be171809d806e02bc03182fd00c6223c01b80c3013a00dc0318a25018602f40ba8aeb119e0ba40138f430d3223fc33884d711ca1ecc69e40bf80ca400a05ec06305f5027606b82fb09922bac0138f31081e3d0a031c127006e01e40318097013a02fc05e80d7014604045519048820300dc03c8063013a02f404b80a3017e035c40687b502021c6c33884a9044e1fc2080c079142903960328fe881b7006478b40bf818600da05ec2e300c502760318037000a185c04e824513360de4286827f04f2049409a81f8813b00dc031809d0c2e025c00280a3017a030c06b89e10a1a089c46284e9020602fc4f78ce8817f0ba40c38a18817b00dc031809d012e028c00180c301ae258c40a40a180ca402a04ec42d10360504543839880c700dc03c8063018602ac04e880d017a053c25680bf2126422478a908d0142424205fc037017a053c03c8063013a097c13240bd806e01e404e87c1006e018c04e80af0186035c051807904be04aa050c4a10c9602845078407041619ca04ec037013a09140618003000a03940fe83d305e20a3c17c86590375027601b80c300c6027405e83a109fa25a205ec06309f6027604e80bd0b4213944b48036817b018c01b80c1017a02fc1628938817f009c04e80370186018c30784e91e0e3cd4174857d1e7102f603184e2813b00dc031816701860274057c2931121027605189ad01ad01ae24f8f1680c7049c01b803f018601e4031806b013a411c8468f151f160ba427487c32121027603c852a80d701e40ae4069928e470c0734063806e000c165403f84a62244031843306ba04dc3fe8764806f00dc01f806b00d219ec04b809d017e02f417f80d7015e41dc83890631ade41d4839848322721cd41f3875f0e62412c1e184f320dd02be4ee82ff0156036c17480af109236740f48da0815f0bfc05740db85fe046486d40bf807e01ac04e80d7015601a404b900720063fec09389dd200a07a47ed409d85c601a6093806b05fa01ac034803f01ae027401b80bf04a6224449c81c308960aec0b182fb0272036c50b8d8681b700fc035806901ae027401b80bf04a6224449c81c308960aec0b182fb0272285c2c740bf85f602fc82c907114da418a05fc2fb027219ec17480bf217e361c1d0830f218502fe17480af01b602fc47240db9b3a103c6d040bf8ce22332057c8f11b2502760358a2480d301ac01f8037144a049c06c80690cf604e417d809d05fa0ba405790bf017e361a057c3070b1d027614d8f7e80d700fc01b806b0cf6025c05780d7013a049c05180db154613a4093867b018a040c174810109ea4382080c8ff060e25aa06dc4dd0201027601f80370cf6027405ec045122e06044cd409d80d6025c057851b007e035c551803f00d6025c04e80af80d600dc33d80af06ea00fc023842d10360e6453b865f058202f4083809f049e2662035c0af007e00dc06d81270212094c44889390896035c15d81c302da058c0c484fd074208bc04d823520ae417c0358d6c846b070c17484671b0a09846c7422f9b2242ec3f690d083130624013822f1e222234783422f8b4608d443182811a85058e01d800904e6020c153816282db035c1a6816d1fae3fc47fb897f07e105b6271888d0dc10426093803f01b602bc01b822f01460a4406b84e905a205b433d812701460422168c1270146218c0138f4f11fa3ce2148c03f024e036c05180d705220e841804291824e028c14842358b460ba443184671b2d060640f814d808a091417c836310a6060433940f38d3e35b206dc0af007e00dc06c800900d2049c117814d046a13a406d80f3093605b68b3905c81e703cc0b640db89d20ba406d89bd1b1623fc6c740db85d2168c06d42358ade168c11a83071a9508d62d18307003a30420a6c14d090108be4fb8ff71eba3fd47fc8fd709d2215c77140f38b3610c206dc86311e221e205fc34111c902be01f8037024e02fc33d809705c6035c05180ab01b602bc40680f31546412484d90971af60ba418740f3814642744b89054815f049c33d842709e608bc15d80f3118a035c27480970146277408182e911a6025c3b18081037a1434429836104f20bdc05741039e0e0c0c83540af85d226dc499891f0f5e26c410485bd015d03ce15884f3012e028c06b84dd21ce3cec25089d081b700fc05f82e301b6049c04b80a31295036e05f82e3012e049c01f809d813a3ff205fc127007e00dc05f80ab01e6035c06d8253095a040c0ae82352112411c8488f1504c312841f84235824e1c8411a85a10b9508d62e58235050214e211ac8631b01040e49c81c31122094c09381af223a0b4408184fd046a148c49c81c304a60ba423384cf07e2128426142359b0a285c82b41038206168c2d08598820702041b9810302db218c177410389d20ba414088631a86)) (q (ReplayFast.packedGroup 6 0x371408085a501f5040601580f1020207a46df410180fa03c40c4802b1b8a03ee2998dd0805703c4015807d01f6079c13781010212386c71d84591c6d042607d802b00fa03c40f3826f020204840848e1c824303ec015807d01e2079c137810106ee116445d41019c4a1d4c71140fb81f603c403e802b020204840918e1b1c0e38ec51386891a35048e015807d01e203ec0808121024624f47044123894204841b480d712ae0c9420383e702461a24687412184de16841b4868901ae347427387ed1c710406078881300fa03c40c484a101f603c401583030a3a139471c40fb81e200ac03e8dfd1c2a38942508e2701f6091c1b48a030dde112c06b81c305761b0c4ad85890e22020c89b82eb02fd03ee25081890a3a388a078c023005601f400f80f11e463cbc42e8f2a81e300ac00f80f10d7e116442040f180fa007c367407d81e201f407d815f0651026e060809a81f7008c03e815f01e2200a03ec0f100fa008c00f80fb01e23d0a07dc01f01e23cfc078801f024208c408080fb0b1627547a240fb81e2222407d8f448243007c0788f3f01e2007c09080f11e1104867a289c31e4904060f290c481f71db417340f181e2058c0af814d02be0402078c16301e103d647081210a961c7a078c125029a00ac09a80f11c0e38cc07a8e3681e338ec07880fb1bbe10a427481f91c6d04d601581350272372c51588328273079c0c384a1027238d403c875d137a11ec68b83931b6104e62508079075e15cc28e88b1039a0e4c68c4135805604d46e58dd1138636fa09ac4a1026a38d470180f101f6376c21484e91c62456c09c879e826b128409a81870a3a381209ac4a101f6270c2148e3908f20cc409c893e824b007c0928f2d024a007c09a8f2904621ddc1048f2f03be34e209ac125003e3ca401583751e5e01bc78286830b36479438c83e3128e2204766840703d50496015801f024a3d3c7a9841b0d063d5a092c02b003e049409a8f4d1ea2059e2d1885e826b079c03c859f04620ebc41988b10dae1c6409a8091073e0e6c24b82e7081217846a24135931a077c7aa41258056007c0b3812508f205bc09a86d70e3202441be839f07c60e6c24b840909ae02d4764804b07bd05be76a80f11e1904d63418edb01e23c4a092c135024a270c78741678056059c20d801702de3c3407d84291ea213a40fcc32722b604e61cf83e30dda04e20b7c68318e9059e7a68f0f13863d5209cc0f10cc104d683e80f11f75049684280f11f850436174810c8233009c639402b82c600aa086c4a11055023604685a11315023667785a3197100ae046802b029904262d184e50606370a015c08d005604247068e1302be2314705410980fa057c16e83d504de04d40af8dd1118a3712015c08d0eea00ac084811880570234015807d021a0ac40c381391b92373c61381251b9904e608682b1030e204c25087350eb6006452c87c5188100ae015807d946e30da015c07d0056062406b87330e6a2a8c393875b0c2638947138e210786388a09ac813094244e438b801908de31042728c34811b07e40468802817b15040c2408d83f204d404687d2813720a4112835f14c1023605e813909fa02340618905003e026a046c0d7027a007c0468f04827304e402581668273007c7978f05011a3b3205ec24711c204e40b783a1000202f409e85a1120d07e6081813503f20b7400f87d683f307ec46281fb03f204d40af858102be007c4e6820b011a1b42105c5a302be1ccc89b808d01ae2414105408d8b460ba4274808c84173ccc69d820912fa31a20fdc1f9026a07ec4bc815f003e3c4c4798aa31092035c3bf89051a8907ee0af882c83f304d40f4c24714061bbc15d86c30ba60f44175821703f50796118877702f20824203867d1b0d04d6080813503ca046429f813503ca046410541e5826a07940f4801f1e063c8478b86571e3507a60f487ff03d2007c7848f310cae3d120f4c1f9014607a405187330e6a1cdc393875b2216007c11784171546078406b877f1e262414118854e845f3cec79983c31e6d079609a81e50416429c8509095214a1adc35184170cc6070c35c8179101a066c11382030f15082e00f8f1b1e42237478b41e5826a079401580d7003e3cc479f89951e8900ae17a80490c8623840ff878f048600ac04182b90f2d079609a81e503f3007c7a78f3911ba3d5a0f2c13503ca007c4258f511e6a3d342728aa30be6035c5248e4c83cb1d8c00f884b0d321ae442086b70386066c10185b10b661d241b0835f03c907a600f8f510a663cd209ac135021207a400f8f1f1e0607e41048f1b04623c8469b81df83be05e20fcc7771e3507a600f81e8826b04d40fc801f1e423c6c78f823102f228cc203867d1a6d07e609a801f1e0607a678f8f2113863c6a031d147007a018a0e5c9a313b6168c800412b8d3604aa0c4c99f0b9e166c7104187830e380c2d18e34830f167c2cd8e0882570fcc1c684710255022e025808a830300342008791071905d62f186670b621d643a4831d0cd505b62d18d0682cf10fc34b80a90bce178c2e6850c82c7008c1a3415d802e29cc615414d816e370a09ec01f1e5d04e6026816e826f166c2ce8cee826b1d8c1f9878d00e104ae236848909ae0f62092c1cb1151047e0e182d2823313cc4e389e3072e1daa086c35703810426525853c820f) (ReplayFast.packedGroup 6 0x250403a41e583ca220c118823521ae288485142358e12022c0f28883046a28c423f91e507ce221a11ac2311fe507964418231011608d40f290952162435c75684f919c9079604582431662220c504824103ca2bec24883e30c5a13e46798403130d090623f80eb094e0904678423592da022c11a824380523a8211ac2311662220c11a8a09092213e41214245854607640d5424387ce361a120d0bd09f2427a11acccb0b86306a118c231101e08d4118808b123a077c2d084e5003617cc6604235906208c637b8b3513f216940098444845f17cc61e413b840617da03ac03b001604ec03a8082816302c4781403d802600f2112c4e50bb900f61f9869b0152226c1c683c7007a1e32066c3f30199084e23f82be841711fc13641fb808e22ba0f4c3e708f6108c0f441f98b46169475b41f38b46167c75f41c5877e11fc1334187874607120c1c9a50fce4122092c84d1e0d022e0458187030604920f7c00f0c09060e007808b0306083404580790367003c154821302aa1d840f78169836605a20f7c00f055607bc0d541dd8eb217b437d8567062e23020c0c4610b25022e0c0808b001e030406c81248117022c00780c103020364106408b801e03040c081dd02be0364045818103ba217c00780c101b2008416341dd8302030400780d903ba00a40f985a30b9107ce01085791b86386438c8479173a386a0eec00f0182060406c81dc83d7008c67141c5874a32f20c0c1810552257a0dbc0292125067611181b712bd06060e281eb033a07cc0c0888683e71c240cec1eb038a06740f981f903ee21aa0fcc0251a8907de27282ae83e707ac0ce81c50303003c15481ad04060f9c2d282a90182003c0c0419d83d6071400782a9035a23bc3aa8203001e11e42d1819d0aa61de20f5c1c5001e0aa40d68203018207ac4428d6f20c60f9c0c041eb838a203c2aa83e703be1684272807f004a3c3a0e2c085038a1f9c042800f055206b41018021137e0a2c01285530e6e19bc76541c5810a1fa20dbc5e30eb106ce36e80f6830f003c0c1c0450e99060632887328257235c26980b2824b02141f44121827606a2058c0791e11021604280b1012b013404a410982be04c2080cc6b004e3362058c0c1016202140088a350ef102c659a801b0212026e0128c74810b0214080899c811700840c34085811602140388874810b022c4d0808b1062026c042808b002225840e38733226e1c9c0ef819b040602c41f186b5101d02c62c883888117021404d81210022022c1f9889b24161e34058806311260d8432340b187e6482c3c680710bb602c42d181e50022226c1cf8125038e16143a18719025504960128f4a8163004434d83f3241604841ec84d708e20b2c058914d03d5022e042809b0116060c05181810366030400881c5038e253434c86bd03e600a46c5822d024a0ac40db41f38d3219c44a081f301ae0c145518d98838b06bc0e28707066a1cf20e2c01b183906ce00881b3129a008468884451a3906ce0108e2f0e0e34520c1c08b010a026c0d98885005207ac34c86710e661c9c0c181c7129a07146c34183830642f20f5c1f700420caa0d9c08b010a026c16181b30b46169486f8d99038e160c3598731038a07aa0d9c0290e661c9c00881b3038e25340e28d851b22363c6c686b509760f120e2c6a91262131c255857b0ba106ce34c8671030636240d990b2830700443548931098e12ac2a28941044e035c0f684a904123692045c0110182444c1614085802202141658275010a02a4038808b0052126a045c085002202a403882cb011600a400d869919c633743ea8c7e810b00a40428011039209520c0c733226e06043838886830333cc4888d9c810b00a404284fd05ba028a042c085013606042798cd9038a361a0c0c687076e2bea042c09b030213cc0fc8085030507e600d8c170e0e33720c0c8f908e21a1c1db81810c9e0e84236871910662ba20fbc733070a44dc22b41f38e6644dc0f985831b2a2a8c6a841f39f662a8c86e41eb805213f20e5c3fb03e504c60108308820313cc3f081af0022030415487cd10e2072c16782db234e0404098800683d313943c341cb802207a20bac0211381026e1a581af013605fc4e4409b8cea00440e5809b0696154c35880d703ee035c1a58175086a1aa424b829c82eb05d44628fd882eb0ba446290f71ff9026e0e5900720020d2c00889070aa6202a042c0c1024200440c0838b07760ef40ba809b010a090421b866883d31f340f7887083cb00a486241df804a3c4a0ebc0290b91067639b910b04d2039c30741938d821aa20bfc011085a0364071817f094606262a3881a82ff00442a9807282df00a485d416b805242da0b1c02921a101ce20f8072809f0004027415d806e0fda0a6c0c310d102be4fb80ae827303042424127824e00aa09acfcd006f00dc01541258b3e067208ec59b0239048e23e826881f7168c07d412187fe122490541098b4213940eb407182be01c40c987d1138e0fb4031836102d50406060829681530fcc2f18791015200041c640ad8b4202b207dc4e50be500ae015834f0056057205bc5051b8501f601380b6805700ac03e8dc700fa00ac30d407d803e01f2078c5e50b9a24d203ec6cd005700ac07880fb00fa373c4468dd080fb03c403e8dc501f7009c015c0f10056370c03e80f10056)))) (q (q (q (ReplayFast.packedGroup 6 0x5b40e5808d031215d40af812b007a073c2d18d011a1a342c6718cf906da335201ec15f0079072e04681890aea07540b6803f02be072c08888bd054a1d440e785a303d631020e7ccc3197a32dc6608cbb06da32d20e5c16d031214541b7416d8f9e167c0b641c5917a044415641899942168c6594183801e0c520b7c00b02e5027e021809e82d700dc7e3414182ea019c00d81af02be05020a9c885007641da0a0ccb3011a00ec662413182a637ca091c2eb05e2083a08ec05f13720f1207dc0191df9037e00c8ca48127169c813407b87a608641fc87b30cfa145c049807a819f311c0cb8cae812317ec408859b16b900ee01d82c280a3344c3428e1e807704c40a0899d01f62cd4397801b13f200ec1b2809100a20e3c34c86710af21c640678c55189e291c521822d04b2037c0f886b504d2095c2058413004a12cc17082e50a0e081425286e505660472067c5790e321a3c30f847b019e1fac53391e501d6048c3ae40918af21b5c49886a9073e125c0488915049503ee4ce813102821a640b5801b183605bc60c842d01f630820b7c69902d6006c51c8c25147a306c2bc8719071e037c47686b503c200943158497096614bc23a83e5040e081435484a5056a047460f4141933a2cd40a0910101c627e446286f6828326740988b350282006c0b78c148283050400d85790d321c640b581830042302a0c1cc25183a0edc4f18839085a30620a0c01b004a25346074131933a060c029834b0282062421680fb02610626029818902be072a0c1c053069626740a08183039e01e40ec867b038907660ec8053143507660e780530d0a28420e7c1cb00a606220e5c053038b01940298a128143014c7f78085014106de0298feb201206760428064830726740a080530306286a0c4c08513d1060e029834b0d52125c2bc871901be1b9a0b7c69902d7082431541678afe2c720b2c0c315a5058e27281628283014c358413180a6006c64d4121803a32f2087c2db034d02a62f1864c814713943f6408b80523372039c00b024101562ad854102ae01aa029c053035e01543e3804d0ad6085438080590472043c15181a703b2193432d86fb03e90156045805300aa085407a80d5015208340398779014611e423d857f0d3e3b0a02ac053015201541f480a9026101560d7805507d104c6329813080ab085411985690eb2015455b40a980a6085407a80d501160114215874d03fa0b7c009824d01520502039c01b00e505064068c7d1682006c6258cd5199e29d466940f585ea23d202dc14d109e238419e805b0f2e260427780f480e7183c03983e7182102a600d80250dee27e462e869f181d01d685b847d1d3d01ce30786b5191901ae17a80c30092051a029c08b00a601cc03a80a900d60a0c48e814100361f3a0a0c029028209d40fd82548283411c65a82c90a6901ae038806a815301d4039888f20e6022c744805300524164038904b09220f8c46f88ca80d7004c066806b00c501d6029815f00e621d2031c3f300c60e343c185f680e72cd4029808b133a057c03a81f300e6022c00d80a91896315c21680fb88f20b62039c08b00a6267403a801300e602a6010831e80eb014c4ce815f166a01d40548021003633546208d070b3e0cfa054c01300e605d203acb3500a626740af808b035e168c03a828d01520004010801b01f60fa40748817187630f423d864b045a459c4a884d708b60f8207dc5a3067e4402054c0750b462cd4029802100360a8405483e9187a059461440a981b201e488040758b462cd4029899d002601cc010801b054208bc2748c2880e703644a0807303120502035c04b002602a41f981cb05960e341eb81cf0a6d014e029880f01f6002c035807500f2014c0458231050609a4889843a81f708c4029808b00ea0a0c03581df0b42139447687150e061e048b38d7280eb014c418406b84624402029c0fb00a6002c03a8079222601ac3bc40fb81f601ae029800b00ea022c03580792226059c3008167001601e4889808b03ee21820b3c47b001601e488980a384d205d2029c0a300a623ba0b1c4e90c1d014e03a80a302c6014c0b3875482c7028c07dc2310f59028e02980750116169403580a301f6022c12540fb88f21aec1348d2c8147187c2d2821308f61aec6d4406b80ea08c4035808b12b101ae48780fb137d014e03a82310116058c029806b0d26028c74f81f901d60e9462740a380ea08c40b18053011601ac34980a309fa42dc5e18bc72176014428e9167038a03ac091c527096a136422486ae814701ac03a8163031a06bc051808712be088c0ce881d0546078a035c23100ea058c029808b0306422474b909908fa01aa029c08b00a6048c0148ea703ee3aaa091c0290c3e1722029c08b02463a540458adf15ba3a7474d805102d611cc23b86b503c21104206805282d709a474e412383ca11f409182692125048e23e85a502461d7424f8f2082c708c403a816302d601d41188163036e05bc2d188590e1d06de1188075128a058e04581b702c61c7442e80291d55058e11a816303d221ba11ac5a510b211ec134874f23c906de04581b700523a520dbc1b703cb00a484741b788fa09a40db407583ca01d444182350d3219c40ce801b19f233cc1828c82846b002c4a0820c80eb006c005808b035e021c4af8021156e0a941518c3706b2) (ReplayFast.packedGroup 6 0x9944ff40e3836601e409c8e5b0272030c07189ff04ce1f8406b426783660996001822c84c33b1c09c80c30e4506ce0d981391921080600f8050836728ec01b8003036608040e082bb03b1080601b8003036606b41018258836700dc0d98287054a22f40e0824f0207040c02841b3806e000c39f4185840609640dd414b80323cf209cc0350e5103fe250820080fb0204011807d01fd02de02680b7015101a681781b31ede404400782a9205206b4274820304ee01a40a58471027100c601880a882af06142ad8156839f00740e7425f8046014212dcceb0426308212cc1b5044e442c0c742578fea315a12ac3e7182d094e0f080f108a2129c85e424d88fa04fa125c49f03ad091e00c8e4082770f8c09d4243933a274a120c0291e4508ee6b38d6310ba35aa11cc9ff04670f9c1194235a02608ce07d803b88f2078201ac035007508c601a86e2823b00d408e422f806a44c204ec035013908b601a8962843b00d41c34219806a0fd210bc0350d91085601a89ce842700d4342420f806a241a0c6c035031903ae01a80ea841700d420c4207806a0af202fc03500bd081601a873c840300d448141fd806a1e020fdc0350ac507e601a83c480ff00d403f41f7806a15820fac035064907ce01a851c83e300d41c841ed806a2a8a0f5c03522cd079601a830283c700d42f941e1806a47920efc0351089077601a914c83b700d488c41d7806a1d720e9c035223d073601a9132838b00d44b741bf806a44e20dac0350e6d068e01a8634832300d42e3418f806a07b2096c035025903ee07d8cae830700d42dd416d806a1a620a3c09513d504fe01a8572817b051c05e813e826300d42d6410980a632a2076c0350ea502c647b89ab0bf90146028837e81230d4449a843d0aba114c47b408d803209ea031c03522090146028802b007a018c046876301da042405881310b6616c43a483cf006a15e4309898f0122106c7084131805608740d1816d037902c6015803d00a202343b1831503a6210c08882bb006a0704113802b01da0c540318109040606841a48737221607b434a80b081db018c028803d011a1d8c01580ed06a2060c18a81310b5e06b20c1c02b00c600f4028876301da0d440c181bd034616ca0c1c02b0cda0f3c32385b7043a068c0b6c25b02b70aec0df4131862e0b542db40ed82b621f42a1855d11ed018e01e802b0c4a184c01a802b00a2004c312806306e2070c085839f078a38ec71684451c49024601a802b1c5a30dc70683ab07ea0f140e681c30305023601581d5011a2e3c55d80ed066e0242043c00f0f9604440e281a880a300f401a802b00a20dc40e1837f02160e7c04387b7078a184a028c02b010e01444af813105120702078c03523a902ce15d811080a3057c059839b092e00d41bf87750a3a0142059c0350056021c05981c1068624d41cf833b0ba6176c0de81c30e6a1cc42c28612816700ac04380b302da03c42d9416d82be056c2e6883682b71c941cc40b384a215dc015408782be075431283b9157602cc043852104a2244c0884131810e088c4af8251117a0c4c3ac83fd0e8a24d208fc10b023e0dc2092c0350e69037601a80dc821f44dc07cc0350e65032623d80bb883a02a205bc7190dae063a054c0350af1025601a8738812700d40da409184b617ac2c9408d83aa056c10a80c9171e06440d3408b806a082a027c035220d00f603e80b6806b00d42d08093007a27cc0458035079600f402780191095022e0eb88f30069013e01a83cb009e049a01ac08d024a022c01a80910126057c53f803c812300fc015408b8116076c01e408b811600d409380910249022e0928035024e04c201ac125012600f40cc80f903660854082804d012a1c04048815f00b2022c11d810f017602a43cd828d095a0c341c187bf139600d44004091807a024c00e80910be103e601e81d7024a211c0af801d01f10496092816d007906ce06081b283b700644234125807a006409241d9835606b411088bc82db05b404989fc82db049c082c215020a00040d688d503b2056c0b6863b0e561e720ecc12702b60762082c127042a056c1d481fd020a07fa0ecc191061502560268093012a03341a580590255075e00c803c81cb07ec07241cb88f6219a0c4c70b100d05b6123863a829f042c01b41238036048a087c2d7021d029e6f880a71ac500ce01987a311f504de0098a50826300f4049815f00b2048e00e81308127006c01e408d803a00f2045c12303fe080410b81da807b00f4029808b011a1de401e8053011616840ba403d807a02340c48ca6807b023401e8127026e013e0a7824707521bbc1b4863b050a013a046c16d012600f4659859b011a32b20b6c03d028b00dc084c15b009a0ea410a8701028a041608281090622074c0ee81a68213085437e88c08127014c049808b0211024e049859b01161534049859b011600f40938b5c812700f40458127102205d4045c03d024e05b40498059195a17ec04541898b4232ca049c03d024e024c5168982812700f40c485a1024e019c04981890b4200f40338942831300f409381371966019c0eb416d807a05b409382e30b36338c0148cb282db16e401e8127130616e45164113852a044a09bc137143e1684683412b80ca3f3a046c05902be13da01ec08d007a0094423815f005203e201ec189006e)) (q (ReplayFast.packedGroup 6 0x1ec00a8109000e01fc2fd83f3009a080c07780291672001a084c2c3000d032e003807100f600560298015019504160148006819f006c00340c1804e310a03fc921000f01fc082800681230aec07b407d812215b4058400380fa000a03fc127000d016e09285d8800f001c00e8c61004e001a004c39f03f5001e084805b13fe324400380d703da2a0a003cc9102122a0c0f38007069600240338a490255001e541805b13fe079c3698007018201fc1f3832f047603ea03fc05b13fe01fc64840079506012400380e31492033c1c08399036201ac32188da824b101c0ed40cf9492016c4ff8c910da6139406780fb032e091a084ca8303ce06640848009002604543e34109947e0422087c013000d03be08791bc8007000c07740bd800602f208fc00302d104760018148822b000c51a411380060e4a07bc0030691036600180f681ab000c53540d38006444a065c00314a102de00180d8816b000c8b540078006001a02dc05b028a02da044c3ef0bd20c6c45c404d816a013404481fe816f281c3e385fb2051016e0a2805a80d301dc3e3405b80b602dc07d405b83ce01a4001804d22a601c407180a51cf23594369805b022605b435c80cb1ede13a406980fa819703d410191bd01f50296013866480d3032c432405b822a0294432804d01aa02944e980691cf222ac08e8f6f11c2016c04c814c823b02944e980691cf211ec06a8d650da617e416f86de80d305540344115800604da052c003009a079c0cc80a50011044e0f3834b00b22714095817f001104366b3864f1cf901f603e918080b7035402d410b80a627fa07fc003052d03f6001911c81c7000c4b24077885a15c435388de8013032c3e3800901c6000c51a800f14d608cc690847b00ee0f8c460842b0c720b7c3f28d6a80ef01dc6b5407f89ca01fc07d400981961f1c53889ff000628d4033812b0012084c6ac40e38bf627fa065d00f018217ec3cc40c382f21e2447f40c1a01e27fc80d87c700ce117c80f81f70c81025e00b805080fb460c265839a80f3246c07c406583c603ea031c34b00ce025a002c07d0079000e03280c300f20014475800500ca030c031800314be03041168240818300140b28064800b001452f8063018601e406082670a59001606180cb03da00140cc89668197019403187b08187019403186d880cb018c0658ef900f23bcc132883a800b030c0318005018201941a581131dd1018e065802500c62fb2061c1510009018e01280cb01f6018c03c80c11cee030c7b681e309d24092031c063004a000c065822d04c1032e00280cb006d01d602980d680c7018c06187f880c7018c06080c3004e01d47d2824d1cb901d603a847d000a030c0b681e303ae1ae425080e30fbe014c2858f6681c700dc07e81631f8901d606080c31cd203fc09282b70e621f7408f803680c7030c0318fb700ea018c00181c90fb6062c23e824a80eb030c001807480c7030c001806300eb3ed40e4892e80c712840a380c10186000c73181c9004e3972002c0c30006038c01b8173000a042c39d80630366042c250800301c600dc03a81ab0386001403c80c10186043408a847106b60e7c0fc87f8822b06cc031813f021504364f681d68217000c071803700ea06ac0e18063000a05cc0d98079018614b47698c5d1dae07e400e839f02163b3203ac063000a038c01b800302e606cc06080c3053201d471e8ed3021a3b5a03ac0e3006e0a640318005000605cc0d980c10186128403a8fb51cc611f44f587110d1a1e4c64240758532018c00281b300f20304061811500ea3e544f6805e822b3e1472c810d88fa017a03ac0e3006e0a1c0018075030a06a203ac29900c600140618003038604743fc4063800a030c45187e2800b038c01b8575022a001414382a50219001600282270272038c01b8003035a080c0314005822a01d4121813901c600dc00180c3000a070414381ad035605dc101865905f201440b6867101ce210208ac0e305760704071803700ea090c52f81b30272093c02880a9135e1b3a086c003117a020c0d48271037501d612180e3006e01d41b8814f03860e7c136801904de07e4685826d01c6090c03a814f073e00dc1b881c304de07e409c80190366030c29d810d022a340a137c0e3006e09bc00c81b304da1284001817304e633f208ac11500a109ce0a381b284df06cc13680e3048601d40a7839f006e0dc40e18139000605cc060826f04e63ae429d8eba84e707e475e853b1d8509be0d9826d00ea090c09c80e300060304061811502be0144086822d1d6d09b60d98243000600641168a5f19d901d60d9826d0942009c0018243036603040eb822d14be01d2136c2430366030401390cf1d52078c2738a5f2171090e0d980790182090c133ce451e3a078c2748f208487090c0d98079132d090e0d984a1037e075c38b895b036601e40608e9d0032138209cc1b300f2030409c90531e06128414181d68273099c09c8a5f0b3104e613380e3006e000c0b98139114e099c09c81b30182090c82f8e850942051c82e424381c600dc1b8814f03860e7c12181f91149090e1338a5f20d104e652f8f0681c7038c09c8a8301c6090a130ca5f13fd038e0d980790272098481280c3036601e409c82611eda030473b80e31ac6403c174879b0bf1098609c80c304c204e40d9826594be) (ReplayFast.packedGroup 6 0x166013803d20ae416402c90470026121c8304059804e00f482b905920ba11e41349060809b014c541403d807a1322023c2bb05e603fa01ec48d008e014c01e80fb009a07bc73c404d837e1c5c029830d13d500f6023804b021e013401e81bf00b21c5c5ce8f1480b303ac0df8717173a0cb201ec04700960164087803d1d4e423c00785530402225a01ec0470096016408784791d2a003c2a9803d003e01ba02cc047009611f423d810f211d0136023804b009a01640ea895d08a203344f84059808e012c02980fb08f2033480b404d80a6013477a805301bd01362ba81d512ba165408b804d171e0aec03980e11c8e319c0ea8625051a1f04019839f030501365ce87130eb6006425081d519c62e3c15887c519ba24e4100404788ca0dec02384c9009a0054002404d81521c6423c894700323cba023c7c100a6011c06c8ca4808f022c002403f854a03da013c0cf0099005601f8015006e329401f8059002b00fc00a850f007e329400ac199020200540138cd7008e004c37c8cc708f607840058254808f02a438c8ce118ce12843a0894118fd009e0238101002a009c6768081002633ac10382b101ba03dc23e82a9189d0206664836d19d5009e08c8101004e223463a4047807e011c01b8ca500b300dc2874047820200fc00a8047196227fc6558ca500b2328c0098245093a043c07e804318f218f40ef81f5195a101c1f1821080b332c410b80fa808f040401f8007002a06640238cb719ae336c312817301aa331c37c8c1703d2338a023c047012601640408c6d015a3402040c0810c4a0b040ea8b8f01aa257449c82b1066604cc62a409399fe2c2468240478232011c02cc08119ce189416081d5171e0354664895d056204cc6274047915a009c63a403f805239fa00ac093002a00fc0148ce0807f33dc023803f19c202d40c68c58807f00dc65840158126005402c80c3097a00fc24e8037028d00fe061849d007e051e0f980fa807f12740238081058200fc5c780d5016a0ac40998c550fb2316a099c1d5093a0dd423d846b0e261bcc3ad80270c0e182c2cb8133028a0e7c23184d5099a19743df89091002111c13584b08187336463384a103e60dea02cc093006a00a465b8cd900b2338c66e864b036a242c0a3840701860644274822711c231fa0a3c88107c6048e01d8cde8127053404980c18a62331a049c08b194a143c045c147006d0056091808b012603046698cb1010a00d400a8cc28183011c060814d806a00a46638cb7010a0052060cca5194632a40548719093a298c23740938246022c02380c1029a32940498ca8829b048c04580c10c7e011c0498e7e818333840148cb0812702a438c86d70dea17fc1d1849d07c60e5420387848117011c01b80b7001e043c0498c5119b2332c0458cf4812700dc007819901821be4663847b0125030608c853104620302091c123029a1b540a4414d835e001c65e401580b200520a4c0072029048e01a80b70246004c01b8caa824732ac01b800f18a6336c67f8cf104623332078c34b00ce10d47ea89e31fb903b606987c681b3051c09140a3806e003c4a0402b84a200aa046c08d085d02464af8d4680430aa404840038146008400180d91d063a3c42e8e9281b31fa432780ed1ae60f9c06c40ed8c9e00ec01283e71a69028e37880210006028c73a80370aae3a4c5118d230016088c44f8e8b04323122051c64f014600dc11c8d608147193c15480a3023635841f382348147003c15480d907ce35c46b981ab08f2028c0e185871825028e8438d750146420a06cc6b500764212010d04b20c6000c744864f1ade0f9c078821320b20e9465d40038006036401080ed0292412c8318e89202641c40da870302a623a43a584171ade1c846ff414981b2052440789fe8293052406c802103da21d20a4c0d901da403c73a82391ac203ce39087c681db03cc06cc0d901d90506009822c81db28ec00180ed0292396474684e7123205020a4c0370552046c496814d0292413c7bc86291e05052623c8148829b41f47c286291e1d052609f8c6304323c2a076d063209241a483580ed1e0d000e001814901b300dc009814d01b23a241168e5881b300dc009857505521f340d680d90632024445e414da0c641b40b1906b03ca3c1a0a4c00301e7008407989ff010a3a1a079c0f3026205240f69010829302140a0c1ed1d0903ce74480852025008603a8f6a8007008400180f3202627fc0988f6a81e7000c01080f302d605040a48e5902623a220a4c38f0552046c0e74141a0c64124834823703e5000e01080f302d605044ff905700063a1a0a0c02101e605ac0a481411ef207b48234149a0b23a248098003801e0aa42ba8002828305047bd84e703d641720a0c1ed1f0e3e140768ec881e7066401b80d7202627fc2738551015207dc808402180a6035c0a480290042418482b80f3208d00860548719036a1c0c0a68021032605020a6d04b20c635bc3a581528293014c06b8875029200947848021804207b46fe41498e423a1c0f68e888057224401588bd047e020a0a3c047021d05162cb83c103aa06042cb4139822222f40d44137878e157c22a84ae824f08f41278082824b004c0078e9c81cb08240c740af80a61dea03dcd090c96340a026ce7f000d005603f800700a600541a580af00e2039405f4015800e))) (q (q (ReplayFast.packedGroup 6 0x14c0088b7d16f2003c06281b5015219fc38186d7004204341f381fd11c607840e684db09be12e422185590d5600940978ad700b90096001800f15ae08ba010c003036a27d488580110796014c7b987bd09060ba407383e30c42068a008c0c500a61ad40da80a907ce1a744fa87190042004415480908023000c27282e906d60042010c00f12821f1a00fc037001a04d47e48021003e27fc7e984e5004a003401b8fc9003e27fc7e981351cda29bc0c686cb002d0096327812d1ab1007e1a58037001a007c7e44021806e00347e48025004227fa012c0371eb204d4273803703d603ea010c135069601dc27f401f826a01dc4e2401b82620092006c0350005001e0f38003801a000c003801f220100360108003000e02140658045005e00342b3855f076613c40718427003601ac16680288037014c06b81c50ef100360018021008a042400d800700a6021408a800d13f20edc03f80cb004e058c06b81c503c623ba013c6430091006e0108003008a00bc0848115001a001c029808500fe032c00f81710036018c05084e503c606da00dc007035e014c0ac804f00aa071c00d80cf0136001a00dc007004e195407c8079003644dc610807b03361ad402b87a480ab001c02a84e50036078c67e4055819e3402027c007003605b467386b9038e0f34675402f80060084022800700ce021400380cb037e1c5c01740458006008400380850196014c02280d700aa019c027834a80ab001c0298085017e013e03f80f5040603bc0678cf4808b000c0038021008a019c1064045800e0214029807f017e06d4067870319ca33e4495815d00f233d2010c0210005009e02282f10491007e001801f004d012647082f50092047402a834501322cb2013c027166a001a017c779113205d2014c049000e06bc3cb881f01ea09744704027800e0c8c00380270bf62672013c007133a009c054841b04b5009e0108721019201fa010c105002d007e067800380060d4c00b40038006007c08380508007000c029877d003f007c01380b70435007e51d802701a6250400f81ed1a91007e109801e8007009c51d801f06ea00840b5834b016e25040698fd900ea356c1f385df0005009e51d801f004200bc0138e6f08f600f40138028809b0b8c04b403d8176005a018c0bb03e2005a013c027006200ee0ea8b8f157615d42ca8195054a08840d3403180a600ea017c021005d009e0108027005f003c01740279476007c010802700a63f74737847b030602ec1d18016804f28ec00f802102d6002c0138e8b1ae211ec00f8a3b000207840ee83e307ce135c1ef9064804f00840b5800b004e007c0008a3b015200c40c181870bde005a018c01f01521b5c6248d230756230c47183e31d0e00741ee8017085a025a013ca3b003e052473a8ca108f6086200fca3b0de2009c018801f002e008c20a403383b2011c08f4031804e00c4009801f002e02dc2cc8033028200c2019c0310026250400f856e8063007c00b8029804200a40b5401f8042007c017c21f02d5007e029801f1de2007c0a78371073e070c78781f91e21007e00f8013005e07b400c8c2f016e32e2017c013003230bc4a08c7a804f009c826897500423f740098941016e3e0483281210049009e010802f004e403c0298fd4804f00bc013899d0ecd009e010803300a600c401340338042194c0b54031804206740b5402f8de2189401b402781e23f7a012c1ed002d00860108199006e25540044021833200dc0128008802304a425b81a2801300840138033192200246908d6901f611f4008400980620022013c009192200cc07d80710226358c23c8d69002304fc699400981f600240088027192200f407d803303c63482008c9ff1922004401e820e801327fc64886d3001232444ff86d3006603ec42e804d1ced0026272829f08fa089428080090e221a34068802f194501360798d62806700cc01dc0070fdd00ce01989ff0412324401e803b01f205b411791370ce20b7c0cf818f0532089c07f86c300b500ee6488033007a013401d803313fe076c0278b851712082407c822f040a44dc190826300da067a027c407006627fc64885c1037e050c38b877301f61b4c1ce8631092e17d4234404d992200cc01e89ff0076023c0ed403d93fe1394369403b809e0392019c2e30f8d00c639787c6801311ec2368009111500b600e8016804f00340764021814a005e7e58017006e2a0a00bc01710ee132401e84fb004e0f9c091802707ce00840168ea71d520cc4723402d804e0f9c01882a9013a00ec08d90c68043009c01083e708f60314018803d002e00cc01681228067009c1f38252805b0dd4146857503aa165408b80e10066134c0a284050f7600b44804031804e00f402989ff046640a2013c053150600843e08575002e009c009803103aa227c2ca87cd04fa031c15d8b8e806300c4028813d009a00c40288059003e195c35a83e322061dbc26683c708c204dc794404d8062200c0284031802601644a08031076a43147ce822f0276120a018c0131282005400c81411d99008601e84fa802f1324026800b002e00c4154802102ed00c60378ea31d523a9c4af87e10c1a0a641058e94802f00c4037895f0fc20a6400b8cdb19c2337c23d805e8063257c3f08299002e11ec0184017809a331c00b80d500a101be029816f1505) (ReplayFast.packedGroup 5 0xda005c03f006d001e01b801305760082000c0070002004400f800700160004081800f004602ea000c007003e002c00a800f0036000405d807704261a4a000c01b000200641d580d5001e06fc03b81830e2e349444c8d2c8037006400080d5001e006c0b3821880370b8c10c821303963ab200cc0d50032306c10982e319c9006606a800f017601dc23d8c4f04263032000c001171e0064678800f0192314a00cc001171e0354007801b003a00045c7801b001e084c03b86eb003100760648d28803700045c7814a802b005c00e8014800300042ba82bb054a2812000c00103aa006c0d3401981d602ec0134001801e000419c801901aa15d400a818901620b8c3b184050989006600c8a4d0431006600c8f490c6e3cf406e803c8003009406a81a7035a06e400084d0804b15d4059402388f211ec12b401b8406000c12c8aba801f021c1aa87cb001e0aa44af80328023097c00b400b800e002c0088017003a002c00380c10023004466482e3085d004602680da8017001c00f801b000600447c7800b0796008415d90a3214a203485382e902e6427c10a81db10460fac44890a08037007c003800b0022006c3e5808706aa0aa44af811e804315d40ec82a50271006e00883cb101a006c4f681dc8017000c005800f00220f2c406803b0042429c7c78e991afa06d434e8a00804315d430a800f051a0f2c055880d004600844f68f911f2e23447ca4023824a078c85640218006002c00080210d8e12a411381bd03a2070415d8131002e0714046846305f1008610e8a5b002d004601080110046011c1e580110042008c2ba800f000204440d388bd05da009405e898902c216d422e85b0804b0f2c0088021004615d408881a703aa22f417680ff129e074400084d102fa00942d885250c8a13c433c402581c2027c45088070a56005a011c575001e00040d282a502b6020c42a82850f9204740ab80bc804300442ba8025054a04e40108022804b011c0ec402380a215d41e582a502720aec18a81d50046005c0e0825100f90086021835502f60d9c051811c8023002c4944007803e014c00880070082257c1548e7708be019480d4007812a014c8128053000e27fc80d8a552045001e003800300a6406c0109023015e005c0af82e3203e03a411590251946029c32582291eda012c0448ef3017212843d488e70f4d00860298ca3005a014c07d902500a64074811860d02be407c80d8a5300c1004600f801100a61b4a008c01f0042007c008810b004a003c014c0b70f8d00960128030804f0e9400b4025803e0044085847b00a601a4247401180a60044010879504d100860298c908023)) (q (ReplayFast.packedGroup 2 0x1c00b801300a603ec00591030ede28341cf8471001e014c002903d2072017c28f81f8801f001402986d30ede11c4134810a801700041f1800500a6042c00981d30f8e25043de40078002001401c800100a6274c002c007038200dc00980070016003c07b81a10aea1894093802b000a1d8c421400f86e2) (q (ReplayFast.packedGroup 1 0x60018035001e002c1a58007002e0004002817f02be04aa007c00b000200147e980a90e323f4409a89ff07923b72005c001000a004c0148001000a) (ReplayFast.packedGroup 0 0x6800300120002001c0370332)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29802 : (runProg 6 (evenMask 217) (s29802,get4 s29802 0) p29802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [15] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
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
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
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
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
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
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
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
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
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
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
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
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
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
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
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
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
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
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h57 h68 h75 h89 h115 h118 h121
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u54 := (R u118 Z2734 118)
  have u122 := (R u121 (R u113 (R u89 Z2928 89) 113) 121)
  have u123 := (R u121 (R u113 (R u89 Z2934 89) 113) 121)
  have u125 := (R u121 (R u113 (R u89 Z2937 89) 113) 121)
  have u105 := (R u121 (R u113 (R u89 Z2939 89) 113) 121)
  have good : Claims4 f s29802 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z5036,(R Z7545 u125 125),(R u65 Z20 65)⟩,⟨(R (R Z1094 u81 81) u117 117),Z5844,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R u118 Z1969 118),(R Z6696 u123 123),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z3018,Z7112,Z3018,Z3018⟩⟩,⟨⟨Z300,Z5189,(R Z7684 u125 125),Z300⟩,⟨(R u96 Z1245 96),(R Z6038 u75 75),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2158,(R Z6785 u68 68),Z2158,Z2158⟩,⟨Z3378,(R Z7226 u125 125),Z3378,Z3378⟩⟩,⟨⟨(R u3 Z520 3),Z5383,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R u32 Z1531 32),(R Z6254 u75 75),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2350 48),(R (R Z6873 u68 68) u125 125),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3663,(R (R Z7331 u75 75) u125 125),Z3663,Z3663⟩⟩,⟨⟨(R Z773 u75 75),Z5684,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1751,Z6426,Z1751,Z1751⟩,⟨Z2647,(R Z6999 u123 123),Z2647,Z2647⟩,⟨Z3878,Z7428,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5065,(R Z7594 u122 122),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u118 Z1139 118),Z5867,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2006,(R (R Z6728 u68 68) u122 122),Z2006,Z2006⟩,⟨Z3109,Z7148,Z3109,Z3109⟩⟩,⟨⟨(R Z351 u67 67),Z5248,(R Z7750 u105 105),(R Z351 u67 67)⟩,⟨(R Z1329 u25 25),(R Z6106 u75 75),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2205,(R Z6806 u68 68),Z2205,Z2205⟩,⟨Z3447,(R Z7258 u105 105),Z3447,Z3447⟩⟩,⟨⟨Z621,Z5474,Z621,Z621⟩,⟨(R u32 Z1574 32),(R (R Z6292 u75 75) u125 125),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2388 112),Z6904,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3716,(R (R Z7361 u75 75) u125 125),Z3716,Z3716⟩⟩,⟨⟨Z920,Z5726,Z920,Z920⟩,⟨Z1819,(R Z6466 u105 105),Z1819,Z1819⟩,⟨(R u49 Z2698 49),(R (R Z7020 u105 105) u123 123),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z4779,Z7457,Z4779,Z4779⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5105,Z7619,(R u65 Z227 65)⟩,⟨Z1184,(R Z5958 u68 68),Z1184,Z1184⟩,⟨(R u48 Z2032 48),(R (R Z6747 u68 68) u125 125),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3182 u54 54),(R Z7175 u75 75),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u89 (R u65 Z440 65) 89),Z5288,(R (R Z7779 u105 105) u122 122),(R u89 (R u65 Z440 65) 89)⟩,⟨(R u32 Z1420 32),Z6148,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2260 48),(R (R Z6826 u68 68) u122 122),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3515,(R (R Z7290 u122 122) u123 123),Z3515,Z3515⟩⟩,⟨⟨Z666,Z5560,Z666,Z666⟩,⟨(R u96 Z1608 96),Z6336,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2431 112),(R (R Z6929 u75 75) u122 122),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3794,(R (R (R Z7380 u75 75) u105 105) u122 122),Z3794,Z3794⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5751,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R Z1866 u68 68),(R Z6568 u125 125),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2807,(R Z7058 u75 75),Z2807,Z2807⟩,⟨Z4884,(R (R Z7486 u122 122) u123 123),Z4884,Z4884⟩⟩⟩,⟨⟨⟨Z282,Z5145,(R Z7659 u125 125),Z282⟩,⟨(R u32 Z1203 32),(R Z5994 u68 68),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2073 112),(R (R Z6766 u68 68) u75 75),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7195 u105 105),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z497,Z5338,(R Z7813 u123 123),Z497⟩,⟨Z1475,Z6196,Z1475,Z1475⟩,⟨Z2310,(R (R Z6854 u68 68) u123 123),Z2310,Z2310⟩,⟨Z3617,(R Z7310 u75 75),Z3617,Z3617⟩⟩,⟨⟨Z707,Z5585,Z707,Z707⟩,⟨(R u96 Z1649 96),Z6388,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2475 112),Z6959,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3856,(R Z7404 u105 105),Z3856,Z3856⟩⟩,⟨⟨(R Z1039 u68 68),Z5787,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R (R Z1923 u97 97) u117 117),Z6606,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R Z2866 u54 54),(R Z7081 u125 125),(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨Z4940,(R Z7510 u123 123),Z4940,Z4940⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5050,(R Z7561 u122 122),(R u65 Z66 65)⟩,⟨Z1101,Z5852,Z1101,Z1101⟩,⟨Z1978,(R (R Z6712 u123 123) u125 125),Z1978,Z1978⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7117 u125 125),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z309,Z5197,Z7733,Z309⟩,⟨(R u121 (R u89 Z1284 89) 121),Z6048,(R u121 (R u89 Z1284 89) 121),(R u121 (R u89 Z1284 89) 121)⟩,⟨Z2180,(R (R Z6790 u68 68) u122 122),Z2180,Z2180⟩,⟨Z3397,(R Z7231 u105 105),Z3397,Z3397⟩⟩,⟨⟨(R u3 Z530 3),Z5397,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R u32 Z1535 32),(R Z6260 u75 75),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2360 48),(R (R (R Z6881 u68 68) u122 122) u123 123),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3672,(R (R Z7336 u75 75) u105 105),Z3672,Z3672⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5700,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1761 u97 97) u114 114),Z6435,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨Z2671,Z7003,Z2671,Z2671⟩,⟨Z3885,(R Z7433 u125 125),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z5069,(R Z7598 u105 105),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1152,Z5871,Z1152,Z1152⟩,⟨Z2014,(R Z6733 u68 68),Z2014,Z2014⟩,⟨Z3119,(R Z7152 u105 105),Z3119,Z3119⟩⟩,⟨⟨Z359,Z5260,(R Z7764 u123 123),Z359⟩,⟨(R u89 Z1341 89),Z6118,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R (R Z2237 u75 75) u105 105),(R (R Z6811 u68 68) u105 105),(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨Z3456,(R Z7263 u123 123),Z3456,Z3456⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5505,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1580 32),Z6302,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2403 48),Z6911,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3760,(R Z7366 u75 75),Z3760,Z3760⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5738,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1828,Z6480,Z1828,Z1828⟩,⟨(R u118 Z2775 118),(R (R Z7035 u122 122) u125 125),(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z4825,Z7464,Z4825,Z4825⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5120,Z7644,(R u65 Z237 65)⟩,⟨Z1188,(R Z5964 u68 68),Z1188,Z1188⟩,⟨(R u48 Z2041 48),(R Z6752 u68 68),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3211,(R Z7180 u75 75),Z3211,Z3211⟩⟩,⟨⟨Z472,Z5303,(R Z7791 u122 122),Z472⟩,⟨(R u32 Z1431 32),(R Z6164 u123 123),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2274 112),(R Z6840 u68 68),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3525,(R Z7295 u75 75),Z3525,Z3525⟩⟩,⟨⟨Z670,Z5564,Z670,Z670⟩,⟨(R u32 Z1632 32),(R Z6344 u123 123),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2435 112),Z6934,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3823,(R (R Z7386 u75 75) u123 123),Z3823,Z3823⟩⟩,⟨⟨Z999,Z5767,Z999,Z999⟩,⟨(R Z1870 u68 68),Z6572,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2821,(R Z7062 u75 75),Z2821,Z2821⟩,⟨Z4900,Z7491,Z4900,Z4900⟩⟩⟩,⟨⟨⟨Z286,Z5156,(R Z7664 u122 122),Z286⟩,⟨(R u32 Z1215 32),(R Z6000 u68 68),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6771 u68 68) u75 75),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7200 u123 123),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z502,Z5359,(R (R Z7829 u105 105) u125 125),Z502⟩,⟨Z1486,(R Z6208 u105 105),Z1486,Z1486⟩,⟨Z2314,(R Z6859 u68 68),Z2314,Z2314⟩,⟨Z3632,(R Z7316 u75 75),Z3632,Z3632⟩⟩,⟨⟨Z721,Z5612,Z721,Z721⟩,⟨(R u96 Z1653 96),Z6402,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2479 112),(R Z6969 u123 123),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3862,(R Z7410 u125 125),Z3862,Z3862⟩⟩,⟨⟨Z1044,Z5824,Z1044,Z1044⟩,⟨(R Z1948 u54 54),(R Z6624 u123 123),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 Z2878 118),Z7091,(R u118 Z2878 118),(R u118 Z2878 118)⟩,⟨Z4969,Z7527,Z4969,Z4969⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z5057,Z7569,(R u65 Z70 65)⟩,⟨Z1126,Z5859,Z1126,Z1126⟩,⟨Z1990,(R Z6716 u68 68),Z1990,Z1990⟩,⟨Z3077,(R Z7135 u123 123),Z3077,Z3077⟩⟩,⟨⟨Z320,Z5211,(R Z7739 u123 123),Z320⟩,⟨(R u121 (R u89 Z1293 89) 121),Z6080,(R u121 (R u89 Z1293 89) 121),(R u121 (R u89 Z1293 89) 121)⟩,⟨(R (R Z2186 u105 105) u122 122),(R Z6796 u68 68),(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,⟨Z3420,(R Z7236 u123 123),Z3420,Z3420⟩⟩,⟨⟨Z588,Z5414,Z588,Z588⟩,⟨(R u96 Z1549 96),(R (R Z6268 u75 75) u105 105),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2364 48),Z6893,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3697,(R (R Z7341 u75 75) u123 123),Z3697,Z3697⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5706,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u3 Z1774 3),(R Z6444 u123 123),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z7008 u125 125),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z4745,Z7447,Z4745,Z4745⟩⟩⟩,⟨⟨⟨(R u3 Z150 3),Z5077,(R Z7605 u105 105),(R u3 Z150 3)⟩,⟨Z1164,Z5895,Z1164,Z1164⟩,⟨Z2018,(R Z6738 u68 68),Z2018,Z2018⟩,⟨(R Z3126 u57 57),(R Z7167 u122 122),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z377,Z5264,(R Z7769 u105 105),Z377⟩,⟨Z1360,Z6130,Z1360,Z1360⟩,⟨(R (R (R Z2241 u75 75) u105 105) u123 123),(R (R Z6816 u68 68) u123 123),(R (R (R Z2241 u75 75) u105 105) u123 123),(R (R (R Z2241 u75 75) u105 105) u123 123)⟩,⟨Z3488,Z7268,Z3488,Z3488⟩⟩,⟨⟨Z652,Z5534,Z652,Z652⟩,⟨(R u96 Z1600 96),Z6316,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2407 48),(R Z6918 u75 75),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3764,(R (R Z7370 u75 75) u105 105),Z3764,Z3764⟩⟩,⟨⟨Z941,Z5743,Z941,Z941⟩,⟨Z1844,(R Z6490 u125 125),Z1844,Z1844⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),Z7049,(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,⟨Z4857,(R (R Z7472 u105 105) u123 123),Z4857,Z4857⟩⟩⟩,⟨⟨⟨Z247,Z5133,(R Z7649 u122 122),Z247⟩,⟨Z1192,(R Z5972 u68 68),Z1192,Z1192⟩,⟨(R u48 Z2050 48),(R (R Z6757 u68 68) u105 105),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3236,(R (R Z7186 u75 75) u123 123),Z3236,Z3236⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5308,(R (R Z7795 u122 122) u125 125),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1445 96),(R Z6172 u75 75),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2281 112),(R (R Z6845 u68 68) u122 122),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3534,(R (R Z7300 u75 75) u105 105),Z3534,Z3534⟩⟩,⟨⟨Z679,Z5571,Z679,Z679⟩,⟨(R u32 Z1640 32),Z6356,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2458 48),Z6942,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3830,(R (R Z7394 u75 75) u125 125),Z3830,Z3830⟩⟩,⟨⟨Z1016,Z5778,Z1016,Z1016⟩,⟨(R (R Z1897 u5 5) u33 33),Z6588,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z7067 u75 75) u125 125),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,⟨Z4910,(R Z7499 u123 123),Z4910,Z4910⟩⟩⟩,⟨⟨⟨Z292,Z5172,(R Z7669 u105 105),Z292⟩,⟨(R u96 Z1229 96),(R Z6014 u68 68),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2136,(R (R (R Z6776 u68 68) u75 75) u122 122),Z2136,Z2136⟩,⟨Z3328,Z7206,Z3328,Z3328⟩⟩,⟨⟨Z507,Z5368,Z507,Z507⟩,⟨(R u89 Z1503 89),(R Z6230 u125 125),(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R (R Z2342 u105 105) u125 125),(R (R Z6863 u68 68) u105 105),(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,⟨Z3641,(R Z7320 u75 75),Z3641,Z3641⟩⟩,⟨⟨Z737,Z5651,Z737,Z737⟩,⟨(R u96 Z1657 96),Z6414,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2483 112),Z6976,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3869,Z7415,Z3869,Z3869⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5831,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1955,(R (R Z6644 u105 105) u122 122),Z1955,Z1955⟩,⟨Z2959,Z7097,Z2959,Z2959⟩,⟨Z5001,Z7531,Z5001,Z5001⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z5061,Z7589,(R u3 (R u1 Z90 1) 3)⟩,⟨(R u118 Z1131 118),Z5863,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1996,(R Z6723 u68 68),Z1996,Z1996⟩,⟨(R Z3103 u123 123),(R Z7142 u122 122),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z346,Z5227,(R Z7745 u122 122),Z346⟩,⟨Z1307,(R Z6096 u123 123),Z1307,Z1307⟩,⟨Z2192,(R Z6802 u68 68),Z2192,Z2192⟩,⟨Z3437,(R Z7250 u105 105),Z3437,Z3437⟩⟩,⟨⟨(R Z614 u75 75),Z5423,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1559 96),(R (R Z6282 u75 75) u122 122),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2378 112),(R Z6898 u122 122),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3704,(R (R Z7355 u75 75) u105 105),Z3704,Z3704⟩⟩,⟨⟨Z883,Z5714,Z883,Z883⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z6456,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R Z2679 u115 115),(R Z7015 u125 125),(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z4761,(R Z7452 u125 125),Z4761,Z4761⟩⟩⟩,⟨⟨⟨Z161,Z5095,(R Z7612 u105 105),Z161⟩,⟨Z1177,(R Z5953 u68 68),Z1177,Z1177⟩,⟨Z2024,(R Z6742 u68 68),Z2024,Z2024⟩,⟨Z3158,(R (R Z7171 u122 122) u125 125),Z3158,Z3158⟩⟩,⟨⟨(R Z401 u68 68),Z5270,(R Z7774 u123 123),(R Z401 u68 68)⟩,⟨(R u89 Z1388 89),Z6138,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u48 Z2253 48),(R Z6821 u68 68),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3496,Z7279,Z3496,Z3496⟩⟩,⟨⟨Z659,Z5543,Z659,Z659⟩,⟨(R u96 Z1604 96),(R Z6324 u105 105),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2411 48),(R Z6923 u75 75),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3771,(R (R Z7375 u75 75) u123 123),Z3771,Z3771⟩⟩,⟨⟨Z967,Z5747,Z967,Z967⟩,⟨Z1850,Z6548,Z1850,Z1850⟩,⟨Z2787,(R Z7053 u75 75),Z2787,Z2787⟩,⟨Z4867,(R Z7478 u125 125),Z4867,Z4867⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5140,(R Z7653 u105 105),(R (R Z269 u2 2) u5 5)⟩,⟨Z1197,(R Z5982 u68 68),Z1197,Z1197⟩,⟨(R u112 Z2065 112),(R (R Z6762 u68 68) u123 123),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3261 u125 125),Z7190,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z489,Z5330,(R (R Z7801 u105 105) u123 123),Z489⟩,⟨(R u96 Z1452 96),Z6186,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2301,(R (R Z6849 u68 68) u105 105),Z2301,Z2301⟩,⟨Z3613,(R (R Z7305 u75 75) u123 123),Z3613,Z3613⟩⟩,⟨⟨Z695,Z5580,Z695,Z695⟩,⟨(R u96 Z1645 96),(R Z6376 u105 105),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2471 48),Z6946,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3848,Z7398,Z3848,Z3848⟩⟩,⟨⟨Z1030,Z5782,Z1030,Z1030⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6598 u125 125),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z7075 u105 105),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,⟨Z4926,Z7504,Z4926,Z4926⟩⟩⟩,⟨⟨⟨Z296,Z5184,Z7674,Z296⟩,⟨(R u96 Z1238 96),(R (R Z6026 u68 68) u125 125),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2144,(R Z6780 u68 68),Z2144,Z2144⟩,⟨Z3337,Z7218,Z3337,Z3337⟩⟩,⟨⟨Z511,Z5374,Z511,Z511⟩,⟨(R u32 Z1520 32),(R Z6242 u75 75),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R (R Z2346 u105 105) u125 125),(R (R (R Z6868 u68 68) u105 105) u125 125),(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,⟨Z3654,(R (R Z7325 u75 75) u105 105),Z3654,Z3654⟩⟩,⟨⟨Z748,Z5668,Z748,Z748⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6421 u105 105),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z6992,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3874,Z7424,Z3874,Z3874⟩⟩,⟨⟨(R Z1089 u81 81),Z5836,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u118 Z1960 118),(R Z6664 u122 122),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7108,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z5014,(R Z7538 u125 125),Z5014,Z5014⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5037,(R Z7548 u105 105),(R u65 Z21 65)⟩,⟨Z1095,Z5846,Z1095,Z1095⟩,⟨(R u118 Z1970 118),(R Z6700 u125 125),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7114,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u3 Z305 3),Z5191,(R (R Z7685 u122 122) u123 123),(R u3 Z305 3)⟩,⟨(R u96 Z1247 96),(R Z6040 u75 75),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2159,(R (R Z6786 u68 68) u105 105),Z2159,Z2159⟩,⟨Z3392,Z7228,Z3392,Z3392⟩⟩,⟨⟨(R u3 Z521 3),Z5391,(R u3 Z521 3),(R u3 Z521 3)⟩,⟨(R u32 Z1532 32),(R Z6257 u75 75),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2351 48),(R (R Z6878 u68 68) u122 122),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3665,(R Z7333 u75 75),Z3665,Z3665⟩⟩,⟨⟨Z774,Z5687,Z774,Z774⟩,⟨Z1753,Z6428,Z1753,Z1753⟩,⟨Z2648,(R Z7000 u125 125),Z2648,Z2648⟩,⟨Z3879,Z7430,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5066,(R Z7595 u123 123),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u118 Z1140 118),Z5868,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2007,(R (R Z6729 u68 68) u123 123),Z2007,Z2007⟩,⟨Z3113,(R Z7149 u122 122),Z3113,Z3113⟩⟩,⟨⟨(R Z352 u67 67),Z5253,(R (R Z7751 u105 105) u122 122),(R Z352 u67 67)⟩,⟨(R u89 Z1335 89),(R Z6108 u75 75),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2209,(R Z6808 u68 68),Z2209,Z2209⟩,⟨Z3452,Z7259,Z3452,Z3452⟩⟩,⟨⟨Z622,Z5484,Z622,Z622⟩,⟨(R u32 Z1575 32),Z6294,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2389 112),Z6905,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3756,(R Z7362 u75 75),Z3756,Z3756⟩⟩,⟨⟨Z921,Z5727,Z921,Z921⟩,⟨Z1821,(R Z6468 u105 105),Z1821,Z1821⟩,⟨(R u49 Z2699 49),(R (R Z7021 u105 105) u125 125),(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z4792,(R Z7458 u122 122),Z4792,Z4792⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5110,(R Z7629 u125 125),(R u65 Z231 65)⟩,⟨Z1185,(R Z5961 u68 68),Z1185,Z1185⟩,⟨(R u48 Z2035 48),(R (R Z6748 u68 68) u75 75),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z3184 u54 54),(R Z7176 u75 75),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z5291,(R (R Z7780 u105 105) u123 123),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u32 Z1424 32),Z6156,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2261 48),(R (R Z6827 u68 68) u123 123),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3521,(R (R Z7291 u122 122) u125 125),Z3521,Z3521⟩⟩,⟨⟨Z667,Z5561,Z667,Z667⟩,⟨(R u32 Z1627 32),(R Z6338 u122 122),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2432 112),(R (R Z6930 u75 75) u123 123),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3799,(R (R (R Z7381 u75 75) u105 105) u123 123),Z3799,Z3799⟩⟩,⟨⟨Z989,Z5752,Z989,Z989⟩,⟨(R Z1867 u68 68),Z6569,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R Z2809 u51 51),(R Z7059 u75 75),(R Z2809 u51 51),(R Z2809 u51 51)⟩,⟨Z4888,(R (R Z7487 u122 122) u125 125),Z4888,Z4888⟩⟩⟩,⟨⟨⟨Z283,Z5146,(R Z7660 u105 105),Z283⟩,⟨(R u32 Z1206 32),(R Z5996 u68 68),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2074 112),(R (R Z6767 u68 68) u75 75),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7196,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z498,Z5339,(R Z7814 u125 125),Z498⟩,⟨Z1480,Z6198,Z1480,Z1480⟩,⟨Z2311,(R (R Z6855 u68 68) u125 125),Z2311,Z2311⟩,⟨Z3618,(R Z7311 u75 75),Z3618,Z3618⟩⟩,⟨⟨Z714,Z5586,Z714,Z714⟩,⟨(R u96 Z1650 96),(R Z6392 u122 122),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2476 112),Z6961,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3859,Z7405,Z3859,Z3859⟩⟩,⟨⟨(R Z1040 u68 68),Z5788,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1924,Z6608,Z1924,Z1924⟩,⟨(R u118 Z2867 118),Z7083,(R u118 Z2867 118),(R u118 Z2867 118)⟩,⟨Z4942,(R Z7511 u125 125),Z4942,Z4942⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5053,(R Z7563 u125 125),(R u65 Z67 65)⟩,⟨(R Z1119 u54 54),Z5854,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1980,(R Z6713 u68 68),Z1980,Z1980⟩,⟨Z3052,Z7129,Z3052,Z3052⟩⟩,⟨⟨Z310,Z5198,(R Z7734 u105 105),Z310⟩,⟨(R u121 (R u89 Z1287 89) 121),Z6050,(R u121 (R u89 Z1287 89) 121),(R u121 (R u89 Z1287 89) 121)⟩,⟨(R (R Z2183 u105 105) u122 122),(R (R Z6791 u68 68) u123 123),(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,⟨Z3399,Z7232,Z3399,Z3399⟩⟩,⟨⟨Z531,Z5408,Z531,Z531⟩,⟨(R u96 Z1546 96),(R Z6262 u75 75),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2361 48),(R (R (R Z6882 u68 68) u122 122) u125 125),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3675,(R Z7337 u75 75),Z3675,Z3675⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5701,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1762 u97 97) u114 114),Z6436,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨Z2672,Z7005,Z2672,Z2672⟩,⟨Z3886,Z7444,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z5070,Z7601,(R u3 Z146 3)⟩,⟨Z1160,Z5872,Z1160,Z1160⟩,⟨Z2015,(R Z6734 u68 68),Z2015,Z2015⟩,⟨Z3120,(R (R Z7155 u105 105) u122 122),Z3120,Z3120⟩⟩,⟨⟨Z365,Z5261,(R Z7765 u125 125),Z365⟩,⟨Z1347,Z6120,Z1347,Z1347⟩,⟨(R (R (R Z2238 u75 75) u105 105) u123 123),(R Z6812 u68 68),(R (R (R Z2238 u75 75) u105 105) u123 123),(R (R (R Z2238 u75 75) u105 105) u123 123)⟩,⟨Z3458,(R Z7264 u125 125),Z3458,Z3458⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5508,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1581 32),Z6304,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2404 48),(R Z6914 u122 122),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3761,(R (R Z7367 u75 75) u122 122),Z3761,Z3761⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5740,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1834,(R Z6484 u122 122),Z1834,Z1834⟩,⟨(R u118 Z2776 118),(R Z7037 u75 75),(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z4831,(R Z7465 u122 122),Z4831,Z4831⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5122,(R Z7645 u105 105),(R u65 Z238 65)⟩,⟨Z1189,(R (R Z5966 u68 68) u75 75),Z1189,Z1189⟩,⟨(R u48 Z2045 48),(R Z6754 u68 68),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3222,(R (R Z7181 u75 75) u105 105),Z3222,Z3222⟩⟩,⟨⟨Z475,Z5304,(R Z7792 u123 123),Z475⟩,⟨(R u32 Z1432 32),(R Z6166 u125 125),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2275 112),(R (R Z6841 u68 68) u105 105),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3528,(R Z7297 u75 75),Z3528,Z3528⟩⟩,⟨⟨Z671,Z5565,Z671,Z671⟩,⟨(R u32 Z1633 32),(R Z6346 u125 125),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2436 112),Z6937,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3827,(R (R Z7387 u75 75) u125 125),Z3827,Z3827⟩⟩,⟨⟨Z1005,Z5768,Z1005,Z1005⟩,⟨Z1871,(R Z6574 u105 105),Z1871,Z1871⟩,⟨Z2822,(R Z7064 u75 75),Z2822,Z2822⟩,⟨Z4902,Z7492,Z4902,Z4902⟩⟩⟩,⟨⟨⟨Z289,Z5158,(R Z7665 u123 123),Z289⟩,⟨(R u32 Z1218 32),(R (R Z6004 u68 68) u105 105),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z6772 u68 68) u75 75) u105 105),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7201 u125 125),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z504,Z5360,(R Z7839 u125 125),Z504⟩,⟨(R u89 Z1497 89),Z6212,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2315,(R (R Z6860 u68 68) u122 122),Z2315,Z2315⟩,⟨Z3635,(R (R Z7317 u75 75) u122 122),Z3635,Z3635⟩⟩,⟨⟨Z723,Z5616,Z723,Z723⟩,⟨(R u96 Z1654 96),Z6404,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2480 112),(R Z6970 u125 125),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3864,Z7411,Z3864,Z3864⟩⟩,⟨⟨(R Z1064 u17 17),Z5825,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨(R Z1950 u54 54),(R Z6628 u125 125),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 Z2879 118),(R Z7093 u123 123),(R u118 Z2879 118),(R u118 Z2879 118)⟩,⟨Z4981,(R Z7528 u122 122),Z4981,Z4981⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5058,(R Z7571 u105 105),(R u65 Z71 65)⟩,⟨Z1127,Z5860,Z1127,Z1127⟩,⟨Z1991,(R Z6719 u68 68),Z1991,Z1991⟩,⟨Z3078,(R Z7136 u125 125),Z3078,Z3078⟩⟩,⟨⟨Z336,Z5217,(R Z7740 u125 125),Z336⟩,⟨(R u121 (R u89 Z1296 89) 121),Z6088,(R u121 (R u89 Z1296 89) 121),(R u121 (R u89 Z1296 89) 121)⟩,⟨(R (R Z2187 u105 105) u122 122),(R Z6797 u68 68),(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,⟨Z3432,(R Z7237 u125 125),Z3432,Z3432⟩⟩,⟨⟨Z590,Z5415,Z590,Z590⟩,⟨(R u96 Z1556 96),(R Z6272 u75 75),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2375 112),(R Z6894 u105 105),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3699,(R (R Z7342 u75 75) u125 125),Z3699,Z3699⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5707,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u3 Z1783 3),(R Z6446 u125 125),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R (R Z2676 u114 114) u115 115),(R Z7009 u105 105),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z4751,Z7449,Z4751,Z4751⟩⟩⟩,⟨⟨⟨Z158,Z5078,Z7608,Z158⟩,⟨Z1167,Z5930,Z1167,Z1167⟩,⟨Z2019,(R Z6739 u68 68),Z2019,Z2019⟩,⟨(R Z3127 u57 57),(R Z7168 u123 123),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z378,Z5265,Z7770,Z378⟩,⟨Z1369,Z6132,Z1369,Z1369⟩,⟨(R u48 Z2243 48),(R (R Z6817 u68 68) u125 125),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3489,(R Z7269 u122 122),Z3489,Z3489⟩⟩,⟨⟨Z654,Z5537,Z654,Z654⟩,⟨(R u96 Z1601 96),Z6318,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2408 48),(R Z6919 u75 75),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3765,(R Z7371 u75 75),Z3765,Z3765⟩⟩,⟨⟨(R u3 Z942 3),Z5744,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1845,(R Z6492 u125 125),Z1845,Z1845⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),(R Z7050 u122 122),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩,⟨Z4858,Z7475,Z4858,Z4858⟩⟩⟩,⟨⟨⟨Z261,Z5137,(R Z7650 u123 123),Z261⟩,⟨Z1193,(R Z5974 u68 68),Z1193,Z1193⟩,⟨(R u112 Z2058 112),(R Z6758 u68 68),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3258 u123 123) u125 125),(R (R Z7187 u75 75) u125 125),(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5309,(R (R Z7796 u123 123) u125 125),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1446 96),Z6176,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2285 112),(R (R Z6846 u68 68) u123 123),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3536,(R Z7301 u75 75),Z3536,Z3536⟩⟩,⟨⟨Z680,Z5572,Z680,Z680⟩,⟨(R u32 Z1642 32),Z6364,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2461 48),(R Z6943 u122 122),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3831,(R (R (R Z7395 u75 75) u122 122) u123 123),Z3831,Z3831⟩⟩,⟨⟨Z1017,Z5779,Z1017,Z1017⟩,⟨Z1899,(R Z6592 u122 122),Z1899,Z1899⟩,⟨(R (R Z2835 u115 115) u117 117),Z7072,(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z4911,(R Z7500 u125 125),Z4911,Z4911⟩⟩⟩,⟨⟨⟨Z293,Z5176,(R (R Z7670 u105 105) u122 122),Z293⟩,⟨(R u96 Z1232 96),(R Z6016 u68 68),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2139,(R (R (R Z6777 u68 68) u75 75) u123 123),Z2139,Z2139⟩,⟨Z3331,(R Z7214 u125 125),Z3331,Z3331⟩⟩,⟨⟨Z508,Z5369,Z508,Z508⟩,⟨(R u89 Z1504 89),(R Z6234 u75 75),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R Z2343 u105 105),(R (R Z6865 u68 68) u105 105),(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3644,(R Z7322 u75 75),Z3644,Z3644⟩⟩,⟨⟨Z738,Z5652,Z738,Z738⟩,⟨(R u96 Z1658 96),Z6416,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2484 112),(R Z6979 u122 122),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3870,(R Z7416 u105 105),Z3870,Z3870⟩⟩,⟨⟨Z1070,Z5832,Z1070,Z1070⟩,⟨(R u118 Z1956 118),(R (R Z6648 u105 105) u123 123),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2962,Z7098,Z2962,Z2962⟩,⟨Z5007,(R Z7532 u105 105),Z5007,Z5007⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z5062,(R Z7590 u105 105),(R u3 (R u1 Z91 1) 3)⟩,⟨Z1133,Z5864,Z1133,Z1133⟩,⟨Z1997,(R (R Z6724 u68 68) u105 105),Z1997,Z1997⟩,⟨(R Z3104 u122 122),(R Z7143 u123 123),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R Z347 u67 67),Z5230,(R Z7746 u123 123),(R Z347 u67 67)⟩,⟨Z1321,(R Z6098 u125 125),Z1321,Z1321⟩,⟨Z2201,(R (R Z6803 u68 68) u122 122),Z2201,Z2201⟩,⟨Z3439,(R Z7254 u122 122),Z3439,Z3439⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z5427,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨(R u96 Z1560 96),(R (R Z6284 u75 75) u122 122),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2385 112),(R Z6899 u123 123),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3706,(R Z7358 u75 75),Z3706,Z3706⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5715,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6458,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u49 Z2692 49),(R Z7016 u105 105),(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z4763,Z7453,Z4763,Z4763⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5097,(R (R Z7615 u105 105) u122 122),(R u65 Z221 65)⟩,⟨Z1178,(R Z5954 u68 68),Z1178,Z1178⟩,⟨Z2025,(R Z6744 u68 68),Z2025,Z2025⟩,⟨Z3164,(R (R Z7172 u123 123) u125 125),Z3164,Z3164⟩⟩,⟨⟨(R Z404 u68 68),Z5272,(R Z7775 u125 125),(R Z404 u68 68)⟩,⟨(R u89 Z1397 89),Z6140,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u48 Z2254 48),(R (R Z6822 u68 68) u105 105),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3500,(R Z7282 u125 125),Z3500,Z3500⟩⟩,⟨⟨Z663,Z5547,Z663,Z663⟩,⟨(R u96 Z1605 96),Z6326,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2428 112),(R Z6924 u75 75),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3773,(R (R Z7376 u75 75) u125 125),Z3773,Z3773⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5748,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1856,Z6556,Z1856,Z1856⟩,⟨Z2795,(R Z7054 u75 75),Z2795,Z2795⟩,⟨Z4869,(R Z7483 u122 122),Z4869,Z4869⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5141,Z7656,(R (R Z270 u2 2) u5 5)⟩,⟨Z1198,(R Z5984 u68 68),Z1198,Z1198⟩,⟨(R u112 Z2067 112),(R (R Z6763 u68 68) u125 125),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3264,Z7192,Z3264,Z3264⟩⟩,⟨⟨Z491,Z5335,(R (R Z7802 u105 105) u125 125),Z491⟩,⟨(R u96 Z1456 96),Z6188,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2303,(R Z6850 u68 68),Z2303,Z2303⟩,⟨Z3614,(R (R Z7306 u75 75) u125 125),Z3614,Z3614⟩⟩,⟨⟨Z697,Z5581,Z697,Z697⟩,⟨(R u96 Z1646 96),Z6378,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2472 112),Z6947,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3852,Z7401,Z3852,Z3852⟩⟩,⟨⟨(R Z1036 u68 68),Z5784,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R Z1919 u97 97),(R Z6600 u125 125),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2840,Z7078,Z2840,Z2840⟩,⟨Z4927,(R Z7505 u105 105),Z4927,Z4927⟩⟩⟩,⟨⟨⟨Z297,Z5185,(R Z7677 u125 125),Z297⟩,⟨(R u96 Z1241 96),(R (R Z6028 u68 68) u125 125),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2145,(R Z6781 u68 68),Z2145,Z2145⟩,⟨Z3339,Z7219,Z3339,Z3339⟩⟩,⟨⟨(R u3 Z517 3),Z5375,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u32 Z1521 32),(R Z6244 u75 75),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R (R Z2347 u105 105) u125 125),(R Z6870 u68 68),(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,⟨Z3658,(R Z7328 u75 75),Z3658,Z3658⟩⟩,⟨⟨Z764,Z5669,Z764,Z764⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6422 u105 105),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2628,Z6993,Z2628,Z2628⟩,⟨Z3875,Z7425,Z3875,Z3875⟩⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z5837,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R u118 Z1962 118),(R Z6668 u123 123),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z3005,Z7109,Z3005,Z3005⟩,⟨Z5024,(R Z7539 u105 105),Z5024,Z5024⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5046,(R (R Z7550 u105 105) u123 123),(R u65 Z28 65)⟩,⟨Z1096,Z5849,Z1096,Z1096⟩,⟨Z1972,(R (R Z6704 u122 122) u123 123),Z1972,Z1972⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7115 u122 122),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u3 Z306 3),Z5192,(R (R Z7686 u122 122) u125 125),(R u3 Z306 3)⟩,⟨(R u89 Z1281 89),Z6044,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2162,(R Z6787 u68 68),Z2162,Z2162⟩,⟨Z3394,Z7229,Z3394,Z3394⟩⟩,⟨⟨Z522,Z5393,Z522,Z522⟩,⟨(R u32 Z1533 32),(R Z6258 u75 75),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2352 48),(R (R Z6879 u68 68) u123 123),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3668,(R Z7334 u75 75),Z3668,Z3668⟩⟩,⟨⟨(R Z775 u75 75),Z5692,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1756,Z6433,Z1756,Z1756⟩,⟨(R (R Z2651 u50 50) u51 51),Z7001,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3880,(R Z7431 u122 122),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z5067,(R Z7596 u125 125),(R u3 (R u1 Z102 1) 3)⟩,⟨Z1142,Z5869,Z1142,Z1142⟩,⟨Z2009,(R (R Z6730 u68 68) u125 125),Z2009,Z2009⟩,⟨Z3114,(R Z7150 u123 123),Z3114,Z3114⟩⟩,⟨⟨Z353,Z5258,(R (R Z7752 u105 105) u123 123),Z353⟩,⟨(R u89 Z1338 89),Z6110,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2214,(R Z6809 u68 68),Z2214,Z2214⟩,⟨Z3454,Z7261,Z3454,Z3454⟩⟩,⟨⟨Z628,Z5487,Z628,Z628⟩,⟨(R u32 Z1576 32),Z6298,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2390 112),Z6909,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3758,(R (R Z7363 u75 75) u105 105),Z3758,Z3758⟩⟩,⟨⟨Z923,Z5732,Z923,Z923⟩,⟨Z1822,Z6472,Z1822,Z1822⟩,⟨(R u49 Z2700 49),(R Z7026 u125 125),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z4798,(R Z7459 u123 123),Z4798,Z4798⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5114,(R (R Z7632 u123 123) u125 125),(R u65 Z232 65)⟩,⟨Z1186,(R Z5962 u68 68),Z1186,Z1186⟩,⟨(R u48 Z2038 48),(R Z6749 u68 68),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u118 Z3204 118),(R Z7178 u75 75),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨Z459,Z5293,(R (R Z7781 u105 105) u125 125),Z459⟩,⟨(R u32 Z1426 32),(R Z6158 u122 122),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2269 112),(R (R Z6828 u68 68) u125 125),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3522,(R Z7293 u75 75),Z3522,Z3522⟩⟩,⟨⟨Z668,Z5562,Z668,Z668⟩,⟨(R u32 Z1628 32),(R Z6340 u122 122),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2433 112),(R (R Z6931 u75 75) u125 125),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3820,(R (R (R Z7382 u75 75) u105 105) u125 125),Z3820,Z3820⟩⟩,⟨⟨Z992,Z5764,Z992,Z992⟩,⟨(R Z1868 u68 68),Z6570,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R Z2810 u51 51),(R Z7060 u75 75),(R Z2810 u51 51),(R Z2810 u51 51)⟩,⟨Z4896,(R (R Z7488 u123 123) u125 125),Z4896,Z4896⟩⟩⟩,⟨⟨⟨Z284,Z5147,Z7661,Z284⟩,⟨(R u32 Z1209 32),(R Z5998 u68 68),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2076 112),(R (R Z6769 u68 68) u75 75),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7198,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z499,Z5353,(R (R Z7816 u122 122) u125 125),Z499⟩,⟨Z1481,Z6200,Z1481,Z1481⟩,⟨Z2312,(R (R Z6856 u68 68) u105 105),Z2312,Z2312⟩,⟨Z3619,(R Z7312 u75 75),Z3619,Z3619⟩⟩,⟨⟨Z718,Z5597,Z718,Z718⟩,⟨(R u96 Z1651 96),(R Z6398 u125 125),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2477 112),Z6962,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3860,(R Z7408 u122 122),Z3860,Z3860⟩⟩,⟨⟨(R Z1041 u68 68),Z5816,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1925,Z6616,Z1925,Z1925⟩,⟨(R u118 Z2869 118),Z7087,(R u118 Z2869 118),(R u118 Z2869 118)⟩,⟨Z4945,Z7522,Z4945,Z4945⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5055,(R (R Z7566 u123 123) u125 125),(R u65 Z68 65)⟩,⟨(R Z1121 u54 54),Z5855,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1988,(R Z6714 u68 68),Z1988,Z1988⟩,⟨Z3054,(R Z7130 u105 105),Z3054,Z3054⟩⟩,⟨⟨(R u3 Z317 3),Z5202,Z7737,(R u3 Z317 3)⟩,⟨(R u121 (R u89 Z1290 89) 121),Z6054,(R u121 (R u89 Z1290 89) 121),(R u121 (R u89 Z1290 89) 121)⟩,⟨(R Z2184 u105 105),(R (R Z6792 u68 68) u125 125),(R Z2184 u105 105),(R Z2184 u105 105)⟩,⟨Z3412,Z7234,Z3412,Z3412⟩⟩,⟨⟨Z565,Z5410,Z565,Z565⟩,⟨(R u96 Z1547 96),(R Z6264 u75 75),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2362 48),(R (R (R Z6883 u68 68) u123 123) u125 125),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3677,(R Z7339 u75 75),Z3677,Z3677⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5702,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1763 u97 97) u114 114),(R Z6438 u122 122),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨Z2673,(R Z7006 u122 122),Z2673,Z2673⟩,⟨Z4741,Z7445,Z4741,Z4741⟩⟩⟩,⟨⟨⟨(R u3 Z147 3),Z5071,(R Z7603 u123 123),(R u3 Z147 3)⟩,⟨Z1161,(R Z5875 u68 68),Z1161,Z1161⟩,⟨Z2016,(R Z6735 u68 68),Z2016,Z2016⟩,⟨Z3121,(R (R Z7156 u105 105) u123 123),Z3121,Z3121⟩⟩,⟨⟨Z366,Z5262,(R (R Z7767 u122 122) u125 125),Z366⟩,⟨Z1350,Z6122,Z1350,Z1350⟩,⟨(R (R (R Z2239 u75 75) u105 105) u123 123),(R Z6814 u68 68),(R (R (R Z2239 u75 75) u105 105) u123 123),(R (R (R Z2239 u75 75) u105 105) u123 123)⟩,⟨Z3460,(R Z7265 u105 105),Z3460,Z3460⟩⟩,⟨⟨Z648,Z5514,Z648,Z648⟩,⟨(R u32 Z1582 32),Z6312,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2405 48),(R Z6916 u125 125),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3762,(R (R Z7368 u75 75) u123 123),Z3762,Z3762⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5741,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1839,(R Z6486 u123 123),Z1839,Z1839⟩,⟨(R u118 Z2780 118),Z7045,(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z4848,(R Z7467 u125 125),Z4848,Z4848⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5127,Z7646,(R u65 Z239 65)⟩,⟨Z1190,(R (R Z5968 u68 68) u75 75),Z1190,Z1190⟩,⟨(R u48 Z2047 48),(R Z6755 u68 68),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3234,(R Z7184 u75 75),Z3234,Z3234⟩⟩,⟨⟨Z478,Z5305,(R Z7793 u125 125),Z478⟩,⟨(R u96 Z1440 96),(R Z6168 u125 125),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2279 112),(R Z6842 u68 68),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3531,(R Z7298 u75 75),Z3531,Z3531⟩⟩,⟨⟨Z676,Z5569,Z676,Z676⟩,⟨(R u32 Z1634 32),(R Z6348 u125 125),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2437 112),Z6938,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3828,(R (R Z7392 u75 75) u122 122),Z3828,Z3828⟩⟩,⟨⟨Z1014,Z5771,Z1014,Z1014⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6576 u105 105),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2823,(R (R Z7065 u75 75) u122 122),Z2823,Z2823⟩,⟨Z4903,(R Z7494 u105 105),Z4903,Z4903⟩⟩⟩,⟨⟨⟨Z290,Z5160,(R Z7666 u125 125),Z290⟩,⟨(R u32 Z1219 32),(R Z6006 u68 68),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6773 u68 68) u75 75),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3318,Z7202,Z3318,Z3318⟩⟩,⟨⟨Z505,Z5362,(R (R Z7850 u122 122) u125 125),Z505⟩,⟨(R u89 Z1498 89),(R Z6224 u122 122),(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2330,(R (R Z6861 u68 68) u123 123),Z2330,Z2330⟩,⟨Z3637,(R (R Z7318 u75 75) u123 123),Z3637,Z3637⟩⟩,⟨⟨Z735,Z5631,Z735,Z735⟩,⟨(R u96 Z1655 96),Z6410,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2481 112),Z6973,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3866,Z7413,Z3866,Z3866⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5826,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1951,(R Z6632 u105 105),Z1951,Z1951⟩,⟨Z2891,(R Z7094 u125 125),Z2891,Z2891⟩,⟨Z4984,(R Z7529 u123 123),Z4984,Z4984⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u68 68),Z5059,Z7572,(R Z87 u68 68)⟩,⟨(R u118 Z1128 118),Z5861,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1992,(R Z6721 u68 68),Z1992,Z1992⟩,⟨(R (R Z3100 u122 122) u123 123),Z7137,(R (R Z3100 u122 122) u123 123),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨Z341,Z5224,(R Z7741 u105 105),Z341⟩,⟨(R u121 (R u89 Z1299 89) 121),(R Z6090 u122 122),(R u121 (R u89 Z1299 89) 121),(R u121 (R u89 Z1299 89) 121)⟩,⟨(R Z2188 u122 122),(R Z6798 u68 68),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3433,Z7248,Z3433,Z3433⟩⟩,⟨⟨Z591,Z5416,Z591,Z591⟩,⟨(R u96 Z1557 96),(R Z6278 u75 75),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2376 112),Z6895,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3701,(R Z7353 u75 75),Z3701,Z3701⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5712,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6448 u125 125),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R (R Z2677 u114 114) u115 115),Z7012,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z4757,(R Z7450 u122 122),Z4757,Z4757⟩⟩⟩,⟨⟨⟨Z159,Z5083,(R Z7609 u122 122),Z159⟩,⟨Z1173,(R Z5942 u122 122),Z1173,Z1173⟩,⟨Z2022,(R Z6740 u68 68),Z2022,Z2022⟩,⟨(R Z3130 u57 57),(R Z7169 u125 125),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z379,Z5266,Z7772,Z379⟩,⟨Z1378,Z6134,Z1378,Z1378⟩,⟨(R u48 Z2247 48),(R Z6819 u68 68),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3491,(R Z7270 u123 123),Z3491,Z3491⟩⟩,⟨⟨Z656,Z5540,Z656,Z656⟩,⟨(R u96 Z1602 96),Z6320,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2409 48),(R Z6920 u75 75),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3767,(R Z7373 u75 75),Z3767,Z3767⟩⟩,⟨⟨(R u3 Z944 3),Z5745,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨Z1846,Z6536,Z1846,Z1846⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),(R Z7051 u123 123),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩,⟨Z4860,(R Z7476 u122 122),Z4860,Z4860⟩⟩⟩,⟨⟨⟨Z262,Z5138,(R Z7651 u125 125),Z262⟩,⟨Z1195,(R Z5976 u68 68),Z1195,Z1195⟩,⟨(R u112 Z2061 112),(R Z6760 u68 68),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3259 u123 123) u125 125),Z7188,(R (R Z3259 u123 123) u125 125),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨Z486,Z5311,(R Z7799 u105 105),Z486⟩,⟨(R u96 Z1450 96),Z6182,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2286 112),(R (R Z6847 u68 68) u125 125),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3543,(R Z7303 u75 75),Z3543,Z3543⟩⟩,⟨⟨Z692,Z5576,Z692,Z692⟩,⟨(R u96 Z1643 96),Z6368,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2462 48),(R Z6944 u123 123),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3832,(R (R (R Z7396 u75 75) u122 122) u125 125),Z3832,Z3832⟩⟩,⟨⟨Z1019,Z5780,Z1019,Z1019⟩,⟨Z1901,(R Z6594 u123 123),Z1901,Z1901⟩,⟨(R (R Z2836 u115 115) u117 117),Z7073,(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,⟨Z4916,Z7502,Z4916,Z4916⟩⟩⟩,⟨⟨⟨Z294,Z5178,(R (R Z7671 u105 105) u123 123),Z294⟩,⟨(R u96 Z1235 96),(R (R Z6018 u68 68) u122 122),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2141,(R (R (R Z6778 u68 68) u75 75) u125 125),Z2141,Z2141⟩,⟨Z3333,Z7215,Z3333,Z3333⟩⟩,⟨⟨Z509,Z5370,Z509,Z509⟩,⟨(R u89 Z1509 89),(R Z6238 u75 75),(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R (R Z2344 u105 105) u125 125),(R (R (R Z6866 u68 68) u105 105) u122 122),(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,⟨Z3649,(R Z7323 u75 75),Z3649,Z3649⟩⟩,⟨⟨Z739,Z5658,Z739,Z739⟩,⟨Z1712,Z6418,Z1712,Z1712⟩,⟨(R u112 Z2485 112),(R Z6980 u123 123),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3871,(R Z7421 u123 123),Z3871,Z3871⟩⟩,⟨⟨Z1071,Z5833,Z1071,Z1071⟩,⟨Z1957,(R (R Z6652 u105 105) u125 125),Z1957,Z1957⟩,⟨Z2965,Z7103,Z2965,Z2965⟩,⟨Z5010,Z7535,Z5010,Z5010⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z5063,Z7591,(R u3 (R u1 Z92 1) 3)⟩,⟨(R u118 Z1134 118),Z5865,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2002,(R Z6725 u68 68),Z2002,Z2002⟩,⟨Z3107,(R Z7144 u125 125),Z3107,Z3107⟩⟩,⟨⟨(R Z348 u67 67),Z5242,(R Z7747 u125 125),(R Z348 u67 67)⟩,⟨Z1324,Z6102,Z1324,Z1324⟩,⟨Z2203,(R (R Z6804 u68 68) u123 123),Z2203,Z2203⟩,⟨Z3445,(R Z7256 u125 125),Z3445,Z3445⟩⟩,⟨⟨(R Z617 u68 68),Z5430,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R u96 Z1561 96),(R (R Z6288 u75 75) u123 123),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2386 112),(R Z6900 u125 125),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3708,(R (R Z7359 u75 75) u122 122),Z3708,Z3708⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5716,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z6460,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u49 Z2693 49),(R Z7018 u105 105),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z4773,(R Z7454 u105 105),Z4773,Z4773⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5100,(R (R Z7616 u105 105) u123 123),(R u65 Z225 65)⟩,⟨Z1180,(R Z5955 u68 68),Z1180,Z1180⟩,⟨Z2027,(R (R Z6745 u68 68) u122 122),Z2027,Z2027⟩,⟨Z3165,(R Z7173 u75 75),Z3165,Z3165⟩⟩,⟨⟨(R Z405 u68 68),Z5280,(R Z7776 u105 105),(R Z405 u68 68)⟩,⟨(R (R Z1411 u75 75) u123 123),(R Z6142 u105 105),(R (R Z1411 u75 75) u123 123),(R (R Z1411 u75 75) u123 123)⟩,⟨(R u48 Z2255 48),(R Z6823 u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3506,(R Z7287 u122 122),Z3506,Z3506⟩⟩,⟨⟨Z664,Z5548,Z664,Z664⟩,⟨(R u96 Z1606 96),Z6328,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2429 112),(R (R Z6925 u75 75) u105 105),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3774,(R (R Z7377 u75 75) u105 105),Z3774,Z3774⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5749,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1858,(R Z6560 u122 122),Z1858,Z1858⟩,⟨Z2796,(R Z7055 u75 75),Z2796,Z2796⟩,⟨Z4882,(R Z7484 u123 123),Z4882,Z4882⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5143,(R Z7657 u122 122),(R (R Z272 u2 2) u5 5)⟩,⟨Z1199,(R Z5990 u68 68),Z1199,Z1199⟩,⟨(R u112 Z2070 112),(R (R Z6764 u68 68) u75 75),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7193,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z495,Z5336,Z7804,Z495⟩,⟨(R u96 Z1457 96),Z6193,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2308,(R Z6852 u68 68),Z2308,Z2308⟩,⟨Z3615,(R Z7307 u75 75),Z3615,Z3615⟩⟩,⟨⟨Z703,Z5582,Z703,Z703⟩,⟨(R u96 Z1647 96),Z6380,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2473 112),Z6950,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3854,Z7402,Z3854,Z3854⟩⟩,⟨⟨Z1037,Z5785,Z1037,Z1037⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z6602 u105 105),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R Z2864 u54 54),(R Z7079 u122 122),(R Z2864 u54 54),(R Z2864 u54 54)⟩,⟨Z4931,Z7506,Z4931,Z4931⟩⟩⟩,⟨⟨⟨Z298,Z5186,(R Z7682 u122 122),Z298⟩,⟨(R u96 Z1242 96),Z6030,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2146,(R Z6783 u68 68),Z2146,Z2146⟩,⟨Z3372,(R Z7220 u105 105),Z3372,Z3372⟩⟩,⟨⟨Z518,Z5378,Z518,Z518⟩,⟨(R u32 Z1522 32),(R Z6246 u75 75),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2348,(R (R Z6871 u68 68) u122 122),Z2348,Z2348⟩,⟨Z3660,(R (R Z7329 u75 75) u122 122),Z3660,Z3660⟩⟩,⟨⟨Z765,Z5671,Z765,Z765⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6423 u105 105),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2645,(R Z6994 u105 105),Z2645,Z2645⟩,⟨Z3876,Z7426,Z3876,Z3876⟩⟩,⟨⟨(R (R Z1091 u81 81) u117 117),Z5841,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R u118 Z1966 118),(R Z6672 u125 125),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z3006,Z7110,Z3006,Z3006⟩,⟨Z5030,Z7542,Z5030,Z5030⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z5049,(R (R Z7551 u105 105) u125 125),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨Z1100,Z5851,Z1100,Z1100⟩,⟨Z1977,(R (R Z6708 u122 122) u125 125),Z1977,Z1977⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7116 u123 123),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z308,Z5196,(R (R Z7687 u123 123) u125 125),Z308⟩,⟨(R u89 Z1283 89),Z6046,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2177,(R Z6789 u68 68),Z2177,Z2177⟩,⟨Z3395,Z7230,Z3395,Z3395⟩⟩,⟨⟨(R u3 Z529 3),Z5394,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R u32 Z1534 32),(R Z6259 u75 75),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2359 48),(R (R Z6880 u68 68) u125 125),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3670,(R Z7335 u75 75),Z3670,Z3670⟩⟩,⟨⟨Z777,Z5697,Z777,Z777⟩,⟨(R (R Z1759 u97 97) u114 114),Z6434,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7002 u105 105),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3881,(R Z7432 u123 123),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z5068,Z7597,(R u3 (R u1 Z103 1) 3)⟩,⟨Z1148,Z5870,Z1148,Z1148⟩,⟨Z2010,(R (R Z6732 u68 68) u75 75),Z2010,Z2010⟩,⟨Z3115,(R Z7151 u125 125),Z3115,Z3115⟩⟩,⟨⟨Z354,Z5259,(R (R Z7753 u105 105) u125 125),Z354⟩,⟨(R u89 Z1339 89),Z6112,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R (R Z2236 u105 105) u123 123),(R Z6810 u68 68),(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,⟨Z3455,(R Z7262 u122 122),Z3455,Z3455⟩⟩,⟨⟨Z634,Z5494,Z634,Z634⟩,⟨(R u32 Z1578 32),Z6300,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2402 48),(R Z6910 u105 105),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3759,(R Z7364 u75 75),Z3759,Z3759⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5733,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1827,Z6478,Z1827,Z1827⟩,⟨(R u118 Z2774 118),(R Z7032 u123 123),(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z4820,(R Z7460 u125 125),Z4820,Z4820⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5116,Z7643,(R u65 Z233 65)⟩,⟨Z1187,(R Z5963 u68 68),Z1187,Z1187⟩,⟨(R u48 Z2039 48),(R Z6751 u68 68),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3207 u122 122) u125 125),(R Z7179 u75 75),(R (R Z3207 u122 122) u125 125),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨Z471,Z5298,(R Z7784 u122 122),Z471⟩,⟨(R u32 Z1430 32),(R Z6160 u122 122),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2273 112),(R Z6839 u68 68),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3524,(R Z7294 u75 75),Z3524,Z3524⟩⟩,⟨⟨Z669,Z5563,Z669,Z669⟩,⟨(R u32 Z1629 32),(R Z6342 u123 123),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2434 112),Z6933,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3821,(R Z7384 u75 75),Z3821,Z3821⟩⟩,⟨⟨Z993,Z5765,Z993,Z993⟩,⟨(R Z1869 u68 68),Z6571,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R Z2813 u51 51),(R (R Z7061 u75 75) u105 105),(R Z2813 u51 51),(R Z2813 u51 51)⟩,⟨Z4897,Z7489,Z4897,Z4897⟩⟩⟩,⟨⟨⟨Z285,Z5152,Z7663,Z285⟩,⟨(R u32 Z1210 32),(R Z5999 u68 68),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2084,(R (R Z6770 u68 68) u75 75),Z2084,Z2084⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7199 u122 122),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z501,Z5357,(R (R Z7817 u123 123) u125 125),Z501⟩,⟨Z1482,Z6204,Z1482,Z1482⟩,⟨Z2313,(R Z6857 u68 68),Z2313,Z2313⟩,⟨Z3620,(R (R Z7313 u75 75) u105 105),Z3620,Z3620⟩⟩,⟨⟨Z720,Z5603,Z720,Z720⟩,⟨(R u96 Z1652 96),(R Z6400 u125 125),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2478 112),(R Z6964 u105 105),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3861,(R Z7409 u123 123),Z3861,Z3861⟩⟩,⟨⟨Z1042,Z5823,Z1042,Z1042⟩,⟨Z1931,(R Z6620 u122 122),Z1931,Z1931⟩,⟨(R u118 Z2870 118),(R Z7088 u105 105),(R u118 Z2870 118),(R u118 Z2870 118)⟩,⟨Z4946,(R Z7524 u105 105),Z4946,Z4946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z5056,Z7568,(R u65 Z69 65)⟩,⟨(R u118 Z1125 118),Z5856,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1989,(R (R Z6715 u68 68) u75 75),Z1989,Z1989⟩,⟨Z3066,Z7133,Z3066,Z3066⟩⟩,⟨⟨(R u3 Z319 3),Z5203,(R Z7738 u122 122),(R u3 Z319 3)⟩,⟨(R u89 Z1292 89),Z6068,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R (R Z2185 u105 105) u122 122),(R Z6793 u68 68),(R (R Z2185 u105 105) u122 122),(R (R Z2185 u105 105) u122 122)⟩,⟨Z3418,(R Z7235 u122 122),Z3418,Z3418⟩⟩,⟨⟨Z567,Z5413,Z567,Z567⟩,⟨(R u96 Z1548 96),(R (R Z6266 u75 75) u105 105),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2363 48),Z6892,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3680,(R (R Z7340 u75 75) u122 122),Z3680,Z3680⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5704,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1765,(R Z6440 u122 122),Z1765,Z1765⟩,⟨Z2674,(R Z7007 u123 123),Z2674,Z2674⟩,⟨Z4744,(R Z7446 u105 105),Z4744,Z4744⟩⟩⟩,⟨⟨⟨(R u3 Z149 3),Z5072,(R Z7604 u125 125),(R u3 Z149 3)⟩,⟨Z1163,Z5879,Z1163,Z1163⟩,⟨Z2017,(R Z6736 u68 68),Z2017,Z2017⟩,⟨Z3125,Z7159,Z3125,Z3125⟩⟩,⟨⟨Z374,Z5263,(R (R Z7768 u123 123) u125 125),Z374⟩,⟨(R Z1359 u122 122),Z6124,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨(R (R Z2240 u75 75) u123 123),(R (R Z6815 u68 68) u122 122),(R (R Z2240 u75 75) u123 123),(R (R Z2240 u75 75) u123 123)⟩,⟨Z3465,Z7266,Z3465,Z3465⟩⟩,⟨⟨Z651,Z5520,Z651,Z651⟩,⟨(R u96 Z1599 96),Z6314,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2406 48),(R Z6917 u75 75),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3763,(R (R Z7369 u75 75) u125 125),Z3763,Z3763⟩⟩,⟨⟨Z936,Z5742,Z936,Z936⟩,⟨Z1843,(R Z6488 u123 123),Z1843,Z1843⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),(R Z7046 u105 105),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩,⟨Z4854,(R Z7468 u105 105),Z4854,Z4854⟩⟩⟩,⟨⟨⟨Z244,Z5128,Z7648,Z244⟩,⟨Z1191,(R Z5970 u68 68),Z1191,Z1191⟩,⟨(R u48 Z2048 48),(R Z6756 u68 68),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3235,(R (R Z7185 u75 75) u122 122),Z3235,Z3235⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5306,(R (R Z7794 u122 122) u123 123),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1444 96),(R Z6170 u75 75),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2280 112),(R Z6844 u68 68),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3533,(R Z7299 u75 75),Z3533,Z3533⟩⟩,⟨⟨Z677,Z5570,Z677,Z677⟩,⟨(R u32 Z1636 32),Z6350,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2456 48),(R Z6939 u105 105),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3829,(R (R Z7393 u75 75) u123 123),Z3829,Z3829⟩⟩,⟨⟨Z1015,Z5773,Z1015,Z1015⟩,⟨(R (R Z1896 u5 5) u33 33),Z6580,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2833,(R (R Z7066 u75 75) u123 123),Z2833,Z2833⟩,⟨Z4904,Z7497,Z4904,Z4904⟩⟩⟩,⟨⟨⟨Z291,Z5167,(R Z7667 u105 105),Z291⟩,⟨(R u32 Z1221 32),(R Z6008 u68 68),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6775 u68 68) u75 75),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3322,Z7203,Z3322,Z3322⟩⟩,⟨⟨Z506,Z5363,(R (R Z7851 u123 123) u125 125),Z506⟩,⟨Z1500,(R Z6228 u123 123),Z1500,Z1500⟩,⟨Z2336,(R (R Z6862 u68 68) u125 125),Z2336,Z2336⟩,⟨Z3639,(R (R Z7319 u75 75) u125 125),Z3639,Z3639⟩⟩,⟨⟨Z736,Z5649,Z736,Z736⟩,⟨(R u96 Z1656 96),Z6412,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2482 112),(R Z6975 u105 105),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3868,Z7414,Z3868,Z3868⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5827,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u118 Z1953 118),(R Z6640 u105 105),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2958,Z7095,Z2958,Z2958⟩,⟨Z4992,(R Z7530 u125 125),Z4992,Z4992⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5060,Z7588,(R u3 (R u1 Z89 1) 3)⟩,⟨(R u118 Z1130 118),Z5862,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1993,(R Z6722 u68 68),Z1993,Z1993⟩,⟨(R (R Z3101 u122 122) u123 123),(R Z7138 u105 105),(R (R Z3101 u122 122) u123 123),(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨Z342,Z5225,Z7744,Z342⟩,⟨(R u89 (R Z1301 u81 81) 89),(R Z6092 u122 122),(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2189,(R (R Z6799 u68 68) u105 105),Z2189,Z2189⟩,⟨Z3434,Z7249,Z3434,Z3434⟩⟩,⟨⟨(R (R Z612 u68 68) u75 75),Z5417,(R (R Z612 u68 68) u75 75),(R (R Z612 u68 68) u75 75)⟩,⟨(R u96 Z1558 96),(R Z6280 u75 75),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2377 112),Z6897,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3703,(R Z7354 u75 75),Z3703,Z3703⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5713,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1796,Z6454,Z1796,Z1796⟩,⟨(R (R Z2678 u114 114) u115 115),(R Z7014 u123 123),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z4758,(R Z7451 u123 123),Z4758,Z4758⟩⟩⟩,⟨⟨⟨Z160,Z5091,(R Z7611 u125 125),Z160⟩,⟨Z1175,(R Z5943 u122 122),Z1175,Z1175⟩,⟨Z2023,(R (R Z6741 u68 68) u105 105),Z2023,Z2023⟩,⟨(R Z3131 u57 57),(R (R Z7170 u122 122) u123 123),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z382,Z5267,(R Z7773 u122 122),Z382⟩,⟨Z1380,Z6136,Z1380,Z1380⟩,⟨(R u48 Z2248 48),(R Z6820 u68 68),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3495,(R Z7271 u125 125),Z3495,Z3495⟩⟩,⟨⟨Z657,Z5541,Z657,Z657⟩,⟨(R u96 Z1603 96),(R Z6322 u105 105),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2410 48),(R Z6922 u75 75),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3769,(R (R Z7374 u75 75) u122 122),Z3769,Z3769⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5746,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1847,Z6540,Z1847,Z1847⟩,⟨(R u118 (R Z2786 u114 114) 118),(R Z7052 u125 125),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,⟨Z4861,(R Z7477 u123 123),Z4861,Z4861⟩⟩⟩,⟨⟨⟨Z263,Z5139,Z7652,Z263⟩,⟨Z1196,(R Z5978 u68 68),Z1196,Z1196⟩,⟨(R u112 Z2064 112),(R (R Z6761 u68 68) u122 122),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3260 u123 123) u125 125),Z7189,(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨Z488,Z5312,(R (R Z7800 u105 105) u122 122),Z488⟩,⟨(R u96 Z1451 96),Z6184,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2295,(R Z6848 u68 68),Z2295,Z2295⟩,⟨Z3566,(R (R Z7304 u75 75) u122 122),Z3566,Z3566⟩⟩,⟨⟨Z694,Z5577,Z694,Z694⟩,⟨(R u96 Z1644 96),Z6372,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2468 48),(R Z6945 u125 125),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3842,(R (R (R Z7397 u75 75) u123 123) u125 125),Z3842,Z3842⟩⟩,⟨⟨Z1022,Z5781,Z1022,Z1022⟩,⟨Z1906,(R Z6596 u123 123),Z1906,Z1906⟩,⟨(R Z2838 u115 115),Z7074,(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z4921,Z7503,Z4921,Z4921⟩⟩⟩,⟨⟨⟨Z295,Z5183,(R (R Z7672 u105 105) u125 125),Z295⟩,⟨(R u96 Z1236 96),(R (R Z6020 u68 68) u122 122),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2142,(R Z6779 u68 68),Z2142,Z2142⟩,⟨Z3335,Z7217,Z3335,Z3335⟩⟩,⟨⟨Z510,Z5371,Z510,Z510⟩,⟨(R Z1516 u125 125),(R Z6240 u75 75),(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R Z2345 u125 125),(R (R (R Z6867 u68 68) u105 105) u123 123),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3653,(R Z7324 u75 75),Z3653,Z3653⟩⟩,⟨⟨Z740,Z5661,Z740,Z740⟩,⟨(R (R Z1734 u2 2) u33 33),Z6420,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2487 112),(R Z6981 u125 125),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3872,(R Z7422 u125 125),Z3872,Z3872⟩⟩,⟨⟨Z1076,Z5834,Z1076,Z1076⟩,⟨(R u118 Z1958 118),Z6660,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7106 u125 125),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z5011,(R Z7537 u123 123),Z5011,Z5011⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z5064,Z7593,(R u3 (R u1 Z99 1) 3)⟩,⟨Z1138,Z5866,Z1138,Z1138⟩,⟨Z2004,(R Z6727 u68 68),Z2004,Z2004⟩,⟨Z3108,(R Z7145 u105 105),Z3108,Z3108⟩⟩,⟨⟨(R Z349 u67 67),Z5247,(R Z7748 u105 105),(R Z349 u67 67)⟩,⟨Z1327,Z6104,Z1327,Z1327⟩,⟨Z2204,(R (R Z6805 u68 68) u125 125),Z2204,Z2204⟩,⟨Z3446,Z7257,Z3446,Z3446⟩⟩,⟨⟨Z618,Z5459,Z618,Z618⟩,⟨(R u32 Z1573 32),(R (R Z6290 u75 75) u125 125),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2387 112),(R Z6901 u75 75),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3710,(R (R Z7360 u75 75) u123 123),Z3710,Z3710⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5720,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1818,Z6464,Z1818,Z1818⟩,⟨(R u49 Z2694 49),(R (R Z7019 u105 105) u122 122),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z4774,Z7455,Z4774,Z4774⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5104,(R (R Z7617 u105 105) u125 125),(R u65 Z226 65)⟩,⟨Z1181,(R Z5956 u68 68),Z1181,Z1181⟩,⟨Z2028,(R (R Z6746 u68 68) u123 123),Z2028,Z2028⟩,⟨(R Z3179 u54 54),(R Z7174 u75 75),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R u65 Z437 65),Z5287,(R Z7778 u105 105),(R u65 Z437 65)⟩,⟨(R u32 Z1419 32),(R Z6144 u105 105),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2259 48),(R Z6825 u68 68),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3514,(R Z7289 u125 125),Z3514,Z3514⟩⟩,⟨⟨Z665,Z5550,Z665,Z665⟩,⟨(R u96 Z1607 96),Z6334,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2430 112),(R Z6928 u75 75),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3793,(R (R Z7379 u75 75) u105 105),Z3793,Z3793⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5750,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1865,(R Z6564 u123 123),Z1865,Z1865⟩,⟨Z2797,(R Z7056 u75 75),Z2797,Z2797⟩,⟨Z4883,(R Z7485 u125 125),Z4883,Z4883⟩⟩⟩,⟨⟨⟨Z277,Z5144,(R Z7658 u123 123),Z277⟩,⟨Z1200,(R Z5992 u68 68),Z1200,Z1200⟩,⟨(R u112 Z2071 112),(R (R Z6765 u68 68) u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7194,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z496,Z5337,(R Z7807 u125 125),Z496⟩,⟨Z1466,Z6195,Z1466,Z1466⟩,⟨Z2309,(R (R Z6853 u68 68) u122 122),Z2309,Z2309⟩,⟨Z3616,(R Z7308 u75 75),Z3616,Z3616⟩⟩,⟨⟨Z706,Z5583,Z706,Z706⟩,⟨(R u96 Z1648 96),Z6386,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2474 112),(R Z6952 u105 105),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3855,Z7403,Z3855,Z3855⟩⟩,⟨⟨(R Z1038 u68 68),Z5786,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z6604 u105 105),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z2865,(R Z7080 u123 123),Z2865,Z2865⟩,⟨Z4932,Z7508,Z4932,Z4932⟩⟩⟩,⟨⟨⟨Z299,Z5188,(R Z7683 u123 123),Z299⟩,⟨(R u96 Z1244 96),Z6036,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2156,(R Z6784 u68 68),Z2156,Z2156⟩,⟨Z3375,(R Z7224 u122 122),Z3375,Z3375⟩⟩,⟨⟨Z519,Z5381,Z519,Z519⟩,⟨(R u32 Z1523 32),(R Z6248 u75 75),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2349 48),(R (R Z6872 u68 68) u123 123),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3661,(R (R Z7330 u75 75) u123 123),Z3661,Z3661⟩⟩,⟨⟨(R Z771 u75 75),Z5681,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1749,(R Z6424 u105 105),Z1749,Z1749⟩,⟨Z2646,Z6997,Z2646,Z2646⟩,⟨Z3877,(R Z7427 u105 105),Z3877,Z3877⟩⟩,⟨⟨(R (R Z1093 u81 81) u117 117),Z5842,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R u118 Z1967 118),(R Z6692 u122 122),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z3009,(R Z7111 u105 105),Z3009,Z3009⟩,⟨Z5035,(R Z7544 u123 123),Z5035,Z5035⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29802 ok29802)
