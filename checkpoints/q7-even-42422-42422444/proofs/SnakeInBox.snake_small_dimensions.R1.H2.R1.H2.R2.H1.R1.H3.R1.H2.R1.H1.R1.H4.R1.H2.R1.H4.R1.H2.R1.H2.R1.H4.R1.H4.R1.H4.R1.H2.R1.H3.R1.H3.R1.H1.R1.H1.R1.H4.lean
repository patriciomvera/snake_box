import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s36675 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 3391773) (lf 765690006542303246) (lf 1155209)) (node (lf 97318524477583) (lf 9371783742546483036184) (lf 9224480012531250675748) (lf 97318524477583)) (node (lf 12101460473106039095304) (lf 7822257252446690033710) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 17114587355) (lf 11140382753) (lf 17114587355) (lf 17114587355))) (node (node (lf 114910844559503) (lf 3408241) (lf 891794094777991188) (lf 114910844559503)) (node (lf 101716973740197) (lf 7527082315773431414812) (lf 11945934898) (lf 101716973740197)) (node (lf 122609439695047) (lf 9371927873127721943092) (lf 122609439695047) (lf 122609439695047)) (node (lf 68727060930605) (lf 17248993398) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 119859250954395) (lf 9297915697060171284496) (lf 1107967979624628246) (lf 119859250954395)) (node (lf 12416622745) (lf 7379508369780556333096) (lf 135253218738246) (lf 12416622745)) (node (lf 9003002018649834406036) (lf 9371864833728054919240) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104933028053) (lf 9224137723566407106568) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 101716168335525) (lf 9371648634557661675544) (lf 9003074042152501477402) (lf 101716168335525)) (node (lf 4228309039) (lf 8043591158634331406380) (lf 4228309039) (lf 4228309039)) (node (lf 67626206978123) (lf 1157515273583230988) (lf 67626206978123) (lf 67626206978123)) (node (lf 9372081034555501002938) (lf 7305649320498383061004) (lf 9372081034555501002938) (lf 9372081034555501002938)))) (node (node (node (lf 13490069641) (lf 3391797) (lf 9002920913168100835342) (lf 13490069641)) (node (lf 7583703087) (lf 7896134288639582126104) (lf 9002902911963730853926) (lf 7583703087)) (node (lf 129207314784459) (lf 9150548926545760272430) (lf 129207314784459) (lf 129207314784459)) (node (lf 761889) (lf 1157533967831318578) (lf 761889) (lf 761889))) (node (node (lf 10537345173) (lf 3441021) (lf 8707773011286746021908) (lf 10537345173)) (node (lf 1499191) (lf 7822257242551085383708) (lf 129754318340146) (lf 1499191)) (node (lf 5436448841) (lf 9371846809433940754486) (lf 5436448841) (lf 5436448841)) (node (lf 17114734827) (lf 76974940848136) (lf 17114734827) (lf 17114734827))) (node (node (lf 990895282651824268) (lf 7379481334988652527632) (lf 135249997512726) (lf 990895282651824268)) (node (lf 94905178124558541550665754) (lf 7822257249148155150376) (lf 135254024044626) (lf 94905178124558541550665754)) (node (lf 103367511432038939215151174) (lf 8043735291414593568844) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69277219209270) (lf 108860778528776) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 102816082665643) (lf 6862963498122637312024) (lf 7748398213060121411620) (lf 102816082665643)) (node (lf 516129) (lf 7822257251347178405932) (lf 516129) (lf 516129)) (node (lf 138003542139091) (lf 693635715132768276) (lf 138003542139091) (lf 138003542139091)) (node (lf 139104664527037) (lf 7453250294686092181516) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 41784394874893) (lf 3547567) (lf 9224047658170929299476) (lf 41784394874893)) (node (lf 16174686353) (lf 9372026936926361485336) (lf 8707664936990316838954) (lf 16174686353)) (node (lf 100344827939109294114947140) (lf 7600896326860307644468) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1153043565163249872) (lf 141303082745924) (lf 1153043565163249872) (lf 1153043565163249872))) (node (node (lf 5771804695) (lf 6862873421732043227152) (lf 6125057705276382412822) (lf 5771804695)) (node (lf 135802102669479) (lf 9371873816738053865500) (lf 945866977925742660) (lf 135802102669479)) (node (lf 1728595) (lf 9371927874227233570870) (lf 1728595) (lf 1728595)) (node (lf 1144046262452601006) (lf 9076464691784659927048) (lf 1144046262452601006) (lf 1144046262452601006))) (node (node (lf 29140078370853) (lf 7600959357463881646096) (lf 7748380193164053757978) (lf 29140078370853)) (node (lf 7010609527555859234970) (lf 7896134297435675148328) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9076798002144061571270) (lf 9372081009808703979598) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9372063017957162926262) (lf 9224470989938833129480) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 90673421238059478307651620) (lf 7600842268271616311320) (lf 909817289648930852) (lf 90673421238059478307651620)) (node (lf 2105533) (lf 7822338316140471222316) (lf 2105533) (lf 2105533)) (node (lf 9224362949183415074970) (lf 738672804677034006) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 140204578889919) (lf 108861046964236) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 5234868239) (lf 3359063) (lf 9002758786880050085908) (lf 5234868239)) (node (lf 1482805) (lf 7379472334386467536924) (lf 9224281857446180896810) (lf 1482805)) (node (lf 1695823) (lf 8043699249423435006004) (lf 1695823) (lf 1695823)) (node (lf 16577781927) (lf 13556596769) (lf 16577781927) (lf 16577781927))) (node (node (lf 119307280507017) (lf 7526974222785304559632) (lf 765694404588814358) (lf 119307280507017)) (node (lf 1515577) (lf 7527046293573482151976) (lf 1108015258624950340) (lf 1515577)) (node (lf 64327135158341) (lf 7822347331036307374138) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846348531) (lf 7305649318299359805448) (lf 16846348531) (lf 16846348531))) (node (node (lf 100617059377319) (lf 9372080975723843518480) (lf 10335322138) (lf 100617059377319)) (node (lf 8389107741) (lf 9372062974519473537064) (lf 8389107741) (lf 8389107741)) (node (lf 8120901657) (lf 9372081032898448162936) (lf 8120901657) (lf 8120901657)) (node (lf 68727731871803) (lf 6124994649384040972300) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 6936768500368374268044) (lf 6863008534118911098904) (lf 8707773020082839044132) (lf 6936768500368374268044)) (node (lf 127008023060679) (lf 9298140892434703007788) (lf 127008023060679) (lf 127008023060679)) (node (lf 14832853149) (lf 801730896981164065) (lf 14832853149) (lf 14832853149)) (node (lf 3514795) (lf 9076897039547911536652) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1351821) (lf 3522845) (lf 97866064740366) (lf 1351821)) (node (lf 11745452199) (lf 7896107267041817853976) (lf 801731997700866086) (lf 11745452199)) (node (lf 118761216090310) (lf 7822320302841473335342) (lf 118761216090310) (lf 118761216090310)) (node (lf 1827031) (lf 1157559255793827878) (lf 1827031) (lf 1827031))) (node (node (lf 936845489248256140) (lf 3506545) (lf 1062930883168206868) (lf 936845489248256140)) (node (lf 103915996995733) (lf 8043591149838238384156) (lf 1125997771565334578) (lf 103915996995733)) (node (lf 122609439694991) (lf 7379535399074901999670) (lf 122609439694991) (lf 122609439694991)) (node (lf 558507933760585772) (lf 1157562559026380908) (lf 558507933760585772) (lf 558507933760585772))) (node (node (lf 85835946946058649289785356) (lf 6862963493724590800912) (lf 9002902903167637831702) (lf 85835946946058649289785356)) (node (lf 16711622809) (lf 7896017203845363302440) (lf 9224471024023693590598) (lf 16711622809)) (node (lf 1761367) (lf 8855392028460266979400) (lf 1761367) (lf 1761367)) (node (lf 1135043461982863572) (lf 7748434226463977652232) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 6789194545579406164104) (lf 6715371531134182948888) (lf 6272640672762163413028) (lf 6789194545579406164104)) (node (lf 12819325103) (lf 9371756731943835041836) (lf 12819325103) (lf 12819325103)) (node (lf 52232909905947) (lf 891789696731193356) (lf 52232909905947) (lf 52232909905947)) (node (lf 2072701) (lf 9076536751577721241612) (lf 2072701) (lf 2072701)))) (node (node (node (lf 110511187435657) (lf 3424567) (lf 134149948997646) (lf 110511187435657)) (node (lf 3288670225) (lf 7896161310237346398232) (lf 115459861659686) (lf 3288670225)) (node (lf 128657491853515) (lf 9372026949020989390894) (lf 128657491853515) (lf 128657491853515)) (node (lf 663585) (lf 1107983372787269665) (lf 663585) (lf 663585))) (node (node (lf 14295441557) (lf 3359103) (lf 8707809040083765051412) (lf 14295441557)) (node (lf 30239992635415) (lf 7822320292945868685340) (lf 9003074055346641010738) (lf 30239992635415)) (node (lf 5436416017) (lf 8043699250522946633782) (lf 5436416017) (lf 5436416017)) (node (lf 16175128751) (lf 9224002615577585745928) (lf 16175128751) (lf 16175128751))) (node (node (lf 14966546575) (lf 7600869285471334072336) (lf 9076897045045469675542) (lf 14966546575)) (node (lf 138001394393267) (lf 7822320299542938452008) (lf 9224471030620763357266) (lf 138001394393267)) (node (lf 119311441748167) (lf 9298122895628379537484) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204444672231) (lf 9002920909869565952008) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1053944579064430763) (lf 7822194189957278826520) (lf 9076563786369625047076) (lf 1053944579064430763)) (node (lf 466993) (lf 9297996777246626889772) (lf 466993) (lf 466993)) (node (lf 138003676356819) (lf 141297176838164) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445872513900345131196) (lf 7748434228663000907788) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 95118293082253) (lf 3539273) (lf 8707556838504631844884) (lf 95118293082253)) (node (lf 31889461510195) (lf 6641584557038233780252) (lf 945849385739649066) (lf 31889461510195)) (node (lf 114912724082829) (lf 9297996781644673400884) (lf 114912724082829) (lf 114912724082829)) (node (lf 16242262246) (lf 137447141310497) (lf 16242262246) (lf 16242262246))) (node (node (lf 14429905047) (lf 7822104113566684741648) (lf 7305649325995941199894) (lf 14429905047)) (node (lf 100617327796375) (lf 9371900838335818137628) (lf 1107996566926999620) (lf 100617327796375)) (node (lf 6040502355) (lf 7822320309438543102010) (lf 6040502355) (lf 6040502355)) (node (lf 1657395039200706640) (lf 82472499068936) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 28590255439909) (lf 7896125277042280857616) (lf 765696603612069914) (lf 28590255439909)) (node (lf 9224218816401005428890) (lf 9371873823335123632168) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9076798002144061472918) (lf 9298140914424935563348) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643749955258445950812216) (lf 9002650696090946486284) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 97318390292621) (lf 9297942723055982067736) (lf 1098968476817063972) (lf 97318390292621)) (node (lf 1153025970829459632) (lf 7822347323339725979692) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 6241869901) (lf 1157515274522755098) (lf 6241869901) (lf 6241869901)) (node (lf 2105473) (lf 111060070252556) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13892968591) (lf 3473755) (lf 7748398204264028389396) (lf 13892968591)) (node (lf 64324987412517) (lf 7895981168451274506268) (lf 129753781469226) (lf 64324987412517)) (node (lf 43435743043599) (lf 7896134304032744914996) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906726091) (lf 1098989367538040865) (lf 15906726091) (lf 15906726091))) (node (node (lf 972878684850667656) (lf 8043483056850111528976) (lf 9002776802378071228438) (lf 972878684850667656)) (node (lf 8120639543) (lf 8043555127638289121320) (lf 1126035154961088580) (lf 8120639543)) (node (lf 64327135043605) (lf 9298113878533520130106) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315699) (lf 9002749773083725561864) (lf 16846315699) (lf 16846315699))) (node (node (lf 126455515512999) (lf 6641530511643681980440) (lf 1125984577425801242) (lf 126455515512999)) (node (lf 16980091067) (lf 7379481350381815316524) (lf 16980091067) (lf 16980091067)) (node (lf 14564384921) (lf 1157506477221642248) (lf 14564384921) (lf 14564384921)) (node (lf 69277487677498) (lf 9076473701182937939980) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 8707709974640019669132) (lf 7822239225953552613400) (lf 115459727441956) (lf 8707709974640019669132)) (node (lf 126457663258823) (lf 9372080991117006307372) (lf 126457663258823) (lf 126457663258823)) (node (lf 16980353229) (lf 891802890870751265) (lf 16980353229) (lf 16980353229)) (node (lf 3408145) (lf 7748299121773691174926) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 22541666230281) (lf 3522857) (lf 945833992576860174) (lf 22541666230281)) (node (lf 105015105872015) (lf 9371846792941266337816) (lf 945847186716393510) (lf 105015105872015)) (node (lf 972891882211819656) (lf 7896125293534955274286) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 778333) (lf 93467145961514) (lf 778333) (lf 778333))) (node (node (lf 29139004497941) (lf 3424633) (lf 7453376399873705295892) (lf 29139004497941)) (node (lf 134702322573461) (lf 7379517370382741323804) (lf 9224263847445717893170) (lf 134702322573461)) (node (lf 13893165199) (lf 8043618185729653817398) (lf 13893165199) (lf 13893165199)) (node (lf 139104396091597) (lf 5239505895649074839560) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 85837127663781805736230924) (lf 7822194185559232315408) (lf 8707773012386257649686) (lf 85837127663781805736230924)) (node (lf 34638576115755) (lf 7379517376979811090472) (lf 129755928952906) (lf 34638576115755)) (node (lf 52232641470535) (lf 9371909869724328706120) (lf 52232641470535) (lf 52232641470535)) (node (lf 1135043461982617780) (lf 891787497708224520) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 828759099802173576) (lf 7600815246673852039192) (lf 7748380198661611896868) (lf 828759099802173576)) (node (lf 1564855) (lf 7600878308063751618604) (lf 1564855) (lf 1564855)) (node (lf 50033349713947) (lf 17248124940) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852675792889672121417788) (lf 7305658327697637818380) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1155085) (lf 3440955) (lf 9224470993237368012814) (lf 1155085)) (node (lf 11879702697) (lf 9371900836136794882072) (lf 134151559610406) (lf 11879702697)) (node (lf 44535388921869) (lf 7527091336166825705524) (lf 44535388921869) (lf 44535388921869)) (node (lf 1827025) (lf 111059332055108) (lf 1827025) (lf 1827025))) (node (node (lf 117110136348821) (lf 3473791) (lf 134150351650836) (lf 117110136348821)) (node (lf 65424633159703) (lf 9371846795140289593372) (lf 9224471013028577312818) (lf 65424633159703)) (node (lf 16174948559) (lf 9371873831031705026614) (lf 16174948559) (lf 16174948559)) (node (lf 17114685647) (lf 8707502788712033533960) (lf 17114685647) (lf 17114685647))) (node (node (lf 122056126677134) (lf 9371756716550672252944) (lf 6567779565245240213530) (lf 122056126677134)) (node (lf 105015911276699) (lf 9298059825442386935848) (lf 137454792163436) (lf 105015911276699)) (node (lf 119311441649815) (lf 9372026965513663807564) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775308983) (lf 9224317867551502254088) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1417261) (lf 9150359763266782461976) (lf 7453286336677250744356) (lf 1417261)) (node (lf 1056817) (lf 7822320301741961707564) (lf 1056817) (lf 1056817)) (node (lf 138003407855819) (lf 945837294265974804) (lf 138003407855819) (lf 138003407855819)) (node (lf 2089087) (lf 909804095509397516) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13758734477) (lf 3539277) (lf 7748371182666264117268) (lf 13758734477)) (node (lf 102816619602099) (lf 7822176177757792567324) (lf 1107978974740906026) (lf 102816619602099)) (node (lf 130306155323533) (lf 7822320306140008218676) (lf 130306155323533) (lf 130306155323533)) (node (lf 958533) (lf 13288128545) (lf 958533) (lf 958533))) (node (node (lf 31337759285257) (lf 9150269686876188377104) (lf 8707601875600417259542) (lf 31337759285257)) (node (lf 135802505322663) (lf 9372026939125384740892) (lf 1098993765584617540) (lf 135802505322663)) (node (lf 133055269994707) (lf 9298059835337991585850) (lf 133055269994707) (lf 133055269994707)) (node (lf 16175177937) (lf 6051225685288554807304) (lf 16175177937) (lf 16175177937))) (node (node (lf 12148121765) (lf 8043708236831480463376) (lf 7305712378589747757082) (lf 12148121765)) (node (lf 4094124077) (lf 9371900844932887904296) (lf 4094124077) (lf 4094124077)) (node (lf 5973401673) (lf 9298140915524447191126) (lf 5973401673) (lf 5973401673)) (node (lf 1153058410315284696) (lf 6567707499954620760076) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 130303739125925) (lf 7379508360984463310872) (lf 7748524313849688014884) (lf 130303739125925)) (node (lf 5704884293) (lf 7896161321232462676012) (lf 5704884293) (lf 5704884293)) (node (lf 8389369941) (lf 1157536165243994138) (lf 8389369941) (lf 8389369941)) (node (lf 1056881) (lf 9002956940865608237068) (lf 1056881) (lf 1056881)))) (node (node (node (lf 26939175837705) (lf 3440993) (lf 9224137730163476873236) (lf 26939175837705)) (node (lf 33538661720085) (lf 6862972507520915324956) (lf 9003074050948594499626) (lf 33538661720085)) (node (lf 12322848423588720623630) (lf 7896161325630509187124) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1925291) (lf 14093533217) (lf 1925291) (lf 1925291))) (node (node (lf 3892543515) (lf 6420223621556246741008) (lf 8707664925995200561174) (lf 3892543515)) (node (lf 3825541145) (lf 7379481348182792060968) (lf 9002920943954426413126) (lf 3825541145)) (node (lf 102762974726248130400518164) (lf 9371909862027747311674) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727597867093) (lf 747672309497905160) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 26940786663461) (lf 7526974227183351070744) (lf 9224263834251578359834) (lf 26940786663461)) (node (lf 12684992669) (lf 9371729710346070769708) (lf 12684992669) (lf 12684992669)) (node (lf 16711885001) (lf 945830697196208136) (lf 16711885001) (lf 16711885001)) (node (lf 139105067229403) (lf 693631312992616460) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 34637770743847) (lf 9371765728147973521432) (lf 9224317882944665042980) (lf 34637770743847)) (node (lf 44535120453701) (lf 7822230230848925761582) (lf 44535120453701) (lf 44535120453701)) (node (lf 6376087639) (lf 1062939679260966945) (lf 6376087639) (lf 6376087639)) (node (lf 3522833) (lf 9224038647673139658766) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 39585103085577) (lf 3506477) (lf 1107963581578117134) (lf 39585103085577)) (node (lf 1450033) (lf 8043699234030272217112) (lf 1107976775717650470) (lf 1450033)) (node (lf 5235114059) (lf 7896161322331974303790) (lf 5235114059) (lf 5235114059)) (node (lf 778273) (lf 1157559256062263338) (lf 778273) (lf 778273))) (node (node (lf 28589181566997) (lf 3539321) (lf 9076689878363098628116) (lf 28589181566997)) (node (lf 6936804533563976614036) (lf 9371765730346996776988) (lf 115460666966066) (lf 6936804533563976614036)) (node (lf 5436465229) (lf 7822320307239519846454) (lf 5436465229) (lf 5436465229)) (node (lf 1135039063399415980) (lf 6272523563778688778248) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 846763051944411276) (lf 9150359758868735950864) (lf 9002956946363166375958) (lf 846763051944411276)) (node (lf 32439015923739) (lf 9371765736944066543656) (lf 9076897073632771997770) (lf 32439015923739)) (node (lf 65426781003799) (lf 9372062992111659581512) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528440148023) (lf 1062924286098440200) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 31888924573739) (lf 9371702677753190219800) (lf 6567806592340562624548) (lf 31888924573739)) (node (lf 2089151) (lf 9371765739143089799212) (lf 2089151) (lf 2089151)) (node (lf 104576584825608357357961242) (lf 1157562552583929868) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067180253) (lf 9224119711366920847372) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 42334217805837) (lf 3440961) (lf 82473304375316) (lf 42334217805837)) (node (lf 11879686289) (lf 9371909843336049639448) (lf 7305712387385840779306) (lf 11879686289)) (node (lf 51132458688525) (lf 9297978767246163886132) (lf 51132458688525) (lf 51132458688525)) (node (lf 2105565) (lf 1056836) (lf 2105565) (lf 2105565))) (node (node (lf 47832447000599) (lf 6198790635077291409424) (lf 9076897043945958047764) (lf 47832447000599)) (node (lf 101717107957927) (lf 8043699236229295472668) (lf 1062958370958917700) (lf 101717107957927)) (node (lf 14027432081) (lf 8043744286519220420662) (lf 14027432081) (lf 14027432081)) (node (lf 17114456239) (lf 666607516205088776) (lf 17114456239) (lf 17114456239))) (node (node (lf 270365) (lf 7600896307069098344464) (lf 90170288537626) (lf 270365)) (node (lf 102816351084699) (lf 7896125290236420390952) (lf 9076897092324469669996) (lf 102816351084699)) (node (lf 135804116164807) (lf 9371900865823608832078) (lf 135804116164807) (lf 135804116164807)) (node (lf 9372063017957968363734) (lf 137448081276936) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 33538124898317) (lf 6715398552731947221016) (lf 9002812838871671652388) (lf 33538124898317)) (node (lf 1564849) (lf 9150485875051465343020) (lf 1564849) (lf 1564849)) (node (lf 9224371956933029675210) (lf 1098959680723755028) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14093889002893577273406) (lf 1098955282677530636) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 43433863553039) (lf 3539279) (lf 7305658332095684329492) (lf 43433863553039)) (node (lf 1089973376620331187) (lf 9371702679952213475356) (lf 8707755008982864412714) (lf 1089973376620331187)) (node (lf 1062963875027697804) (lf 9371846808334429126708) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2023655) (lf 1157559257941311558) (lf 2023655) (lf 2023655))) (node (node (lf 84628054252200188107210760) (lf 6346382602065745772560) (lf 747680006079299606) (lf 84628054252200188107210760)) (node (lf 9076653869361651925142) (lf 6641602578033813061672) (lf 16375513156) (lf 9076653869361651925142)) (node (lf 48933972369477) (lf 7896125300132025040954) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577896691) (lf 9224065665972369047560) (lf 16577896691) (lf 16577896691))) (node (node (lf 29689901285415) (lf 9371900831738748370960) (lf 9224173762259030786074) (lf 29689901285415)) (node (lf 4094074909) (lf 9371909852132142661672) (lf 4094074909) (lf 4094074909)) (node (lf 8120901717) (lf 9372026973210245202010) (lf 8120901717) (lf 8120901717)) (node (lf 1153058410180837560) (lf 81373255860236) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 130304007577741) (lf 7896017195049270280216) (lf 9076689887159191650340) (lf 130304007577741)) (node (lf 5235081287) (lf 8043744281021662281772) (lf 5235081287) (lf 5235081287)) (node (lf 8389369885) (lf 1157559254988521498) (lf 8389369885) (lf 8389369885)) (node (lf 2105585) (lf 135249326424076) (lf 2105585) (lf 2105585)))) (node (node (node (lf 82209907429036952849072136) (lf 3539297) (lf 97866467393556) (lf 82209907429036952849072136)) (node (lf 93091568025198314593337380) (lf 9371729701549977747484) (lf 9224480015829785559082) (lf 93091568025198314593337380)) (node (lf 114912858300559) (lf 8043744285419708792884) (lf 114912858300559) (lf 114912858300559)) (node (lf 1941613) (lf 1126015363751493665) (lf 1941613) (lf 1941613))) (node (node (lf 12550643867) (lf 7600815242275805528080) (lf 945838390623371286) (lf 12550643867)) (node (lf 12416639145) (lf 7895990182247599030312) (lf 9002956972751445442630) (lf 12416639145)) (node (lf 121510330785941) (lf 9372062984415078187066) (lf 121510330785941) (lf 121510330785941)) (node (lf 7852433461) (lf 7305676339897124077576) (lf 7852433461) (lf 7852433461))) (node (node (lf 89462576903014139050622984) (lf 8043483061248158040088) (lf 129752707727386) (lf 89462576903014139050622984)) (node (lf 1564735) (lf 7527082324569524437036) (lf 1564735) (lf 1564735)) (node (lf 1794139) (lf 666609719321985036) (lf 1794139) (lf 1794139)) (node (lf 139105067032763) (lf 9224065668171392303116) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 11142112670088899641358) (lf 7822257240352062128152) (lf 137449960325156) (lf 11142112670088899641358)) (node (lf 48933166964745) (lf 9371756733043346669614) (lf 48933166964745) (lf 48933166964745)) (node (lf 8523604055) (lf 1157562554194542628) (lf 8523604055) (lf 8523604055)) (node (lf 3473689) (lf 693632412504244238) (lf 3473689) (lf 3473689)))))) (node (node (node (node (node (lf 1220745) (lf 3440925) (lf 93468018163726) (lf 1220745)) (node (lf 11879702695) (lf 7527172385566955733016) (lf 765703200681836582) (lf 11879702695)) (node (lf 12101460473106039078920) (lf 8043618181331607306286) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1827035) (lf 11141128230) (lf 1827035) (lf 1827035))) (node (node (lf 97316510998665) (lf 3441009) (lf 909808493555908628) (lf 97316510998665)) (node (lf 101716973740181) (lf 7600869292068403839004) (lf 1062947375842623538) (lf 101716973740181)) (node (lf 13893198023) (lf 9372026952319524274228) (lf 13893198023) (lf 13893198023)) (node (lf 62129722466349) (lf 17249026170) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1286173) (lf 9371702673355143708688) (lf 1125982378402545686) (lf 1286173)) (node (lf 16711622837) (lf 7527082322370501181480) (lf 137452242026566) (lf 16711622837)) (node (lf 1098997070630109332) (lf 9371873840927309676616) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 139104933028021) (lf 801715505026449416) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 92919941079177) (lf 6346436649659320827928) (lf 9224434971037418749978) (lf 92919941079177)) (node (lf 8523341879) (lf 8855247897879028072492) (lf 8523341879) (lf 8523341879)) (node (lf 51133398212635) (lf 76970377617420) (lf 51133398212635) (lf 51133398212635)) (node (lf 9372081034554964132026) (lf 7453223273088327909388) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 11342651529) (lf 3424565) (lf 115458251046926) (lf 11342651529)) (node (lf 3288703017) (lf 8855364980474223640600) (lf 7748542329347709157414) (lf 3288703017)) (node (lf 1053962173398221003) (lf 9298122879135705120814) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 729169) (lf 11945787425) (lf 729169) (lf 729169))) (node (node (lf 99516339658901) (lf 3473789) (lf 9002920916466635718676) (lf 99516339658901)) (node (lf 31339772796967) (lf 8043618171436002656284) (lf 134152364916786) (lf 31339772796967)) (node (lf 7583965261) (lf 7600977392753112088630) (lf 7583965261) (lf 7583965261)) (node (lf 16175161551) (lf 8707493781512778776584) (lf 16175161551) (lf 16175161551))) (node (node (lf 10403111055) (lf 7822203192758487072784) (lf 137449020801046) (lf 10403111055)) (node (lf 94905178124558541550600218) (lf 9371783751342576058408) (lf 137453047332946) (lf 94905178124558541550600218)) (node (lf 103366625961301253300994070) (lf 9298113888429124780108) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204444672243) (lf 8707754990291166740488) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 129205167038635) (lf 7379472332187444281368) (lf 93469494558756) (lf 129205167038635)) (node (lf 499769) (lf 7896044227642150830124) (lf 499769) (lf 499769)) (node (lf 121510733439131) (lf 1157515274120101908) (lf 121510733439131) (lf 121510733439131)) (node (lf 139104664395965) (lf 93467883945996) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 10537279629) (lf 3424585) (lf 693635711039127572) (lf 10537279629)) (node (lf 8855234388183685070992) (lf 9372062965723380514840) (lf 9076599818465178959914) (lf 8855234388183685070992)) (node (lf 100344827939109294114947084) (lf 7822257255745224917044) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1925351) (lf 134148203773985) (lf 1925351) (lf 1925351))) (node (node (lf 12282175639) (lf 7379382255796850196496) (lf 6272631657866327261206) (lf 12282175639)) (node (lf 105015642841255) (lf 7896161312436369653788) (lf 13556596804) (lf 105015642841255)) (node (lf 50033618231379) (lf 9372026953419035902006) (lf 50033618231379) (lf 50033618231379)) (node (lf 1144046262184165550) (lf 9224038644374604775432) (lf 1144046262184165550) (lf 1144046262184165550))) (node (node (lf 3020234789) (lf 7822320286348798918672) (lf 91269800181786) (lf 3020234789)) (node (lf 9224227824150620029098) (lf 8043708250025619996712) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8191327264458147414166) (lf 8043744303011894837332) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9372058511608756486326) (lf 9224479997138087886856) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 90673421238059478307651596) (lf 7822203197156533583896) (lf 945846087204765732) (lf 90673421238059478307651596)) (node (lf 1515697) (lf 7896125292435443646508) (lf 1515697) (lf 1515697)) (node (lf 9224371956382669815962) (lf 10066599958) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17114816735) (lf 8707754992490189996044) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 11745239183) (lf 3424599) (lf 765693305077186580) (lf 11745239183)) (node (lf 31339638579221) (lf 7527046286976412385308) (lf 115460130095146) (lf 31339638579221)) (node (lf 44535523139655) (lf 9298077846437966217268) (lf 44535523139655) (lf 44535523139655)) (node (lf 15503777959) (lf 17248632906) (lf 15503777959) (lf 15503777959))) (node (node (lf 101715094446217) (lf 7600761199080276983824) (lf 7453250300183650320406) (lf 101715094446217)) (node (lf 3825655861) (lf 7600833269868454576168) (lf 1126029657402867780) (lf 3825655861)) (node (lf 46734814781461) (lf 9371873833230728282170) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880275) (lf 7748371176069194350600) (lf 16577880275) (lf 16577880275))) (node (node (lf 127005875314855) (lf 6198808653873847435288) (lf 1062934181703090202) (lf 127005875314855)) (node (lf 12685107381) (lf 9372080988917983051816) (lf 12685107381) (lf 12685107381)) (node (lf 14564384981) (lf 141303619682337) (lf 14564384981) (lf 14564384981)) (node (lf 69827243499579) (lf 675616914483101708) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 8707709976289488486564) (lf 7379517368183718068248) (lf 9002920925262728740900) (lf 8707709976289488486564)) (node (lf 127008023109831) (lf 9371927868729675431980) (lf 127008023109831) (lf 127008023109831)) (node (lf 14832804045) (lf 801730902282879012) (lf 14832804045) (lf 14832804045)) (node (lf 3547567) (lf 9224470992137856385036) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1351829) (lf 3408169) (lf 8707664921597154050062) (lf 1351829)) (node (lf 105015105904783) (lf 8043681219631762702360) (lf 7305712385186817523750) (lf 105015105904783)) (node (lf 972891882211819656) (lf 8855337970971087274030) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 17114587343) (lf 1157560355305472038) (lf 17114587343) (lf 17114587343))) (node (node (lf 936845489248256136) (lf 3539313) (lf 1098959680724041748) (lf 936845489248256136)) (node (lf 134702859460787) (lf 9297969746852769595420) (lf 7453376416366379712562) (lf 134702859460787)) (node (lf 13893197967) (lf 7527109351664846848054) (lf 13893197967) (lf 13893197967)) (node (lf 139104396091627) (lf 1108019656671526945) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 85837127537679366701088780) (lf 7379472327789397770256) (lf 9076689879462610255894) (lf 85837127537679366701088780)) (node (lf 9150418326558640242840) (lf 8043591156435308150824) (lf 9224480031222948347974) (lf 9150418326558640242840)) (node (lf 48934106587207) (lf 9298113886230101524552) (lf 48934106587207) (lf 48934106587207)) (node (lf 1135043461982863540) (lf 97865662087176) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 828759099802173604) (lf 6862945483724127797272) (lf 6567788577942053109796) (lf 828759099802173604)) (node (lf 1564859) (lf 6863008545114027376684) (lf 1564859) (lf 1564859)) (node (lf 67626341195851) (lf 945832893064945676) (lf 67626341195851) (lf 67626341195851)) (node (lf 114852675792889672658419804) (lf 9224110704167666089996) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 110512261177481) (lf 3522871) (lf 135249460641806) (lf 110512261177481)) (node (lf 7583703081) (lf 8043735262827291246616) (lf 9002956955159259398182) (lf 7583703081)) (node (lf 128657491869899) (lf 9372062977818008420398) (lf 128657491869899) (lf 128657491869899)) (node (lf 106390194915959185433296928) (lf 1157562555134066738) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 117110136316053) (lf 3383707) (lf 9002956945263654748180) (lf 117110136316053)) (node (lf 65424633258023) (lf 7896107269240841109532) (lf 9076861031641613434930) (lf 65424633258023)) (node (lf 7583965201) (lf 9298077847537477845046) (lf 7583965201) (lf 7583965201)) (node (lf 17114734799) (lf 639585918440816648) (lf 17114734799) (lf 17114734799))) (node (node (lf 12819030159) (lf 7822230214356251344912) (lf 9224470997635414523926) (lf 12819030159)) (node (lf 103916399583387) (lf 7896107275837910876200) (lf 9224480037820018114642) (lf 103916399583387)) (node (lf 135804250415315) (lf 9371909871923351961676) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204444672215) (lf 9076707886164538376200) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 128654538801323) (lf 7895981166252251250712) (lf 9224137738959569895460) (lf 128654538801323)) (node (lf 466977) (lf 9371783753541599313964) (lf 466977) (lf 466977)) (node (lf 122610245066907) (lf 891794094777704468) (lf 122610245066907) (lf 122610245066907)) (node (lf 9445872513900345000124) (lf 97865930522636) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 112711552868493) (lf 3391821) (lf 9002704743684521541652) (lf 112711552868493)) (node (lf 3624304691) (lf 7379454319987958022172) (lf 11409063978) (lf 3624304691)) (node (lf 130306960629963) (lf 9371783757939645825076) (lf 130306960629963) (lf 130306960629963)) (node (lf 958573) (lf 137447611514948) (lf 958573) (lf 958573))) (node (node (lf 117659959230615) (lf 7895891089861657165840) (lf 7453223278585886048278) (lf 117659959230615)) (node (lf 135801968418983) (lf 9298122869240100470812) (lf 1126010965704917060) (lf 135801968418983)) (node (lf 120410953392339) (lf 7896107285733515526202) (lf 120410953392339) (lf 120410953392339)) (node (lf 13577380161132188794928) (lf 8707538817509052563464) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 99517413531813) (lf 8043699229632225706000) (lf 93468823470106) (lf 99517413531813)) (node (lf 9224227823600260169882) (lf 7896161319033439420456) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076798001593970114710) (lf 9371927890719907987540) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259286072) (lf 9224011624975863758860) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 130304007577771) (lf 9371729699350954491928) (lf 1107975676206022692) (lf 130304007577771)) (node (lf 46734412161093) (lf 7896134299634698403884) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369947) (lf 1157518573057687578) (lf 8389369947) (lf 8389369947)) (node (lf 1056895) (lf 8707773006888699510796) (lf 1056895) (lf 1056895)))) (node (node (node (lf 113261375783055) (lf 3490139) (lf 93468420816916) (lf 113261375783055)) (node (lf 64324987412501) (lf 8043555121041219354652) (lf 134151828045866) (lf 64324987412501)) (node (lf 52232104501263) (lf 8043708256622689763380) (lf 52232104501263) (lf 52232104501263)) (node (lf 15906726059) (lf 1098989368410800202) (lf 15906726059) (lf 15906726059))) (node (node (lf 972878684850651272) (lf 9150287701274697891856) (lf 801723201607843862) (lf 972878684850651272)) (node (lf 3825639465) (lf 9371720700947792756776) (lf 7748542346939895201862) (lf 3825639465)) (node (lf 102762974726248130400632900) (lf 9371900854828492554298) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16309182643) (lf 9076536749378697986056) (lf 16309182643) (lf 16309182643))) (node (node (lf 126456052383911) (lf 6715317487938654404632) (lf 108861986488346) (lf 126456052383911)) (node (lf 12685058221) (lf 7527055302971760164908) (lf 12685058221) (lf 12685058221)) (node (lf 14564368585) (lf 738665114336788488) (lf 14564368585) (lf 14564368585)) (node (lf 140204713140467) (lf 6125012663782550487052) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 8707709976289488437388) (lf 7896026202248525037592) (lf 8707809048879858073636) (lf 8707709976289488437388)) (node (lf 126458200129735) (lf 7379508373079091216430) (lf 126458200129735) (lf 126458200129735)) (node (lf 14832738461) (lf 945846087204503585) (lf 14832738461) (lf 14832738461)) (node (lf 3440913) (lf 81373390077966) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 40133852274697) (lf 3391789) (lf 9530015758) (lf 40133852274697)) (node (lf 12819226791) (lf 7600977376260437671960) (lf 11140628518) (lf 12819226791)) (node (lf 118761216090248) (lf 8043699246124900122670) (lf 118761216090248) (lf 118761216090248)) (node (lf 778329) (lf 11408850977) (lf 778329) (lf 778329))) (node (node (lf 46731190542357) (lf 3449251) (lf 108861583835156) (lf 46731190542357)) (node (lf 134702591025317) (lf 7527091322972686172188) (lf 111062620389426) (lf 134702591025317)) (node (lf 14966972559) (lf 9297996782744185028662) (lf 14966972559) (lf 14966972559)) (node (lf 139104396091565) (lf 5460866824533992112136) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 86322065875085) (lf 7895981161854204739600) (lf 9002920917566147346454) (lf 86322065875085)) (node (lf 34638576050203) (lf 7527091329569755938856) (lf 134153975529546) (lf 34638576050203)) (node (lf 65427317907539) (lf 9298140907827865796680) (lf 65427317907539) (lf 65427317907539)) (node (lf 2023543) (lf 909801896486141960) (lf 2023543) (lf 2023543))) (node (node (lf 828759099802157192) (lf 7822176175558769311768) (lf 91270471270436) (lf 828759099802157192)) (node (lf 17114325175) (lf 7822239236948668891180) (lf 17114325175) (lf 17114325175)) (node (lf 67626072694811) (lf 1062926485121409036) (lf 67626072694811) (lf 67626072694811)) (node (lf 114852675792886373586534460) (lf 7453232280287582666764) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 24740957921293) (lf 3522875) (lf 675621312529612820) (lf 24740957921293)) (node (lf 11879702673) (lf 8043744270026546003992) (lf 135251071254566) (lf 11879702673)) (node (lf 51132458688581) (lf 7600878312461798129716) (lf 51132458688581) (lf 51132458688581)) (node (lf 2105567) (lf 115454224400417) (lf 2105567) (lf 2105567))) (node (node (lf 14295670933) (lf 3506559) (lf 135249863294996) (lf 14295670933)) (node (lf 93696104730989123407855654) (lf 7600977378459460927516) (lf 909835981346619460) (lf 93696104730989123407855654)) (node (lf 14027448465) (lf 7896161326730020814902) (lf 14027448465) (lf 14027448465)) (node (lf 17114685615) (lf 9002650693891923230728) (lf 17114685615) (lf 17114685615))) (node (node (lf 122058542629014) (lf 7527091316375616405520) (lf 738675005847797786) (lf 122058542629014)) (node (lf 138001528610995) (lf 9371846801737359360040) (lf 135256305746036) (lf 138001528610995)) (node (lf 135804250415255) (lf 9372062994310682837068) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204310421719) (lf 129751499767816) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 26941055131661) (lf 9297933715856727310360) (lf 7748434241857140441124) (lf 26941055131661)) (node (lf 96718788214909369626001440) (lf 7896107278036934131756) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 120410684874907) (lf 9932382228) (lf 120410684874907) (lf 120410684874907)) (node (lf 69827243728991) (lf 945832893065232396) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 112711552966797) (lf 3359055) (lf 90169885884436) (lf 112711552966797)) (node (lf 133603213615283) (lf 7895963154052764991516) (lf 1125993373518823466) (lf 133603213615283)) (node (lf 130306960629901) (lf 7896107282434980642868) (lf 130306960629901) (lf 130306960629901)) (node (lf 958501) (lf 17248600134) (lf 958501) (lf 958501))) (node (node (lf 48932092846101) (lf 9297843639466133225488) (lf 9002749780780306956310) (lf 48932092846101)) (node (lf 135801968320663) (lf 9372062967922403770396) (lf 1108000964973576260) (lf 135801968320663)) (node (lf 133055538430163) (lf 9371846811632964010042) (lf 133055538430163) (lf 133055538430163)) (node (lf 16175177905) (lf 693629113969360904) (lf 16175177905) (lf 16175177905))) (node (node (lf 98967590600869) (lf 7896161305839299887120) (lf 97866870046746) (lf 98967590600869)) (node (lf 4094124061) (lf 8043744278822639026216) (lf 4094124061) (lf 4094124061)) (node (lf 8120901719) (lf 9371927891819419615318) (lf 8120901719) (lf 8120901719)) (node (lf 1153058410315284664) (lf 666609715228344332) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 130304812884139) (lf 7527082313574408159256) (lf 108862657576996) (lf 130304812884139)) (node (lf 46184589230149) (lf 8043735273822407524396) (lf 46184589230149) (lf 46184589230149)) (node (lf 6241820701) (lf 1157540563290570778) (lf 6241820701) (lf 6241820701)) (node (lf 2105599) (lf 9224317869750525509644) (lf 2105599) (lf 2105599)))) (node (node (node (lf 44531361882121) (lf 3473761) (lf 801722102096216084) (lf 44531361882121)) (node (lf 64325524299813) (lf 7379481341585722294300) (lf 9076861027243566923818) (lf 64325524299813)) (node (lf 12322848423588720590862) (lf 8043735278220454035508) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16846250187) (lf 17248698450) (lf 16846250187) (lf 16846250187))) (node (node (lf 6040027163) (lf 6641584550441164013584) (lf 9224173760060007530518) (lf 6040027163)) (node (lf 8120639529) (lf 7527055300772736909352) (lf 9224281872839343685702) (lf 8120639529)) (node (lf 134704738771155) (lf 8855419042361449857082) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727597867061) (lf 91268592222216) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 22542605918217) (lf 7600761203478323494936) (lf 111061009776666) (lf 22542605918217)) (node (lf 16980091053) (lf 6715425585324827770924) (lf 16980091053) (lf 16980091053)) (node (lf 14564270233) (lf 9127075848) (lf 14564270233) (lf 14564270233)) (node (lf 139105067229371) (lf 7748326142271943819276) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 25841409253391) (lf 7379535382582227583000) (lf 129753378816036) (lf 25841409253391)) (node (lf 48933166964805) (lf 7896017207143898185774) (lf 48933166964805) (lf 48933166964805)) (node (lf 6376087631) (lf 1157554857613033508) (lf 6376087631) (lf 6376087631)) (node (lf 3375385) (lf 675618013994729486) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 39585103151113) (lf 3359023) (lf 1125977980356034574) (lf 39585103151113)) (node (lf 3288719405) (lf 9298077831044803428376) (lf 7748524314949199642662) (lf 3288719405)) (node (lf 6040420427) (lf 8043735274921919152174) (lf 6040420427) (lf 6040420427)) (node (lf 761945) (lf 1157562554597195818) (lf 761945) (lf 761945))) (node (node (lf 46181367611413) (lf 3375485) (lf 9224263830953043476500) (lf 46181367611413)) (node (lf 9002857885867424759972) (lf 7379535384781250838556) (lf 9002956961756329164850) (lf 9002857885867424759972)) (node (lf 5436465225) (lf 7896107283534492270646) (lf 5436465225) (lf 5436465225)) (node (lf 1080994218401956012) (lf 6567671468958578475016) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 990878240020267148) (lf 9297933711458680799248) (lf 9224317875248083648534) (lf 990878240020267148)) (node (lf 67623924949035) (lf 7379535391378320605224) (lf 9224471026222716846154) (lf 67623924949035)) (node (lf 65427317907527) (lf 9372081006510169096264) (lf 65427317907527) (lf 65427317907527)) (node (lf 69826975031351) (lf 1098953083654275080) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 3087368235) (lf 6420241640352802766872) (lf 765702101170208804) (lf 3087368235)) (node (lf 516157) (lf 7379535393577343860780) (lf 516157) (lf 516157)) (node (lf 104576584825608357357895706) (lf 17248141326) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067180221) (lf 6567806579146423091212) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 24191134990349) (lf 3473729) (lf 8707538824106122330132) (lf 24191134990349)) (node (lf 16174686381) (lf 9298140881439586730008) (lf 7453286339975785627690) (lf 16174686381)) (node (lf 59928551710733) (lf 9371765743541136310324) (lf 59928551710733) (lf 59928551710733)) (node (lf 1777873) (lf 2105412) (lf 1777873) (lf 1777873))) (node (node (lf 3624075287) (lf 6346364587667236257808) (lf 9224470996535902896148) (lf 3624075287)) (node (lf 101717107957911) (lf 9298077833243826683932) (lf 1098987168514752580) (lf 101717107957911)) (node (lf 16174948553) (lf 9298122883533751631926) (lf 16174948553) (lf 16174948553)) (node (lf 1144046262452797646) (lf 7305577260705321746440) (lf 1144046262452797646) (lf 1144046262452797646))) (node (node (lf 270361) (lf 7822257235954015617040) (lf 9224110711864247484442) (lf 270361)) (node (lf 138001260109995) (lf 8043699242826365239336) (lf 9224471044914414518380) (lf 138001260109995)) (node (lf 118211661586583) (lf 9298122896727891165262) (lf 118211661586583) (lf 118211661586583)) (node (lf 9372063017957968363702) (lf 9003074032256896827400) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 59926403964941) (lf 6862972505321892069400) (lf 9076599815166644076580) (lf 59926403964941)) (node (lf 2105535) (lf 9298059827641410191404) (lf 2105535) (lf 2105535)) (node (lf 8191345281055680184474) (lf 1157559254585868308) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14093889002893308837950) (lf 1107962482066489356) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 3087138831) (lf 3391829) (lf 7748380189865518874644) (lf 3087138831)) (node (lf 133053122248883) (lf 6641602571436743295004) (lf 9002902914162754109482) (lf 133053122248883)) (node (lf 8707854109071898132620) (lf 7600977391653600460852) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1892551) (lf 1126008766681628705) (lf 1892551) (lf 1892551))) (node (node (lf 84628054252200188107194376) (lf 6641530507245635469328) (lf 91269531746326) (lf 84628054252200188107194376)) (node (lf 9076626847213796245654) (lf 6715389554328785485864) (lf 16509747268) (lf 9076626847213796245654)) (node (lf 48933972369429) (lf 8043699252721969889338) (lf 48933972369429) (lf 48933972369429)) (node (lf 16846332147) (lf 6125057697579801018376) (lf 16846332147) (lf 16846332147))) (node (node (lf 3087335463) (lf 9371927853336512643088) (lf 891797393312874522) (lf 3087335463)) (node (lf 8389107765) (lf 9371927866530652176424) (lf 8389107765) (lf 8389107765)) (node (lf 5973385241) (lf 9372081016405773746266) (lf 5973385241) (lf 5973385241)) (node (lf 2056315) (lf 9002677717688710758412) (lf 2056315) (lf 2056315))) (node (node (lf 130304812884133) (lf 8043591147639215128600) (lf 9224263839749136498724) (lf 130304812884133)) (node (lf 5771952199) (lf 9298122878036193493036) (lf 5771952199) (lf 5771952199)) (node (lf 14832853205) (lf 1157562553523453978) (lf 14832853205) (lf 14832853205)) (node (lf 3416479) (lf 137448349712396) (lf 3416479) (lf 3416479)))) (node (node (node (lf 82209907429036952849055752) (lf 3506533) (lf 9002812830075578630164) (lf 82209907429036952849055752)) (node (lf 93091568025198314593337364) (lf 6715425576528734748700) (lf 891810587452407858) (lf 93091568025198314593337364)) (node (lf 14027448519) (lf 9298122882434240004148) (lf 14027448519) (lf 14027448519)) (node (lf 8389533805) (lf 1157562557281550418) (lf 8389533805) (lf 8389533805))) (node (node (lf 14698127515) (lf 7822176171160722800656) (lf 10066886678) (lf 14698127515)) (node (lf 12416639129) (lf 8043564134837543878696) (lf 9076743949046417866822) (lf 12416639129)) (node (lf 134704470319253) (lf 9372080998813587701818) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104933028083) (lf 7453250292487068925960) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10920724719606218145800) (lf 8855139800492854706200) (lf 134150754304026) (lf 10920724719606218145800)) (node (lf 4228341815) (lf 7600869300864496861228) (lf 4228341815) (lf 4228341815)) (node (lf 51133398278219) (lf 1157506477490077708) (lf 51133398278219) (lf 51133398278219)) (node (lf 140204578660539) (lf 6125057699778824273932) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 97318524510375) (lf 7896044216647034552344) (lf 9076861023945032040484) (lf 97318524510375)) (node (lf 44535120437257) (lf 7896026214343152943150) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523604047) (lf 1157522971909570598) (lf 8523604047) (lf 8523604047)) (node (lf 3490073) (lf 84671925010446) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 1351817) (lf 3473693) (lf 9002776797980024717326) (lf 1351817)) (node (lf 11879702671) (lf 7600959361861928157208) (lf 7305676356389798494246) (lf 11879702671)) (node (lf 114912455614601) (lf 7527172397661583638574) (lf 114912455614601) (lf 114912455614601)) (node (lf 14967038159) (lf 17248337958) (lf 14967038159) (lf 14967038159))) (node (node (lf 792713258540826760) (lf 3457393) (lf 945837291111743508) (lf 792713258540826760)) (node (lf 134702591025331) (lf 7822230220953321111580) (lf 1098976173398458418) (lf 134702591025331)) (node (lf 113813078204559) (lf 9372062981116543303732) (lf 113813078204559) (lf 113813078204559)) (node (lf 7315497005) (lf 1157559260491448428) (lf 7315497005) (lf 7315497005))) (node (node (lf 15944730714125) (lf 6420241635954756255760) (lf 108861718052886) (lf 15944730714125)) (node (lf 12416524441) (lf 7600869298665473605672) (lf 9224434995226674561094) (lf 12416524441)) (node (lf 1098999269653364884) (lf 7896161336625625464904) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905641074869) (lf 7305712368694143107080) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 97318121824393) (lf 6420223625954293252120) (lf 9076897047244492931098) (lf 97318121824393)) (node (lf 8523341871) (lf 9150395803058917769260) (lf 8523341871) (lf 8523341871)) (node (lf 52232909905995) (lf 76974471544844) (lf 52232909905995) (lf 52232909905995)) (node (lf 9298289549712696230074) (lf 7748371178268217606156) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 13490135177) (lf 3506485) (lf 9002956941965119864846) (lf 13490135177)) (node (lf 3288702993) (lf 9298086838244058185752) (lf 111061815083046) (lf 3288702993)) (node (lf 119860593524939) (lf 9371909855430677545006) (lf 119860593524939) (lf 119860593524939)) (node (lf 1056857) (lf 17248436274) (lf 1056857) (lf 1056857))) (node (node (lf 117108525703317) (lf 3506557) (lf 9224281845351552991252) (lf 117108525703317)) (node (lf 65424767508531) (lf 9371783744745506291740) (lf 135251876560946) (lf 65424767508531)) (node (lf 5436448785) (lf 7822338321638029361206) (lf 5436448785) (lf 5436448785)) (node (lf 17114734823) (lf 9002641686692668473352) (lf 17114734823) (lf 17114734823))) (node (node (lf 12819062935) (lf 7379508356586416799760) (lf 9003074039953478221846) (lf 12819062935)) (node (lf 103916399648939) (lf 7527172394363048755240) (lf 9003074072938827055186) (lf 103916399648939)) (node (lf 103367511432038939215151126) (lf 9371900864724097204300) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775538391) (lf 111059801817096) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 129205167055019) (lf 7527046284777389129752) (lf 8707628904894762926116) (lf 129205167055019)) (node (lf 499761) (lf 8043618180232095678508) (lf 499761) (lf 499761)) (node (lf 138003542139083) (lf 81368424128532) (lf 138003542139083) (lf 138003542139083)) (node (lf 139104127525053) (lf 9224137725765430362124) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 11611021453) (lf 3457353) (lf 7453178241490100633620) (lf 11611021453)) (node (lf 1466419) (lf 9372080980121890029592) (lf 891806189405896746) (lf 1466419)) (node (lf 100344827939109294114897932) (lf 7896044232040197341236) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1990887) (lf 141303619682372) (lf 1990887) (lf 1990887))) (node (node (lf 14429659287) (lf 7526956208386795044880) (lf 6567779563046216957974) (lf 14429659287)) (node (lf 105015642841239) (lf 8043735265026314502172) (lf 1062960569982206020) (lf 105015642841239)) (node (lf 5772050515) (lf 9372062982216054931510) (lf 5772050515) (lf 5772050515)) (node (lf 1144042963649282222) (lf 6051207670890045292552) (lf 1144042963649282222) (lf 1144042963649282222))) (node (node (lf 3557105701) (lf 9298059812248247402512) (lf 8707610884998695272474) (lf 3557105701)) (node (lf 9224227824150620029082) (lf 8855364989270316662824) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9076798002144061571222) (lf 9298122900026426048596) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2039929) (lf 639588117464072204) (lf 2039929) (lf 2039929))) (node (node (lf 90673421238059478307602444) (lf 7895990173451506008088) (lf 11006410788) (lf 90673421238059478307602444)) (node (lf 2105529) (lf 8043699245025388494892) (lf 2105529) (lf 2105529)) (node (lf 1810525) (lf 1157559254720086038) (lf 1810525) (lf 1810525)) (node (lf 17114816703) (lf 9002902897670079692812) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 13892722831) (lf 3359067) (lf 7305676346494193844244) (lf 13892722831)) (node (lf 33538661834773) (lf 7600833263271384809500) (lf 9002956957358282653738) (lf 33538661834773)) (node (lf 44535523106831) (lf 9371864822732938641460) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941739) (lf 1062960571391770698) (lf 1941739) (lf 1941739))) (node (node (lf 828746454143238280) (lf 7822122127965194256400) (lf 93468555034646) (lf 828746454143238280)) (node (lf 3825655849) (lf 7822194198753371848744) (lf 1108019656671526980) (lf 3825655849)) (node (lf 64327135158293) (lf 7896161328929044070458) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880243) (lf 90169080578056) (lf 16577880243) (lf 16577880243))) (node (node (lf 100067236446375) (lf 6346382606463792283672) (lf 1098962979258925082) (lf 100067236446375)) (node (lf 12685107373) (lf 6641611587432091074604) (lf 12685107373) (lf 12685107373)) (node (lf 14564384969) (lf 1157502079175065608) (lf 14564384969) (lf 14564384969)) (node (lf 69277555056698) (lf 8707538819708075819020) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 8707655931444491223180) (lf 7527091320773662916632) (lf 9076707901557701165092) (lf 8707655931444491223180)) (node (lf 1035945575865450695) (lf 9150666019036560490540) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16980353237) (lf 90164517175329) (lf 16980353237) (lf 16980353237)) (node (lf 3383707) (lf 9224479999337111142412) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 90169886736520) (lf 3424553) (lf 891790796243107854) (lf 90169886736520)) (node (lf 12819226795) (lf 8855337958876459368472) (lf 97867675353126) (lf 12819226795)) (node (lf 114362699792520) (lf 9371846805035894243374) (lf 114362699792520) (lf 114362699792520)) (node (lf 1827023) (lf 1157522972178006058) (lf 1827023) (lf 1827023))) (node (node (lf 936845489248239752) (lf 3375481) (lf 1107966880113000468) (lf 936845489248239752)) (node (lf 99517816152213) (lf 9371756723147742019612) (lf 7748524321546269409330) (lf 99517816152213)) (node (lf 14966972615) (lf 7822257256844736544822) (lf 14966972615) (lf 14966972615)) (node (lf 139104127639757) (lf 1126034055449444385) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 85837127663781805736280084) (lf 7527046280379342618640) (lf 7748542320551616135190) (lf 85837127663781805736280084)) (node (lf 1531963) (lf 9371756729744811786280) (lf 115462277578826) (lf 1531963)) (node (lf 65426915254355) (lf 9371900862525073948744) (lf 65426915254355) (lf 65426915254355)) (node (lf 1117027414004367540) (lf 9076599799773481287688) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 792726454291169416) (lf 7379454317788934766616) (lf 747687702660694052) (lf 792726454291169416)) (node (lf 17114325179) (lf 7379517379178834346028) (lf 17114325179) (lf 17114325179)) (node (lf 52232909840411) (lf 945832896219463692) (lf 52232909840411) (lf 52232909840411)) (node (lf 114852675792889672658419772) (lf 6567788564747913576460) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 110512261243017) (lf 3359035) (lf 137448483930126) (lf 110512261243017)) (node (lf 7583703057) (lf 8855392002071987912728) (lf 9224317884044176670758) (lf 7583703057)) (node (lf 1679437) (lf 6863008549512073887796) (lf 1679437) (lf 1679437)) (node (lf 1827037) (lf 108856349327393) (lf 1827037) (lf 1827037))) (node (node (lf 12147990677) (lf 3408255) (lf 9224317874148572020756) (lf 12147990677)) (node (lf 65424633258007) (lf 8855337961075482624028) (lf 9224434984231558283314) (lf 65424633258007)) (node (lf 14027448525) (lf 9371864823832450269238) (lf 14027448525) (lf 14027448525)) (node (lf 17114734767) (lf 7453124191697502322696) (lf 17114734767) (lf 17114734767))) (node (node (lf 14966513807) (lf 7896017190651223769104) (lf 9224480004834669281302) (lf 14966513807)) (node (lf 138001394393243) (lf 8043681228427855724584) (lf 134156257230956) (lf 138001394393243)) (node (lf 119311441748119) (lf 9298140910026889052236) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775440087) (lf 9224281838754483224584) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 128655344107691) (lf 8043555118842196099096) (lf 801730898189238308) (lf 128655344107691)) (node (lf 1056825) (lf 7527172396562072010796) (lf 1056825) (lf 1056825)) (node (lf 138003676356811) (lf 891794098737430548) (lf 138003676356811) (lf 138003676356811)) (node (lf 9445872513899808129212) (lf 9224173754562449391628) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11611119757) (lf 3457357) (lf 9224065672569438814228) (lf 11611119757)) (node (lf 3892740147) (lf 7527028272577902870556) (lf 1062942977796112426) (lf 3892740147)) (node (lf 121509793849485) (lf 7527172400960118521908) (lf 121509793849485) (lf 121509793849485)) (node (lf 892997) (lf 909835981346619425) (lf 892997) (lf 892997))) (node (node (lf 1253401) (lf 8043465042451602014224) (lf 7748371183765775745046) (lf 1253401)) (node (lf 135801968418967) (lf 9371909845535072895004) (lf 14093533252) (lf 135801968418967)) (node (lf 1089990970954121427) (lf 8043681238323460374586) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1657395039200477232) (lf 9002686722688942260232) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 11611218085) (lf 9371864802941729341456) (lf 8707628899397204787226) (lf 11611218085)) (node (lf 1548349) (lf 8043735271623384268840) (lf 1548349) (lf 1548349)) (node (lf 1777753) (lf 9372026969911710318676) (lf 1777753) (lf 1777753)) (node (lf 13872528070710125068344) (lf 5682263784414951669772) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 103915460059301) (lf 6715425574329711493144) (lf 1125990074983940132) (lf 103915460059301)) (node (lf 5167980613) (lf 8043708252224643252268) (lf 5167980613) (lf 5167980613)) (node (lf 6241869853) (lf 1157522971104264218) (lf 6241869853) (lf 6241869853)) (node (lf 1056893) (lf 9002920912068589207564) (lf 1056893) (lf 1056893)))) (node (node (node (lf 1187857) (lf 3375457) (lf 8707628896098669903892) (lf 1187857)) (node (lf 31339638464533) (lf 9371720694350722990108) (lf 135251339690026) (lf 31339638464533)) (node (lf 12322848423588720623686) (lf 9298086853637220974644) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 2056427) (lf 1126010966175072330) (lf 2056427) (lf 2056427))) (node (node (lf 1269787) (lf 9371648630159615164432) (lf 7748434234160559046678) (lf 1269787)) (node (lf 3825639449) (lf 6641611585233067819048) (lf 111063962566726) (lf 3825639449)) (node (lf 102762089264516544363790356) (lf 8043744288718243676218) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007157) (lf 9224110701968642834440) (lf 2007157) (lf 2007157))) (node (node (lf 126456052433063) (lf 6862891440528599253016) (lf 9002902905366661087258) (lf 126456052433063)) (node (lf 12685058205) (lf 7600842279266732589100) (lf 12685058205) (lf 12685058205)) (node (lf 16711885013) (lf 74775448289288) (lf 16711885013) (lf 16711885013)) (node (lf 140204713140443) (lf 6272586616372495335436) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1433647) (lf 8043600154838469885976) (lf 9002956954059747770404) (lf 1433647)) (node (lf 126458200178887) (lf 7527082325669036064814) (lf 126458200178887) (lf 126458200178887)) (node (lf 16980353181) (lf 11006148641) (lf 16980353181) (lf 16980353181)) (node (lf 3457297) (lf 8707529813608332689422) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 40134926016521) (lf 3440941) (lf 1062927584633323534) (lf 40134926016521)) (node (lf 11745419407) (lf 7822338305145354944536) (lf 1062940778772856870) (lf 11745419407)) (node (lf 1663051) (lf 9371864819434403758126) (lf 1663051) (lf 1663051)) (node (lf 778321) (lf 17248370730) (lf 778321) (lf 778321))) (node (node (lf 46732801155093) (lf 3473785) (lf 8707754996888236507156) (lf 46732801155093)) (node (lf 134702859460773) (lf 7822239228152575868956) (lf 9076707909254282559538) (lf 134702859460773)) (node (lf 8191291231262545068174) (lf 9371783759039157452854) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057627309) (lf 5682227753418909384712) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 103914386186389) (lf 8043555114444149587984) (lf 9076707893861119770646) (lf 103914386186389)) (node (lf 67624193450027) (lf 7822239234749645635624) (lf 135253487173706) (lf 67624193450027)) (node (lf 65426781003847) (lf 9371927884122838220872) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827109511255) (lf 945830694041976840) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1400875) (lf 7895963151853741735960) (lf 8707610890496253411364) (lf 1400875)) (node (lf 1564847) (lf 7896026213243641315372) (lf 1564847) (lf 1564847)) (node (lf 67626072629275) (lf 1157554856002420748) (lf 67626072629275) (lf 67626072629275)) (node (lf 139105067245805) (lf 91268860657676) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 42333143965709) (lf 3375425) (lf 7453160227091591118868) (lf 42333143965709)) (node (lf 16174686383) (lf 8855401009271242670104) (lf 137450094542886) (lf 16174686383)) (node (lf 59928551710789) (lf 7822239241346715402292) (lf 59928551710789) (lf 59928551710789)) (node (lf 1810649) (lf 115457378631748) (lf 1810649) (lf 1810649))) (node (node (lf 954862087519273109) (lf 3539327) (lf 137448886583316) (lf 954862087519273109)) (node (lf 93696104730989123407855638) (lf 7822338307344378200092) (lf 945864778902454340) (lf 93696104730989123407855638)) (node (lf 14027432137) (lf 9298113876334496874550) (lf 14027432137) (lf 14027432137)) (node (lf 17114652879) (lf 5682263782215928414216) (lf 17114652879) (lf 17114652879))) (node (node (lf 122058542629006) (lf 9371765723749927010320) (lf 7453223280784909303834) (lf 122058542629006)) (node (lf 138001528610987) (lf 7600977385056530694184) (lf 137455329034356) (lf 138001528610987)) (node (lf 122609976631495) (lf 9372081008709192351820) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204310421687) (lf 134149546344456) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 24741897609229) (lf 9371720692151699734552) (lf 97867541135396) (lf 24741897609229)) (node (lf 1564861) (lf 8043681230626878980140) (lf 1564861) (lf 1564861)) (node (lf 138003407855771) (lf 17248190484) (lf 138003407855771) (lf 138003407855771)) (node (lf 14093889002893577470014) (lf 9395798028) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 918828892453732493) (lf 3457359) (lf 9002749779680795328532) (lf 918828892453732493)) (node (lf 133603213631667) (lf 8043537106642709839900) (lf 7453376411968333201450) (lf 133603213631667)) (node (lf 1062970472298815690) (lf 8043681235024925491252) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 565285) (lf 1062958370958917665) (lf 565285) (lf 565285))) (node (node (lf 84628054144109948558278664) (lf 9371630615761105649680) (lf 9076536757075279380502) (lf 84628054144109948558278664)) (node (lf 7010591510958326464662) (lf 9372080982320913285148) (lf 1126015363751493700) (lf 7010591510958326464662)) (node (lf 133055538446547) (lf 7600977394952135344186) (lf 133055538446547) (lf 133055538446547)) (node (lf 16174948529) (lf 84671522357256) (lf 16174948529) (lf 16174948529))) (node (node (lf 1368103) (lf 8043735258429244735504) (lf 8707664928194223816730) (lf 1368103)) (node (lf 8389107771) (lf 8855401018067335692328) (lf 8389107771) (lf 8389107771)) (node (lf 5973401625) (lf 9372026971011221946454) (lf 5973401625) (lf 5973401625)) (node (lf 9445854497302812229816) (lf 7453151215494289850380) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 130303739125901) (lf 7600869289869380583448) (lf 8707755005684329529380) (lf 130303739125901)) (node (lf 1630279) (lf 9298113870836938735660) (lf 1630279) (lf 1630279)) (node (lf 8389369933) (lf 17248239642) (lf 8389369933) (lf 8389369933)) (node (lf 2105597) (lf 129751768203276) (lf 2105597) (lf 2105597)))) (node (node (node (lf 82209907356971112272592904) (lf 3490145) (lf 7453286327881157722132) (lf 82209907356971112272592904)) (node (lf 64324987297813) (lf 7527055294175667142684) (lf 9224434979833511772202) (lf 64324987297813)) (node (lf 114912858300615) (lf 9298113875234985246772) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846250155) (lf 1157554860700041298) (lf 16846250155) (lf 16846250155))) (node (node (lf 49481915793435) (lf 7379454313390888255504) (lf 891795194289618966) (lf 49481915793435)) (node (lf 8120639513) (lf 7600842277067709333544) (lf 115462009143366) (lf 8120639513)) (node (lf 119311307530389) (lf 9371927876426256826426) (lf 119311307530389) (lf 119311307530389)) (node (lf 66528305913909) (lf 8707610875103090622472) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 26940786663433) (lf 7822122132363240767512) (lf 115459056353306) (lf 26940786663433)) (node (lf 16980091037) (lf 6862999537914772619308) (lf 16980091037) (lf 16980091037)) (node (lf 16711884953) (lf 17248092168) (lf 16711884953) (lf 16711884953)) (node (lf 139105067163867) (lf 84671790792716) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 11142112670088899674150) (lf 7527109335172172431384) (lf 134151425392676) (lf 11142112670088899674150)) (node (lf 40136939708425) (lf 8043591159733843034158) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523604059) (lf 1157559255659610148) (lf 8523604059) (lf 8523604059)) (node (lf 3408153) (lf 82472901722126) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 10268844169) (lf 3506479) (lf 108861181181966) (lf 10268844169)) (node (lf 3288719401) (lf 9371864807339775852568) (lf 108862791794726) (lf 3288719401)) (node (lf 6040436811) (lf 9298113871936450363438) (lf 6040436811) (lf 6040436811)) (node (lf 761937) (lf 97861098684449) (lf 761937) (lf 761937))) (node (node (lf 46182978224149) (lf 3391869) (lf 7748542319452104507412) (lf 46182978224149)) (node (lf 9002857885867424759956) (lf 7527109337371195686940) (lf 9076743938051301589042) (lf 9002857885867424759956)) (node (lf 7583965263) (lf 8043681236124437119030) (lf 7583965263) (lf 7583965263)) (node (lf 1135037413930401964) (lf 630578719186059272) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 990895282651873428) (lf 9371720687753653223440) (lf 129752439291926) (lf 990895282651873428)) (node (lf 67623924949019) (lf 7527109343968265453608) (lf 129756465823826) (lf 67623924949019)) (node (lf 52232641372183) (lf 7896134317226884448332) (lf 52232641372183) (lf 52232641372183)) (node (lf 69277286588502) (lf 1107960283043233800) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 3892674603) (lf 6641602569237720039448) (lf 7305676355290286866468) (lf 3892674603)) (node (lf 516153) (lf 7527109346167288709164) (lf 516153) (lf 516153)) (node (lf 104576584816600607743361050) (lf 1062927584633036814) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 139105067049149) (lf 765688907030675468) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 41783321034765) (lf 3506497) (lf 9002686729286012026900) (lf 41783321034765)) (node (lf 11879653521) (lf 9371927857734559154200) (lf 7748434245155675324458) (lf 11879653521)) (node (lf 44535388872717) (lf 7379535397975390371892) (lf 44535388872717) (lf 44535388872717)) (node (lf 2105561) (lf 129749620391969) (lf 2105561) (lf 2105561))) (node (node (lf 5771558935) (lf 6420151563962208682000) (lf 693636810550755350) (lf 5771558935)) (node (lf 135802102669491) (lf 9371864809538799108124) (lf 1107994367903711300) (lf 135802102669491)) (node (lf 14027399313) (lf 9371909859828724056118) (lf 14027399313) (lf 14027399313)) (node (lf 1144046262452797614) (lf 7453151213295266594824) (lf 1144046262452797614) (lf 1144046262452797614))) (node (node (lf 270353) (lf 8043618164838932889616) (lf 747682205102555162) (lf 270353)) (node (lf 138001260109979) (lf 9371864816135868874792) (lf 9224480056511715786868) (lf 138001260109979)) (node (lf 135804116164759) (lf 9371927887421373104206) (lf 135804116164759) (lf 135804116164759)) (node (lf 9372063017957968232630) (lf 9076861008551869251592) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 33538124849165) (lf 7379481339386699038744) (lf 9224173767756588924964) (lf 33538124849165)) (node (lf 1548473) (lf 9371846803936382615596) (lf 1548473) (lf 1548473)) (node (lf 9224371956933029675162) (lf 1125981278890631188) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114816759) (lf 1125976880844406796) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 5234622479) (lf 3424597) (lf 91269397528596) (lf 5234622479)) (node (lf 133053390684339) (lf 6715389547731715719196) (lf 111062083518506) (lf 133053390684339)) (node (lf 1062970472097464460) (lf 7822338320538517733428) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1892519) (lf 945866981079924810) (lf 1892519) (lf 1892519))) (node (node (lf 84122774184073) (lf 6862891436130552741904) (lf 8707610882799672016918) (lf 84122774184073)) (node (lf 9076653869361651826838) (lf 6862963506918730334248) (lf 16778215492) (lf 9076653869361651826838)) (node (lf 51132995625029) (lf 9298077849736501100602) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662547) (lf 6272631650169745866760) (lf 16443662547) (lf 16443662547))) (node (node (lf 3624206375) (lf 9372026932528314974224) (lf 909811792090791962) (lf 3624206375)) (node (lf 4094009373) (lf 9298239969427482083368) (lf 4094009373) (lf 4094009373)) (node (lf 8120901705) (lf 9372063014101892137072) (lf 8120901705) (lf 8120901705)) (node (lf 69827377979483) (lf 9224038646573628030988) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 130303739076749) (lf 9297969744653746339864) (lf 7748542328248197529636) (lf 130303739076749)) (node (lf 5772001351) (lf 9371909854331165917228) (lf 5772001351) (lf 5772001351)) (node (lf 14832853197) (lf 747687700647411745) (lf 14832853197) (lf 14832853197)) (node (lf 3449251) (lf 9003074034455920082956) (lf 3449251) (lf 3449251)))) (node (node (node (lf 79724190736521) (lf 3539301) (lf 9076599806370551054356) (lf 79724190736521)) (node (lf 93091568007182266614972436) (lf 6862999529118679597084) (lf 909824986230325298) (lf 93091568007182266614972436)) (node (lf 114912858267791) (lf 9371909858729212428340) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584194637) (lf 17248911468) (lf 7584194637) (lf 7584194637))) (node (node (lf 120409073885339) (lf 7895963147455695224848) (lf 1062931982679834646) (lf 120409073885339)) (node (lf 16711622839) (lf 9371729708147047514152) (lf 129755660517446) (lf 16711622839)) (node (lf 1098999269854716114) (lf 7822338331533634011208) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905641320661) (lf 93467615510536) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10920724719606218129416) (lf 9150287705672744402968) (lf 135250265948186) (lf 10920724719606218129416)) (node (lf 4228341807) (lf 7822230229749414133804) (lf 4228341807) (lf 4228341807)) (node (lf 67626206978131) (lf 1157509776025010188) (lf 67626206978131) (lf 67626206978131)) (node (lf 9372081034555501134042) (lf 6272631652368769122316) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 97318524510351) (lf 8043618169236979400728) (lf 9224434976534976888868) (lf 97318524510351)) (node (lf 48933166948361) (lf 9150404811357684154414) (lf 48933166948361) (lf 48933166948361)) (node (lf 14967070935) (lf 1157533967026012198) (lf 14967070935) (lf 14967070935)) (node (lf 3522841) (lf 90169483231246) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 1220749) (lf 3490077) (lf 801718803561332750) (lf 1220749)) (node (lf 96218744414351) (lf 7822320290746845429784) (lf 93469628776486) (lf 96218744414351)) (node (lf 119310502125705) (lf 7600959373956556062766) (lf 119310502125705) (lf 119310502125705)) (node (lf 17114587351) (lf 1062940778772611105) (lf 17114587351) (lf 17114587351))) (node (node (lf 936828446616682632) (lf 3482023) (lf 9932668948) (lf 936828446616682632)) (node (lf 103915996995749) (lf 7896017197248293535772) (lf 1107983372787417138) (lf 103915996995749)) (node (lf 14966972619) (lf 9372080995515052818484) (lf 14966972619) (lf 14966972619)) (node (lf 68726792233005) (lf 1126029657402867745) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 51129237020685) (lf 6641602564839673528336) (lf 8707754997987748134934) (lf 51129237020685)) (node (lf 16711622825) (lf 7822230227550390878248) (lf 9076897071433748742214) (lf 16711622825)) (node (lf 1098999269854716052) (lf 8043735289215570313288) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 139104664330421) (lf 7453286321284087955464) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 101716168335497) (lf 6641584554839210524696) (lf 9224470999834437779482) (lf 101716168335497)) (node (lf 12819325111) (lf 9297969755648862617644) (lf 12819325111) (lf 12819325111)) (node (lf 67626341195859) (lf 141296639967244) (lf 67626341195859) (lf 67626341195859)) (node (lf 9372076526007534436538) (lf 90169349013516) (lf 9372076526007534436538) (lf 9372076526007534436538)))) (node (node (node (lf 92919001391241) (lf 3359031) (lf 129751902421006) (lf 92919001391241)) (node (lf 7583703085) (lf 9371873814539030609944) (lf 9224281855247157641254) (lf 7583703085)) (node (lf 128656686547147) (lf 9298140893534214635566) (lf 128656686547147) (lf 128656686547147)) (node (lf 729121) (lf 1157559256599134258) (lf 729121) (lf 729121))) (node (node (lf 12147957909) (lf 3539325) (lf 115458653700116) (lf 12147957909)) (node (lf 34638307680295) (lf 7600959364060951412764) (lf 137450899849266) (lf 34638307680295)) (node (lf 7583965257) (lf 7896125297933001785398) (lf 7583965257) (lf 7583965257)) (node (lf 16175128783) (lf 9076428662987640897544) (lf 16175128783) (lf 16175128783))) (node (node (lf 12819062927) (lf 7527082309176361648144) (lf 9076861016248450646038) (lf 12819062927)) (node (lf 103916399648923) (lf 7600959370658021179432) (lf 9076897078030818508882) (lf 103916399648923)) (node (lf 103367511432038939215052822) (lf 8043744298613848326220) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775538359) (lf 8707773004689676255240) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 102266259734699) (lf 7600833261072361553944) (lf 9002776810074652622884) (lf 102266259734699)) (node (lf 499745) (lf 8855274919476792344620) (lf 499745) (lf 499745)) (node (lf 122610245066955) (lf 81372518055956) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445872513900345131228) (lf 801717704049704972) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13758505101) (lf 3490121) (lf 84672327663636) (lf 13758505101)) (node (lf 32439284441139) (lf 6346436651858344083484) (lf 909820588183814186) (lf 32439284441139)) (node (lf 130306155323595) (lf 8043618184630142189620) (lf 130306155323595) (lf 130306155323595)) (node (lf 1990891) (lf 135247849619489) (lf 1990891) (lf 1990891))) (node (node (lf 118209782161559) (lf 7600743184681767469072) (lf 738672806824542230) (lf 118209782161559)) (node (lf 135802505322675) (lf 9298113862040845713436) (lf 1098989367538040900) (lf 135802505322675)) (node (lf 6040485971) (lf 9372080996614564446262) (lf 6040485971) (lf 6040485971)) (node (lf 1974385) (lf 7453160220494521352200) (lf 1974385) (lf 1974385))) (node (node (lf 3557138469) (lf 9371846788543219826704) (lf 9224119719063502241818) (lf 3557138469)) (node (lf 9224227824150619963546) (lf 9298086847040151207976) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9076770979996205891734) (lf 9371909876321398472788) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872528070710259515480) (lf 8707502790911056789516) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 97318390292645) (lf 8043564126041450856472) (lf 1062939679261229092) (lf 97318390292645)) (node (lf 2105521) (lf 9371864818334892130348) (lf 2105521) (lf 2105521)) (node (lf 6241869909) (lf 1157560354231730198) (lf 6241869909) (lf 6241869909)) (node (lf 9445881521099733975230) (lf 7748542315054057996300) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 113811198713999) (lf 3391835) (lf 7453250299084138692628) (lf 113811198713999)) (node (lf 29140480991253) (lf 7822194192156302082076) (lf 9224317886243199926314) (lf 29140480991253)) (node (lf 52232104534087) (lf 7822347327737772490804) (lf 52232104534087) (lf 52232104534087)) (node (lf 16846266603) (lf 1157554860163170378) (lf 16846266603) (lf 16846266603))) (node (node (lf 972878684850667668) (lf 7895909104260166680592) (lf 8707628897198181531670) (lf 972878684850667668)) (node (lf 3825655833) (lf 7895981175048344272936) (lf 1126034055449444420) (lf 3825655833)) (node (lf 64327672045637) (lf 8043735281518988918842) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315731) (lf 8707601867903835865096) (lf 16846315731) (lf 16846315731))) (node (node (lf 1035927981531660455) (lf 6420169582758764707864) (lf 1107970178647883802) (lf 1035927981531660455)) (node (lf 12685107357) (lf 6862972516317008347180) (lf 12685107357) (lf 12685107357)) (node (lf 16711885015) (lf 666607520298729480) (lf 16711885015) (lf 16711885015)) (node (lf 68177976049722) (lf 9002686724887965515788) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 8707709976289488486540) (lf 7600878297068635340824) (lf 9224281854147646013476) (lf 8707709976289488486540)) (node (lf 117661570236615) (lf 9372026947921477763116) (lf 117661570236615) (lf 117661570236615)) (node (lf 14832803997) (lf 90168611078180) (lf 14832803997) (lf 14832803997)) (node (lf 3375377) (lf 666610814739972110) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1122313) (lf 3457321) (lf 909805195021025294) (lf 1122313)) (node (lf 11745452175) (lf 9298059816646293913624) (lf 891803990382641190) (lf 11745452175)) (node (lf 118760746303624) (lf 7822338317239982850094) (lf 118760746303624) (lf 118760746303624)) (node (lf 2089183) (lf 93463052107809) (lf 2089183) (lf 2089183))) (node (node (lf 1220629) (lf 3408249) (lf 1125981278890917908) (lf 1220629)) (node (lf 134702322573477) (lf 6863008536317934354460) (lf 108863597101106) (lf 134702322573477)) (node (lf 122609439662223) (lf 7896044233139708969014) (lf 122609439662223) (lf 122609439662223)) (node (lf 130307900154029) (lf 1126034055919255668) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 85837127663781805736280076) (lf 7600833256674315042832) (lf 111060741341206) (lf 85837127663781805736280076)) (node (lf 33539064487979) (lf 6863008542915004121128) (lf 9002956974950468698186) (lf 33539064487979)) (node (lf 65426915254343) (lf 9298122893429356281928) (lf 65426915254343) (lf 65426915254343)) (node (lf 1135041812513849524) (lf 9224173752363426136072) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 828755251310133384) (lf 7527028270378879615000) (lf 7305658340891777351716) (lf 828755251310133384)) (node (lf 12819292335) (lf 7527091331768779194412) (lf 12819292335) (lf 12819292335)) (node (lf 67626072694859) (lf 9395511308) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672658288700) (lf 747674508521160716) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 900812294652559497) (lf 3391803) (lf 9076897040647423164430) (lf 900812294652559497)) (node (lf 11879702701) (lf 9298113859841822457880) (lf 129753513033766) (lf 11879702701)) (node (lf 44535388921925) (lf 7379517383576880857140) (lf 44535388921925) (lf 44535388921925)) (node (lf 1827033) (lf 108860308766788) (lf 1827033) (lf 1827033))) (node (node (lf 14295474325) (lf 3441023) (lf 129752305074196) (lf 14295474325)) (node (lf 65425170161703) (lf 9298059818845317169180) (lf 9076897060438632464434) (lf 65425170161703)) (node (lf 14027448521) (lf 9298086854736732602422) (lf 14027448521) (lf 14027448521)) (node (lf 16174932143) (lf 78074452492296) (lf 16174932143) (lf 16174932143))) (node (node (lf 104463940632718) (lf 8043591143241168617488) (lf 6272631660065350516762) (lf 104463940632718)) (node (lf 105015911276715) (lf 8855337967672552390696) (lf 135255768875116) (lf 105015911276715)) (node (lf 135804250415303) (lf 9371927886321861476428) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775440055) (lf 115457848393736) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 128655344124075) (lf 8855211858086892765208) (lf 7305712384087305895972) (lf 128655344124075)) (node (lf 401441) (lf 7600959372857044434988) (lf 401441) (lf 401441)) (node (lf 122610245001371) (lf 945837291111456788) (lf 122610245001371) (lf 122610245001371)) (node (lf 9445872510601273245884) (lf 891789696731480076) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 13758603405) (lf 3490125) (lf 738671707312914452) (lf 13758603405)) (node (lf 3892756531) (lf 7600815248872875294748) (lf 1098971775351947306) (lf 3892756531)) (node (lf 130305886871693) (lf 7600959377255090946100) (lf 130305886871693) (lf 130305886871693)) (node (lf 892965) (lf 945864778902454305) (lf 892965) (lf 892965))) (node (node (lf 13745439023113) (lf 8855121781696298680336) (lf 90170020102166) (lf 13745439023113)) (node (lf 105015642742935) (lf 9371927859933582409756) (lf 1062964968028782660) (lf 105015642742935)) (node (lf 119861130461395) (lf 8855337977568157040698) (lf 119861130461395) (lf 119861130461395)) (node (lf 13577380161132188794928) (lf 9076473698983914684424) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 12148088997) (lf 7822347307946563190800) (lf 801725400631099418) (lf 12148088997)) (node (lf 4094124085) (lf 9298113868637915480104) (lf 4094124085) (lf 4094124085)) (node (lf 5973401685) (lf 9372081013107238862932) (lf 5973401685) (lf 5973401685)) (node (lf 136905775554777) (lf 6124985642184786214924) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 95119232770189) (lf 6862999526919656341528) (lf 7453376408669798318116) (lf 95119232770189)) (node (lf 5704851525) (lf 9371873825534146887724) (lf 5704851525) (lf 5704851525)) (node (lf 6241820749) (lf 141297579491354) (lf 6241820749) (lf 6241820749)) (node (lf 1056889) (lf 115458116829196) (lf 1056889) (lf 1056889)))) (node (node (node (lf 9346855575561) (lf 3408225) (lf 9002776801278559600660) (lf 9346855575561)) (node (lf 64325255864357) (lf 6641611578635998052380) (lf 137450362978346) (lf 64325255864357)) (node (lf 100948774286038799349235726) (lf 9371873829932193398836) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1925323) (lf 1157562556744679498) (lf 1925323) (lf 1925323))) (node (node (lf 50031738724379) (lf 6346436645261274316816) (lf 97866601611286) (lf 50031738724379)) (node (lf 8120639541) (lf 6715398561528040243240) (lf 8707773038774536716358) (lf 8120639541)) (node (lf 102762974726248130400632852) (lf 9298122885732774887482) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389599349) (lf 6567788562548890320904) (lf 8389599349) (lf 8389599349))) (node (node (lf 1384489) (lf 7379400274593406222360) (lf 9076689881661633511450) (lf 1384489)) (node (lf 16980091061) (lf 7822203208151649861676) (lf 16980091061) (lf 16980091061)) (node (lf 14564368537) (lf 945830694041690120) (lf 14564368537) (lf 14564368537)) (node (lf 140204713140411) (lf 6567734521552385032204) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 26941189349415) (lf 9297978751853001097240) (lf 9076743930354720194596) (lf 26941189349415)) (node (lf 1646665) (lf 7600869301964008489006) (lf 1646665) (lf 1646665)) (node (lf 1826911) (lf 17248321572) (lf 1826911) (lf 1826911)) (node (lf 3490065) (lf 9002677718788222386190) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 40134926082057) (lf 3457325) (lf 1098956382189158414) (lf 40134926082057)) (node (lf 7010555477762724118670) (lf 7896125281440327368728) (lf 1098969576328691750) (lf 7010555477762724118670)) (node (lf 50033081294923) (lf 7822347324439237607470) (lf 50033081294923) (lf 50033081294923)) (node (lf 1056863) (lf 1157554858015686698) (lf 1056863) (lf 1056863))) (node (node (lf 46732801187861) (lf 3506553) (lf 9002902902068126203924) (lf 46732801187861)) (node (lf 134702322458773) (lf 9297978754052024352796) (lf 9224281861844227407922) (lf 134702322458773)) (node (lf 1712209) (lf 7527172402059630149686) (lf 1712209) (lf 1712209)) (node (lf 1135039063399416012) (lf 6124949611188743929864) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 121508719730843) (lf 8855211853688846254096) (lf 115458787917846) (lf 121508719730843)) (node (lf 67624193450011) (lf 7896026211044618059816) (lf 137452510462026) (lf 67624193450011)) (node (lf 47834326425623) (lf 9372026963314640552008) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827109511223) (lf 9127362568) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 32438747504683) (lf 8855193843688383250456) (lf 9076545771971115532324) (lf 32438747504683)) (node (lf 17114325167) (lf 8043600165833586163756) (lf 17114325167) (lf 17114325167)) (node (lf 104575551798932480008470554) (lf 1157559254048997388) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139105067245757) (lf 8707610877302113878028) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 42334217707533) (lf 3408193) (lf 7748308132271480815636) (lf 42334217707533)) (node (lf 11879686313) (lf 9298122867041077215256) (lf 801734196724121642) (lf 11879686313)) (node (lf 42336231399437) (lf 7896026217641687826484) (lf 42336231399437) (lf 42336231399437)) (node (lf 1810641) (lf 557089) (lf 1810641) (lf 1810641))) (node (node (lf 1237015) (lf 5756068777307456864272) (lf 9003074038853966594068) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 7896125283639350624284) (lf 13288128580) (lf 93696104730989123407757334)) (node (lf 16174948557) (lf 9371900852629469298742) (lf 16174948557) (lf 16174948557)) (node (lf 15503843503) (lf 6051198663690790535176) (lf 15503843503) (lf 15503843503))) (node (node (lf 122058542596238) (lf 7527109330774125920272) (lf 7748371185964799000602) (lf 122058542596238)) (node (lf 138001528610971) (lf 7822338313941447966760) (lf 137455463252086) (lf 138001528610971)) (node (lf 122609976631447) (lf 8043735292514105196622) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204310192311) (lf 135249057988616) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 59926403964965) (lf 6641611576436974796824) (lf 8707664933691781955620) (lf 59926403964965)) (node (lf 1564857) (lf 8855337969871575646252) (lf 1564857) (lf 1564857)) (node (lf 138003407790235) (lf 1157554856539291668) (lf 138003407790235) (lf 138003407790235)) (node (lf 115457138711704186634616894) (lf 1062926485121695756) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1171471) (lf 3490127) (lf 747678906567671828) (lf 1171471)) (node (lf 102266796671155) (lf 9297915703657241051164) (lf 108863060230186) (lf 102266796671155)) (node (lf 990906280989769868) (lf 9298059832039456702516) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1603345246266621988) (lf 1098987169387544646) (lf 1603345246266621988) (lf 1603345246266621988))) (node (node (lf 84628054252200188107210772) (lf 6198808649475800924176) (lf 9224110709665224228886) (lf 84628054252200188107210772)) (node (lf 9076653869361651925158) (lf 6420241649148895789096) (lf 15838576708) (lf 9076653869361651925158)) (node (lf 1744981) (lf 7822338323837052616762) (lf 1744981) (lf 1744981)) (node (lf 1153054011597390000) (lf 9002704737087451774984) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 30239724216359) (lf 9298113855443775946768) (lf 9002812833374113513498) (lf 30239724216359)) (node (lf 4094074925) (lf 9298122875837170237480) (lf 4094074925) (lf 4094074925)) (node (lf 5973385289) (lf 9372081014206750490710) (lf 5973385289) (lf 5973385289)) (node (lf 1153058410315055288) (lf 7748299120674179547148) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 130304007577765) (lf 7822230218754297856024) (lf 9002902910864219226148) (lf 130304007577765)) (node (lf 47834058006599) (lf 9371900847131911159852) (lf 47834058006599) (lf 47834058006599)) (node (lf 6241755165) (lf 1157554856941944858) (lf 6241755165) (lf 6241755165)) (node (lf 2105593) (lf 134149814779916) (lf 2105593) (lf 2105593)))) (node (node (node (lf 82209907429036952849072140) (lf 3514795) (lf 7748434233061047418900) (lf 82209907429036952849072140)) (node (lf 93089501971846011145191444) (lf 7822203199355556839452) (lf 9076897056040585953322) (lf 93089501971846011145191444)) (node (lf 14027448523) (lf 9371900851529957670964) (lf 14027448523) (lf 14027448523)) (node (lf 15772246187) (lf 1098993765584617505) (lf 15772246187) (lf 15772246187))) (node (node (lf 6040272923) (lf 7527028265980833103888) (lf 909809593067536406) (lf 6040272923)) (node (lf 12416639157) (lf 7822203205952626606120) (lf 8707809067571555745862) (lf 12416639157)) (node (lf 134705007206611) (lf 9298239979323086733370) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727329169461) (lf 765686708007419912) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 31338833174537) (lf 7895909108658213191704) (lf 9002956948562189631514) (lf 31338833174537)) (node (lf 9298010295745849426076) (lf 7379508371979579588652) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9150562459341049888920) (lf 1157559253780561928) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 139105067163835) (lf 9002704739286475030540) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 11142112670088899674126) (lf 7600896311467144855576) (lf 135250937036836) (lf 11142112670088899674126)) (node (lf 44535120453641) (lf 9297969756748374245422) (lf 44535120453641) (lf 44535120453641)) (node (lf 6376054863) (lf 1107975676205760545) (lf 6376054863) (lf 6376054863)) (node (lf 3424537) (lf 8707538820807587446798) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 11342585993) (lf 3522863) (lf 111060204470286) (lf 11342585993)) (node (lf 3288719377) (lf 7822347312344609701912) (lf 8707755006783841157158) (lf 3288719377)) (node (lf 120410416455883) (lf 9371900848231422787630) (lf 120410416455883) (lf 120410416455883)) (node (lf 1056861) (lf 97865192472626) (lf 1056861) (lf 1056861))) (node (node (lf 46182978256917) (lf 3416479) (lf 111060607123476) (lf 46182978256917)) (node (lf 9002857885867424645268) (lf 7600896313666168111132) (lf 9224317890641246437426) (lf 9002857885867424645268)) (node (lf 5436465169) (lf 9298059833138968330294) (lf 5436465169) (lf 5436465169)) (node (lf 1135039063399170220) (lf 7453115184498247565320) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 990895282651873420) (lf 6641611572038928285712) (lf 134150485868566) (lf 990895282651873420)) (node (lf 67623924883483) (lf 7600896320263237877800) (lf 134154512400466) (lf 67623924883483)) (node (lf 65426780905495) (lf 7896161338824648720460) (lf 65426780905495) (lf 65426780905495)) (node (lf 65978684325942) (lf 1125974681821151240) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 3892690987) (lf 6715389545532692463640) (lf 7453250307880231714852) (lf 3892690987)) (node (lf 516145) (lf 7600896322462261133356) (lf 516145) (lf 516145)) (node (lf 121510733439179) (lf 1157559254183215118) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104664527069) (lf 7305676342096147333132) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 41784394776589) (lf 3522881) (lf 9076473705580984451092) (lf 41784394776589)) (node (lf 16174686377) (lf 9298239960631389061144) (lf 97867943788586) (lf 16174686377)) (node (lf 59928551661581) (lf 7527109350565335220276) (lf 59928551661581) (lf 59928551661581)) (node (lf 2105553) (lf 129751030005828) (lf 2105553) (lf 2105553))) (node (node (lf 47282624069655) (lf 6641512492847125954576) (lf 9002704744784033169430) (lf 47282624069655)) (node (lf 101717107859607) (lf 8043708243428550230044) (lf 1126008766681628740) (lf 101717107859607)) (node (lf 16174948497) (lf 9298140897932261146678) (lf 16174948497) (lf 16174948497)) (node (lf 1080992568866095278) (lf 81372987424776) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 1351717) (lf 7527172381168909221904) (lf 7453232287984164061210) (lf 1351717)) (node (lf 138001260044443) (lf 7822347321140702724136) (lf 138001260044443) (lf 138001260044443)) (node (lf 135804116066455) (lf 9372026966613175435342) (lf 135804116066455) (lf 135804116066455)) (node (lf 9150697582724241866934) (lf 9076897037348888281096) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 59926403915789) (lf 7527055291976643887128) (lf 891802890871013412) (lf 59926403915789)) (node (lf 1548465) (lf 7600977387255553949740) (lf 1548465) (lf 1548465)) (node (lf 9224371956933029609626) (lf 1125981279361122324) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140204578889951) (lf 7453376395475658784780) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 42884040622095) (lf 3539285) (lf 8707610881700160389140) (lf 42884040622095)) (node (lf 133053390700723) (lf 6862963500321660567580) (lf 9076707904856236048426) (lf 133053390700723)) (node (lf 1062970472298815628) (lf 7896125296833490157620) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 16577781959) (lf 1157540566511796298) (lf 16577781959) (lf 16577781959))) (node (node (lf 101715094462601) (lf 7379400270195359711248) (lf 6567806584643981230102) (lf 101715094462601)) (node (lf 9076653868811560468630) (lf 7379472340983537303592) (lf 1099008059235991620) (lf 9076653868811560468630)) (node (lf 51132995624981) (lf 9371864826031473524794) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662515) (lf 738665110243147784) (lf 16443662515) (lf 16443662515))) (node (node (lf 3624255527) (lf 9372062961325334003728) (lf 945840589646626842) (lf 3624255527)) (node (lf 8389107757) (lf 9372026945722454507560) (lf 8389107757) (lf 8389107757)) (node (lf 5973286937) (lf 9372081028500401651824) (lf 5973286937) (lf 5973286937)) (node (lf 69827377979451) (lf 6051207673089068548108) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 130304812884109) (lf 9371756720948718764056) (lf 111061680865316) (lf 130304812884109)) (node (lf 118211393167559) (lf 8855419034664868462636) (lf 118211393167559) (lf 118211393167559)) (node (lf 16980353243) (lf 765702099425329185) (lf 16980353243) (lf 16980353243)) (node (lf 3482023) (lf 9224434963340837355532) (lf 3482023) (lf 3482023)))) (node (node (node (lf 97316511015049) (lf 3375473) (lf 9224173758960495902740) (lf 97316511015049)) (node (lf 93091568025198314593222676) (lf 7379508363183486566428) (lf 945853783786160178) (lf 93091568025198314593222676)) (node (lf 14027448463) (lf 9298140896832749518900) (lf 14027448463) (lf 14027448463)) (node (lf 68727060930637) (lf 17248977012) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14698373275) (lf 8043537100045640073232) (lf 1098960780235669526) (lf 14698373275)) (node (lf 12416622761) (lf 6715425583125804515368) (lf 134153707094086) (lf 12416622761)) (node (lf 990910679573217428) (lf 9298077857433082495048) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 139104664576213) (lf 9076563770976462258184) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 97318121824421) (lf 9297861658262689251352) (lf 137449289236506) (lf 97318121824421)) (node (lf 8523341883) (lf 7896017206044386557996) (lf 8523341883) (lf 8523341883)) (node (lf 51133398278171) (lf 738667307118895116) (lf 51133398278171) (lf 51133398278171)) (node (lf 9372081034555501134010) (lf 738667309266403340) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 11879702699) (lf 9297996766251510611992) (lf 9076897052742051069988) (lf 11879702699)) (node (lf 99135164195684672269221896) (lf 9371765740242601426990) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 14967070927) (lf 1157540564095877158) (lf 14967070927) (lf 14967070927)) (node (lf 3375389) (lf 91268994875406) (lf 3375389) (lf 3375389)))))))
set_option maxRecDepth 524288 in
private def p36675 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40758193082635d46ec89f08d871f5433581130cd21f646fa41138fa61f5c66287d5198e1bbc0898e090cce19ac361935f1c2d044e6b18e090cd2191c33c87d30fae1f6466187d5198e1f2431f86390782048454c85d906c21e4c44e87db1102044c384940d0d3e32b40a584a31632386611586ce9ac7382432387d30fae33143ea8cc718761c2c3798d63022538260058e089c2f1f4c1dd83c1068632547128e1506363a0a704c0070cd219ac3ec87d51beb18fc31c83c70782078422b869e9bb3328400b8b189ac7001c361c647006219e43e987d7198a1f6466187d5198e1f2431e86390d8604fc0ee8b99044e0d7c0e288170a0e1f7c65b88a30de217443c946c38fa61f5c66287d5198e0f141e0829f18761bcc6fa8dbb04ce096c71346c19c2e36540da8df283131b0c32186c082271f4c1e0863902422a646dd81131c32358a089c7d30c720f141e081131bb206246dd8121153238646fa829f26d9062672c87d30c7e18f40c44dd9822639646cb87d30c7e18f431c83c11bb2047c54c81051b7606260018d771c8a102c1fa8ca08227044c6ec8d970fa618e41e0811f153204146dd863f078e000ca1c808d1c1227c449a80a7006a00cc6568b9908ae121403582070342095c0c441138fa618e41e283c1022636ec0908a991c3237d414f8d6326db30ec1338e270672095a70cc7d30c7a0f149b68005196e03ac04989f09ac738646cb87d3078e0f04a1b8df4822703b43e987d919861f546638d630f920f1c1e0808f02262a642ec8361021a201c3f088a50f2619e43408b992877002c0f541138fa6044c05089f128731f4c31f83c7078a000c0058d77011a24d40088193163150de0f081b5173138266cf87d30c7e0f1c6bb808b00de24d214dc3c1077638841a241898fa618f431c83c507820624002800b26da00240758dbb024232dc4f88093153106267048e270fa60f1c1e283c11bea0a6c61d82671b76000c6bb818902e62c62a1ac6e9067a097a9afc6df26bd50ce3ec87d50fa619b435d86450efd50c632d83eca85f18fc31e8412a85b18fc31e8001082550ae154815ea853163c26354278fb21f543358696a84b0e0417183b2a84717342f8941ca79308dc9e454218aa61f3c17483810e32507e1d9874b27f620e2a0ed3f50221506e1dd863302694fce31593f309e1505e3e585c70ec618aca0b87b6a83318ac9cb9417a7ce21b2410c82104fd505611881610321504e3a09398915322a4455889aa8230d9c1c383c8a7d34fa42dd540f8db619229ebc7d927ad50362f184568daf1f6436b4da39b460f22a05c41f0929502641b83b2a7d3133c26886e70b7d1d069f483b28e7b1cf43228740a80f0b74a02c6e504b9500e9f387fea8030c6c12753ff8aa64fd29fec7e310f14fee3ee8890a7eb18ac400889f10dd2bbe58c838515dd4ed62e393f482134ed408453f9906e4fde44f8812a7eb17c49fa53df86f64f7a9fac54f098618ac27693f390de216e44f885a90eb1f8443a862aa7e3476428b91eea7df18bc24a484f90ee213a9f6c2e30e364fae1d9939727d320d49f3c8ab11514f968f8859123cd4f7e1a782e3048e0ecc9ef8276a7c7227c41053e184fe0ecc9efc821113e20da9eec5710ead4f6e18e9236a7b318d420953d789761b5a9eac6670d394f4e19982c327a31ba412f53cf8cce1a6a6c0cd8107914f3611b836b029607826fccdf907914f2e074863d07914f260a58192a78f044413f8803278b224c41153c38dc219229e0c6750c914efe33393bd8cc619229ddc36b046e0f229dcc56b096a104a9dbc6670c914ed640383b30fc220f29d9c65d0c914ec62b980e8a56b11a495a53af871604ba9d6c65b0c914eae33b8648a75319c432453a78ce24e8a9d2c67708551eee3e585f90f754e8e32c8648a7431ef432c8742a73f19d49cf482d915620b29cfc33b035d4e763368648a73721344438804a7331f2c2fd87baa72f1f2c3dd5395913e20029c9c7d10d9a4e461d98885110e20ea9c7c89f11014e36372864890c322ac430538b9156214a9bfc6590e7d187e41088230fb61f7441b88030766187c088537d8c7e18e4000845ea69f07cc0cf4e218cda1f543e98e210dd21dfc19d830d0fb21f5470a819d03621a6473e81b71bde4d7c9a7536f800a0782710c66d02aa1f643eb87d50fa618e4319937d0dc219643be877f26de1aec39c873b061a16ec23085090542120c12783dd1c414df633687d90fa638949be86c103da057c1558e80a6fb389433687d50fa64dfc9be8782a713164420e537f88c24dfc2d88483270f394c740938587ba4e0e28a8e72a70305bc0ae537f9c4a19b43ea87d30c7218cc2dd86e70efe4df618693791d014dee28a83dca6f30aac12753778dd219229b8c7d90faa4dc29bac51509914dce01b8d94a6e3074434c536f8fae1f4c1e283bb0e721cec29e82d4a6db18f431c800b0a0d4dae082809ea6d31f5c3ea83c507821c2c9b08298a6cf09a4126536584d609329b1c10501e94d863eb87d509f61c22615c71b18554d7e3eb87d5051e1c2a9aec319049d4d6e03e806aa6b30fb49abc46108394d5605480eaa6a70a840af53518a760fb29a7c64b1cfd4d360828040a6971ce41668542a693191c9a3c53b09a94d163ec87d304121af29a1c2cb0cc21cea9a0c4a704561b3299fc1610315) (ReplayFast.packedGroup 6 0x1f643e99344a86f0fd472953c78fb21f4c5208b5f1a2e4db600b8d74a68b19fc3438be68fe31f8c3f84e858fae1f5431e86390e161c4436e84fe9c1304e49e34d3184fe4f8c3fa4b198ce24d1233dcb190fa61f6469887d51a6a19ec73e4d338aa61d3249ac7d50fb224d434f4cc58fb21f5c3ea870b0c8e1a5a661c801113e1fd2442c7df11092c663ea87d90d3e19e43eb87d31a6634d43e4863d078a0f0458c804d000e2af400080eb19862874632856105ea37d43768009053d330e3eb87d31a660bbc3ea8d350de619e43e4863d078a2c640268007157a03ac6fa856114392c6633c87d70fa634cc3ea8d350f9218f431c83c5078224d400281510016319407581210de60bbc50e8abd0ac237d249ac3c707822116a1381e090270f1c1e08151000207aa361c8871089044e1e383c501bb062c0028190814b1f643eb87d50fa61f2431e8639198e330c66286c31942129c2ae9443163202944f8813b05ea044c5cc82270d021b3c44187dd0fee037441080da81bb037401887d3014a27c43618ca10c7e0f1c0078013011a24d206ec7d30fb2330c3618ca1094e1f5c66287d5198e044c5cc86810f92089c36788830fba1fdc44087db1026200458c80dd1d0a1bcc61d835f014a27c417a813b288615741e283c1038a04fc14f808f0162035ca1b8a9882271f4c3ec8cc301ba1f5466381131c112086047850682271f4c3eb8cc5014a27c417a813b0d8632842ae87d9198620849b6803100a6012c54c8935045a044c3f487eb0fb61f7440087f7286e03629b6c0dd1c4f18fc31c845e90231f8c40848218fa602944f886c31942003c009936d12690296a2187d30fae33143618ca10aba03743ea8cc70f920f1c1e09441288a511c04780ab014a30ec54c835b05de1d34713888f03d61f6c09f8820a88f2c64a21863d0c72141aa22cb1928861f4c3eb8cc50faa331c31e86390de630ec0558506a8831f4c3ec8cc301ba1f54a228cc69c4f00c43e987d919861f5c66286c3194215743ea8cc70f9237d4a20867f126a012c6564b198dda1f4c3ec8cc30fae33143618ca10aba03743ea8cc70c7e18e473e86810cfe2e64656845f0062012c02989351532510417982ef1632389c61d544597321a0473e54438fa632dc31c863f01ba1f4c3ea8cc70fb2330c3618ca1288632b422f8e7d0d0201445cc54438cfe0f2c72046c38d86003ca1754418faa1f4c66383610bb21f6466184ab045a04f43eb8cc50f921d3444788910fb61f7440087eb021e01dc076943d80ae506aa1bc0b70faa1f4c6638633077617641b0810f26ab03b409946c381ba1f4c3eb8cc50fb2330c3ea8cc70c7e18e4a2086810cfe2e64656943d286e117c018804b00a624d454c813d045a17641b081130fd21f6c400810f02221b0c2b089f126fa4d52a1ec7d30fae331431e83c505ea0bbca1e89f11876029c07554379aea1f4c3eb8cc5196e15643ea8cc70de21f243a688950fbe203c44887dd0fd61f6466194410cfe32b43408b9901ba0f1c1e09437022607ac09f8e7f02fa1c440a58b18822700c40258935027a044aa20c0dd1cf950f617982f5163200b44f85437845608b458c802b12694d5631e83c526a93826656867f1cf91b0e07680dd0fa61f5c66287d919861f5466387c90c7e18f431c83c1011e141c08e86ed15321d346fa810511221a0433f87dd173232b43f5845f009624d41168113895601ea06ec1130cf21f4c3eb8cc50fb2330c3ea8cc70f9218f431c86330d321a5c3618e090c36188c2a985590ac232f465b89f109fa13fc37680a501562a6438583610db21e4c2a2889d01ba1f6c9b68881126a08b43674e098d861f543e987d7198a331c31e86391c121bb437884fd196d3826704808f0cf21f4c3eb8cc50fb2330c3ea8cc70f9218fc1e39437153204e42ec83611bea1e4c1d482f305ea22744528b1913e21f6c3f08881100e1b3c08884a7095600c46508935005a0232a1bce09011e1f643ea81130d2e1a6433c87d30fae331466187c9286e1d344478891112e1f6c3ee87e1113a220c3fd943d13e204ec06d800f26da24d4a1fc22d09561b3aa1ec7d50fa6331c3e480a5014632dc61d85d128730d6c3c9543785ea0bbc4f880a31875382636187d90faa044c34b86990fa618e41e08e09286e2a640298120a86f19e43e987d7198a1f6466187d5198e1f2431e83c50bb20d843c98df5113a0ea417982f50fb62c644f8888101d61b3c01684a7194138263e987d7198a1f54663863d0c721bb43788501196d37d61b085d90e9a1e4c44786ef913e2272361c7d90faa044c34b86990cf21f4c3eb8cc51986331c3e486390782382458c82f3045637d404786ef286e1d3444788910fb61f7444e88830d9e18742558793126a0d8402586c2a86f37d404787d30fae331431f863d078a154c2ae8561197a32844f880e70a761022377c7d50fa61f5c66286ef198d4db631f83c7286d37d63e487d50fa6331c3eb8cc50982382458c82f326da37d2a1bc04b01194db637885590ba21d34277885b111d37d63ea87d30fae33146638cb71b6a13ec6fa4e098fb21f5408986990fae382436e870b1c4f052c70b4da98caa36a270bcdef0caa38ea704c7d30fae33143ea8cc71beb1bbc73f4dd9912622826b1c7e30ff91b0e0908a9882271b0c0898e09078a1f4c31f863d078e)) (q (ReplayFast.packedGroup 6 0x1d222cec7d90fa6094c2f88d551ad202dc31e86330be634fc1dd8137090a150c26087d51abe1764a3480ed082a185402b806512ba01a4614821f0fce1f94432859d0eb61524371857909a6040c080863907820d0c33b81ab28ea07449b487ed0a0d1f9e6b480b70faa1f4c3ec8d5f06c2176409c83c7078a0f041dd87e70ffe01e4086800f019e4f2c52042538af251a408181010af251a40768d69016e511c3ec87d30faa18f431c8633078e0f141e083bb28da51bc19c813728e6039ca258a410122024c6418d4d04a2094c05280b91aaa51e4a3a850726be078434c54798fae1f4c31f863d0c7218cc32186690e761524242947788be1092a39c57928d251b4a37833901da10543ea87d30fb2357c1b085d90272511c31f8639078e0f04047810d0ffe201c3f287e110ca22942cb84c128e6079c5f3800b08be514aa3ad4470c7e18e422f8428a8e71f543e987d91abe0d842ec87d71aba1f2431e86390cf21e4c37686f109fa3532a37d46901da35a405b87d90fa61f546af863307820eec1a18677274a10a4a37944b026e12143f6c0030fd951c617483810765512e6b480b7288e1f643e9863d078a039c6bd944b148151be6b480b7288e1f643e9863f0c7a18e41e283c1011e039c520809119060a649b8845ea8db15e4a3480ed082a35a405b87d50fa61f646af83610bb204e431e8633078a0eec3ad833d0ce6166c3be88650dc21b9c3f282d90a8a1ffc0528d55021a02e404780e7148151a66b480b70c660eec099544b8fa61f5c3ec8d5d05ea15843ea8d5f06c2176409c94470f9218fc1e3810d10021f6c3fa886f01b618ac00780732895514e1e083c703c21f643ea867b0d3e4d143604dc5a796514a6b4c7d50fa61f646af83610bb21f5c6ae87c9078a0f046e287db113a35a4a348679286e1e4c64186ed0de20a7c0598d4ca8d351a4a238e26a8d335a4a2387d90fa60f1c1e0867b28d207ac5f3934528d700e46ca54699ad2511c49a4d69800a35a2a32c45b268a19ea177c6f305de09fa6b4cdc50fb620043ea87d30fb2357c2ec8139288e1f5c6ae863f078e02344ae94631a9a519437686f3190651a4a1c803317ce052ca178d17278e02ac6b454698fb21f4ca318d4d104318f431c8820a8cb1f643e98dc50fb618fc44e88010faa357c1b085d90f9218f43c9867928d2104c3e987d9078a18f404780eb14820244641863f078e511c046895d1a2e4f1ca32814b00662f9aa34c7d30fb218fc1e39447011a25743ea8d5f0bb204e431c94689ad31f4c3ec863f078e511c046895d0c7a0f140758d6900262902a31c7d30fb218fc1e39447011a257444e88010faa357c1b085d902721f5c6ae87c90c721bc43c9867928c651a6a1c803528cf117c33d54638fb21f4c31e83c5011e024ca3154658fa61f6431f83c7288e02344ae87d51abe0d842ec81390c7a0f140888d65011e004ca31c0eb148137163e987d90272511c3eb8d5d0c7e18f41e387f51b8a29042b082f501b2003c046895d1b8f004c2098d169b8b1f4c3ec94631906223c3eb8d5d0faa18f41e283bb28ca039c41580ab1b8a353414885591b8e0ba405282d90db21c226e3c3c50c7a039c4158dc507761f4c3eb87d91aba1f243a4871305b202946e386dd26c151963e987d70fb23574a3282e928cd51963e987d928c6320c0628d55014e1f4c3ec87c9111e1f5c6ae85530c7a0f141e080eb000a0a7c376874ca8c71fd43e987d90fae3574a318a4128ca154c2ac8d551a9a031431e83c50152039aa33c0c3014951963e987d70fb2357417787d51abe1bcc3e4888f0e99518e17781390ac2024406b54618fae1f4c33082cb0dca1cea407c887101d510609d9440a88b0d8468c4dc78fa61f5c3ec8d5d0c7a18cc6e385452889517e1d980d91072516e44987f6a88f00241e383c50002064c000944728b5517641c83b2a8b750b49e353f9a7f20ecaa2cc13b01b601eca2bc7f711261faaa2acd4d0162320aa29c63f0c7a0f1c1e2819108224f1a415c7d50fa61f646af87d71aba1bc43798d4d0156320a3f1c7e31055209e4558826a88f18f41e28007000203aa9fad3f5021d34663e4863f0c72200444e94390f2600c433c845e9a2321dc3fd47ed8c7a18fc2058d110fda1f5c3e98e591a32343473f86f301663162074c0c701d150e61b08110a86f1bcca1c4d119a223966a1b8e3a9a231fb4662842d07a638ea3f6c7d70faa1f4c31f863d0c66135c3f686f10006102c73f87090db21b742a08e531c7635d47408e7307ea14546884e458fb21f5c3ea87090c8e1a624afc7d90faa1a623f6c7ed0006257a642c62b14871fdc449887092bf1f4c3eb8a430c7e18f41e3840b1a32001c046944712bd1fb63eb87d31c8a1bdc0538c848fbf1f7c3f64e4589ae029c3eb87d50fa618fc31e87111c8a3964001840b1aee0fd468c4dd99bb22172a20c0db19860442662c003198950dea1b8d74a68b1f643ea87d3268a51046af54518fae1f5436f82910e15513e2c784c8a89702344ae4cc58cf63314a25944d814e1f5c3ea80a90e21512e1e383c526da002c0c9536d8c7e18f420987d50fa64f1c73e867f1a3629149b68b62998b1f643ea83c707821a7c6629427052e001c0f054498faa1f4c31f863d0826346ca23c0131ae9511638c8d54a88718ac3a693fb10e151063418be8a68b) (q (ReplayFast.packedGroup 6 0x33ea360c7d50fa61b6c33a877e862f1a0431c86330b7e19dc2de86dd035a1b0420f83c1023e1bb405087d70faa1f4c3e4863f0c7a0f1c1e2870926c21924265845f0cc60f9c33c81d10316104c01287e5126a2b4c56a8ac114b226041aa849d045604ec6ea8e83062e200249aca41126a372432a8dce94830f1c1e283c10776361c32a8d80926b0f1c1e283c1077604146d48da2905736446ea81051b691f963eb87d50fa61f2467d8cf9154a33c4591855305e637d2360c483084d1a0631c83c1023e1f5c3ea863f0c660f1c3f28935148216fc2de882b0dba1a04385800502a21b0404686f094831f9431c83c1023e1f5c3ea87d30c7e18cc1e386db0efe190c33986670e1216ec22d81e7148124d63f286390782047c3eb87d50fa618fc31983c726be1b7c0f089350efe190c33986670e1216ec22d8a4189961bc41f58021011924d61e083c726be078436f8639023e1f643ea87d30c6616fc12e82910d8219ec34f9453268a208c53646c18c7e18e4210895f08bd1a061e083c703c202843ea87d319f62eac34094530d8210844af47e58c720f0405087d50fa618f431983c7077624d43f2935f03c229045688cfb17561a0436081331c8a2114a2884fe95a30f041e3935f03c218e408f87d30c7e2b445f1945316bf506c429845695a30f041e381e10faa1f4c1e283bb01de2b5453687611c3636640da8df894830f041e381e10faa1f4c6be8dcb1bb637240da8be917c61d845d549358faa1f4c36d87808fcb506c3e9882b19ea18e41e0811f126a18cc1dd87e51bb6214c6e8858f1ba6211409948538c7e18e452047e580ae1f4c3ea8cfb06c2176467a86ed07aa02843e48633077604cc4228ad11cf61e3c2c88589113639bc3f2848510a6338c24e846e95a318fc31c85950b26397c520c485084a10ac4aec66908bd211636e9346905720ac422831d063e383249ac7d50fa62b545678aa50ec220ac422ce1b063238aa415cdcb1bb60c6c6e646f18fb21f5433d869f268a1bc2411cdd71b2a04146db48218fb21f54335869890030bcc9c886ce8fdb0f1c1e0893503d51d2618f819c8de703bc6ed46f18fa60f1c1e08d9503ce094e12988ed00722472129c035006e29b2055ce051d020aac71240a18fb21f4c31c83c1288e02ac56881210006094ca2386f10142365a378d4470fa61f640558ad1078218e4090814b8fae1f5405680af0e2102860a587d30fb218fc1e39447011a25741298639078202ac568811f0c7a35dc0378d9f014229040098d1708ae117c2058669090a03ec21540a1a88e1f4c3ec80ab15a20f0431c80a10241094e1e094470c721f4c3ec80ab15a204843ea8d5f0fae357437886f328a9052e3e987d90c7e0f1ca23808d12ba052c1e0863901562b44090825300162112129c639288e0f043e987d901562b4409083c72875052e33d94470fb21f543e98be70d3e4d149b940aba88e1f543e987d91abe1f5c6ae863f078e0f141e083bb1ad202dc055808d2796257452082530cf600d46b280cf002235ec5af8cc51b2e1bcc641814b0b3b1a7c9a28d9482970f1c1e0814b279a509c0f542538c7e511c129863908ad02ae12994470c7e18e405584570cf502ae09c87d50fa61f646af85d906c21fb4400810f288e0f1c1e0803917ce02ac00281ea8157511c3e987d902721f546af85d906c2003c2ce8d4d0fda2004087803917ce10b40558a410fae35742b082f505de024464188210dda35a405b87c9078a0eec33c89350d2e1e4c9af814b0c8622743ed888f0e921c4c16c80a502d60ab41588dfa90431f543e987d91abe17641b0800f0b3a35343f680ab14821f5c6ae856105ea208417748018faa1f4c3ec8d5f0bb20d84007859d1a9a1fb40558a410fae35742b082f505de023c31e863910021bb4283480190021f6c44787d30fb2003c2ce8d4d015629043eb8d5d0ac20bd43e4874c8fc3374421d8d7c85df04e461440ab8fda094c6b480b70faa1f4c3ec8d5f06c2176409c94470fae35743e4863f0c7a18e41e383c50782039c41580ab011e320c0868803100e1f743f08823114a0bbc3c9813f0cf207aca3247ed9ad202dc31983bb26a916766b480b70c660eec9aa87d30fae1f646ae85590faa357c37882531ad202dc1b085d90272511c3e4863f0c7a18e41e28d3f1482039c047810d1006201c3ee87e110ba2294278879308ae19ec662843f1b2d094e6b480b70faa1f4c3ec8d5f06c217643eb8d5d0c7a0f14a3480ed0b3a003c1298d4d1a7e29043f680e69a7f156409c82f5012630a606d8cc302191fb6001859c84a751a43ec87d304a635642d980ed0faa357c1b085d90272511c3e4863f0c7a18e427f84fd011e1bb4662810d08be201c33c87e1114a1e4a2cec7d90fa651a42ce8d4d078e0eec1e083c51ad202dc9e582531ab216cc31e8639285e4f1c0c987e7801613fa2cec7d30fae1f646ae83c707760f041e28d69016e4f2c52082f50ac218fca23808d12ba04e431e809328c61f6c3fa8dc701b5150e31e86330a8a150c32f83e884a735a405b87d30fb218f431983c7078a0f041dd857904a6184c30a85f30be234fc6aa813700ae0194034848512ba30a42a18549043e1b8c38984d30b3a51846e28d69016e04e43e987d70fb235743e4863d0c720f14007800300f2039c28387eb14821bb43ee82f51122) (ReplayFast.packedGroup 6 0x33723f0cd9903763a22379c63f0c72116c31985bf0faa1bcc5d28ba9173a24d43ae8e6e8de718fc31c845b0782047c31985bf0de61f844b0831f1cdd1bce4af8bc50de6298a28ec6390782047c032851c948306ec0ce4935882a1f842ca893492c310543f0831f1269257e5ce876317891f863f08dd6926b366421d8e8891db190c31f863311da196c24a48ed8fb21f4c1e383bb03121aec32e82168ffb04e404982f101b50c5e06d8401062e1ff2112c013044a00cca2c489d8dfe1922448c0af06e20482441c7d11c31220631a885386da0482424c239011120de5fe8c2b1841103e162838b04bd1036206863b081d20ae1ba87ac904712b4a0548218002000c08d4813896a177432046cd8fa21b32403c0c5026d1fee25e80888fef08e40f347ef86c21e423f6c0c705f6029a3edc6650d891f261e584a108891a061ad87cd04361a1ca1286810b391bc62ab83cb07fd1b3e09c835301de0432347c13d006a175c088461b82720d7401981108b3b1f342e886f70f25150e36e84fb09a5104617a8561029718ac52180d6814f15a4073404387820f1431c863d0fa61f5402180a70a86141c208814b1a9e048456a8097190e001414f45438006029a0a5c0a7008636ec002814a814f1f4c3ea80430fae358431e83c50a86291407580a7190e02a46a786f51cfd150e3e987d50c7e0f1c208808d28922582208c0010012001c208451d8c7e18e41e383c103ce116c37844a3840e06ba208c0430faa1f4c31e8639078a0f0414f80eb0296141c6438a451b7602546a743e185e605f218bc841109108ae04985d32881052e02187d50fa61f5c6b0863d0c720f141e0829f0a0e321c37a8d4e822721dc3f740a1845a12ac03b4043862e1f543e9863d0c720f141e080a10242044c0758a450296346c6ba8013008625820a5c317078218e4050942d0241044e1e083170c720284083c001024102863e987d50822321c18b863f0c7a0f1c1e280a101d6104c5228d1b094635d2050c00101421f543e987d71ac2150c2b082f5001e2b5409c86ed0f921d3444b88770ff6036405b8891112621c418b83e10dba38ec6da8411190e18fc31e8633078a0f040a58d910812394c0838d1b07e218ac28e81131aae060c2a49343053102863ea87d30fae3584376854305ea15843e4874d1122224c4418e3b014218fc31e863916c608ac000814b1b2210247298d1b07e21b3c33c843f08be34d22a1c00f0faa1f4c56a8139062e1bb43eb8d6101421f2431f863d078a29140738543081200a4016814b12c22d8c018822d09560bcc03d83e10fde14ec43b8d57112e34ca2a1c7d30faa104464386ed0fae358405087c91a36129c2ae854316c608ac179874d1122224c44186cf0cf2204c9a2937d1a69150e3e987d5004629121f0c7d50fa618f431c84ff07c2353a251c01716c6053c0c9441184c20c5c74243e19b6a38ec2718e72862f000c18b87d50fa618fc31e84111cb2346a18bc0070295089e2ec94390fb61e4a0a5c14b044e0c5c66242278296089c3e9863f0c720f1c1e0812107c20c5c33d84a304a6048c04444a38fb21f542ce867a87c3052c1f08317078218e409087d90faa19ec34f93451b2a4d1473a8db70fa618f431c84ff1c82138c564803917ad0f860a582270fb21f5431983bb062e19ec34f93451b2a390421b8e670b66214c09b43178c7e18e422b845f0cd2257a0a5c3c70782052c0f0800b0945052e11380ed0dda18fc31c83c707820c5c0478cc50016052c00181eb011a115c33c868f07c202dca26854301421f5c3ea87d30f9204ec3f687dd1ac2186c4b047ed81421f5c3e987c915a623b430dc2f50c3650fa3eec5d906c21e4c08687db914a1b0643b88068c3704ec3eb87d50fa6220444187db0fba1fdc06b861b0ac23584a228ad28a8702843ea87d30f9223544c08a45027a12ac11685d906c21b3c9c78d1887c318f431986c1274a16cc3f685430a8a0f84400c6d90c911fb631f863d0fcb104c1f346c18c660eec2428136894705447424317862e0744251867b0c7a0f14002814d01d64db2251c1d11c4d0c5e1e083c70fda07ac34783170dbe4eb218bc3c507820a6474242278dda1f5c3ea87d30c720f1c1e283c10776047c18b8801068e0d149af86df044e198c38594510316094405284a3034207ac33c86c11c0a20ac0ab8a788d8302843eb87d50fa61f245b08a5916c62bf409c85d906c20884a3887930d031bbc41b44a38c7e18e44108e7d268a519a113c6390782047c37680a10fb21f543e987c90d021b0434f867b198a128c9a288231b2a37cc56a8a6d037a175411387e50f25200618b863f0c72388436d8801113a1924339866708b5200636d8e210eb61bb41e083bb198a20043f6935f06821a0444ec6631c092006050867b094618e41e0811f0fb21f543e987c90d3e4d144118ad514da17543c582270fcb22743ed88810d9d1b0631f86390d0220849d5845a8d03068c32443178d021b0418b88010c8e1f9431f863916bd1f9631c83c1023e02843ec87d50fa619ec66284290d2e24d4411867f0fca1f8249ac0a10faa1f4c56a8acf154a1d8433f8e8890031a0436083170c720f0408f87d30c7e4eb4335867708b619ec6628801268a375c4118e891cce165456748018d024eb433587d70faa1c2c1e083c702a207aa3f2cd5b01de)))) (q (q (ReplayFast.packedGroup 6 0x5072084c1390211221e09c942290fb0dfca0b422589520892208c13b0821089e09c822690f70d64704461f8272187a115c55b045521e62e98d3e8fbb04e43ee47fd8ab61ff2378c4a10de11f262e787c88fdf1f343f748778f9e50da420c2ff27751d363e7874c8e971f3c3a547478f9e1d1a087c139021d043609c810c821704e40854111827204423dbc7cb0f6d1ee63e587b88f6b1f2c3da4075827a01d23c6c7cd0f1901ee09e807a80ef04f403b46c98fa21b2206dc13b01b5035609d80d481af04ec06b40d9827603623c7c7cd0f1d1e4e3e687928f171f343c547918f9a1e42365c7d10d9520ce4208832903f210440f480990822022435c87710d5215e43b8856908f21dc4234855910e2152426c8871099205e443881690c7224c431485d91262172421c893108520a6449882890cf227c433484b913e212a417c89f105d219645588648caf21f432b487390f6195a315c8790c5521c6439862a90df21c4315486d90de18aa41ec86d0c550ece41e83b2907720ec1d94c838fb201443e986ba80f304f403c4883894e220a403c609100d22460268890904717fc41147d78fae4f72415c7d5105516761ad859c814304f405046cf8b9a1b3a615c7d1287d30a625a940c97fb1f449a047af8faa1eba3acc7d70eb11d5e3eb87568eab1f5c3aa47538fae1d4a3a8c7d70ea11f1e3e987c68f5b1f543d647ab8faa1eaa3d4c7d50f511e9e3ea87a690730ecc41c880d9126203241fc3b30c564ff441f4b5fa3be2c663279310906b20d41d94ad18766210441f4a598cb612441f6495f89ae15e426348ed8dba192240dc8ab10351f8607f842a8e7719d437386488e3319ac0ea81ac8cf7081c0b640438a8230a402143c780de017a055c2ab02bd02960288b191c0a394c02887d30fb219c435e80a503da1f5c1e38509015514762c984c6878f1f4c02887d90ce21aec23083dc8537014432440a580a22c643e987d90ce21af40f6871900a219c405286eb0c91029602887d70fa618f431980a50dca4d2c39d40a580a21f4c3ec86710d7611849c340518cba196c052829b078e0eec0288057042e1f643e9818911da2ff4230895f0fc2147231cc2a1061a097a14dc65d1c0a0a6c32c81ed0c7219ea31fc5b308550a6e32d8643035e014402b87d90fa618fc319818908c2125431c829b1c09257e05286450c861f543e985b10ef90a6e052829b0fc329642848ad0814b196c052473d861a4d3a1e2c5790991029632e80a481574d4c39e40a58cb20294055805100ae0f1c1dd8217078a0b5c31e86330a822ff45af40ab985218f43198541014a0eec1e282d712be2d7c35b87e1286602aa3f0c0a50c8a190c3ea87d30fc21df419f8579053613246ff495f8c861f643e981ed031206bc230895f0fc230a66148e5292bf029419f829b1bfa30ac70547e1814a02ae1dd83c505ae18f431985410faa1f8474180ab12be1d7465d40a58cb2029474041e38672097a052c1e30c7a18cc2a080a50542320a662c1f302bd324e0d88152990701447028bfd02bd30ae9bd8dfe814b0f1c1dd805100ae085c0528bfd9c0a07cc70a4bfb82a209720f1c64303c606b419c943d00a12d86158815e83c72d840f681a117fa078a5b0c7d90fa606242308b6080a3197402846f3808a07aa028c05117f618e631c864326e2385a021c7d50fa61bcc0218cf10eba33ba614d3831d0130962ca841c8de71f543e986f319d92fee32c8bfa9843164c2644bfd8542057c7024bfb9b360144321820f035e0c347028e8126f238925f3c1ed02bd2d8e0da819c80a3196432e805096c34e147294ad38a2e0f72028cad300a12d7e0528e8095a72b4c3e986450c861f543bf833d1c423812569c65b0fa6191432187d50efa15e43bf83c107760d042da895e95a30f747294a598c8a16cc26a48378a3e0f72341c2a1049d078e322825e80a3385432e865900a2190c6cd848b085620dc0f180ff0d05078e24587d90fa606240f681e294870c7c0cf4837891620da4afce811ca64dd473948378cba19643ec87d3031207b438cce050cf702ac0af40519c2a19ec02840a58fae1f4c41b80a50e2e1c545fd40a58fa61f5c41b80a50e3230923f0c3c507760b5c05580a48de735443af8d528cf723b433d81ed1d06196432e819f061a0c6c3418e248cf7398c3ec87d30312118447686590cba0f041dd8e830cf61bcc4af87e1068618e6122863892c314241ee47e1878a0eec34182d701561f824afc6430fb21f5449ac697085a10623f0c7d5014a32443ae8c928de71074021c7630ec2010a341c645078a0eec12f812305b919ee2bc841c8c7339f4712864b1cfe193c9af8dee80a3014428ec1e31c29116e064854883c73a0c0f1819e80a3014470a41e3863e3752028c6430fb21f5422d81e30d2e014434c41e387820eec1a3863f0c72078c22a86390c6616fc3798e830cf6398c28e819c8cf71f5433d8cdd0eba336a28ec7d90a3a165467986831cf91bce31c86330b7e065c741831f1ba2375c6e7843512be19ea0f1c45b07820f1c00481e28a3b375c21a8dce88b707b43ec87d3031223b431c86430faa18fc22d84570d2d116e31c83c1023e18cc2df83bb068e1f643ea863f078e079c22d851d0de6065c3f089610eba24d467b8cdd0d06399a4b0c7d9154633cc66d868328d524d63ea89350eba) (ReplayFast.packedGroup 6 0x50529d7c6eb29da097c9d7838b026a14dca7554ed8dd60e44a44813529d7180c26a54e98ad6158c1f554e783b6075c1a554e5890a109a9ebc3ed0d7e062433687369c0b4f5c70286d6a9c7198ca3c83ed0aca104aa70c6ef1015357e32e8d5ea9bf19849e154dd8cde122c21354db8ace1d42a6cc2cf02d9535e28b84c4810b361c04254d58aca1512a69c41307d553461cc860f0269533e2ef87aca99b053c0b453d9896a4f6422f54cb89621abc0d581c703a21b5aa64c1d10d35531e119806701115316300877b0f8d530e33b94c1872e0e340d7547f8cee0e3ca3f460b8c1652fe1c987c6a97b0e343e346bb8d761b14a5dc2350dad52562fe9494a97312e404654b783a21a729a2c609268952d69e3878ea96719c40d554b18cee52140d5838904620d2aa57c5eb024152b62f38120a95701bc00c54a98cba08540b654a7a51e0fd4940445d8a7e032a22cc45d0c6e1162a52c5670eb1061e0c38164a947198c0b654a1819e006aa4fc58f0839523e10386710cba523c251549d8b62373aa4dc1af06ca06aaa4cc2090355525e338865d0d8952562b28812a927177422b54918cc606bca47c169035652361c382f92901522e0d79481035552261c880c90c1204daa43c60d0c1e1b12a42c6770359520e230806d00d5520611b8365069551fe1c381aea87b197ca1e547d8dd61342a3dc6990d360dbc2f487aaa8f3198c1f454758c1204c2a39c56328e318141e4546f8cb21ef439c546d87b6006c0ae8509019a0a84065546b8caa414aa34c6e904b9519e1c5860301fe04ca379c2390de55196154815ca8c708cc0d554618ace1d5aa2ac53d0dc61342a29c3070eb15146048855501ad51361bd82e32811512e06180e6821700d408547378c0e0e4c39b87c6a89319dc0d781ab06ca08e40f554478aea0c24075544584820232a1fc57501cd041e0018106a87b14fc1f6543b9986035aa1cc5750eb150de4c38b0701262922a19c5b10851504637093a29cdf17742f184d28087010c73745a9808616a219bc043066d204e02188129083010c4204641808650421e4c0430c810d2e02183c886930d241da834aa85f072c0d5542d808606ac0b4816d03960be41e454278af21184215542598ea27740498a8aa847352463f8095147550763378648a837121421553c18dc24f02a0bd3e70f71502e33a833f03594ff608793f581424fb63ef88048d0707b434153bb85ea15843a586cd1cfb221444a4e3b833a1a1c3b34043808639f43268e3a9d070d5441f4e7f819e27f2731c2a90495320e33a93ba926b02a406547d98b22131a3ead3fb10dd1f4e2d984288c7b004ca2c4633806a4fd21e0c3cd083101462c7841a8087010c23080508087010c73187d90faa199449a43bba71a0d0a028c0510fb21f4c9b9429b8cca1922052c6eb04bd010e71d86511d0639fc3348c830086120c0524043890619a43ea87d90d2e107c3ad83c107760a6c36f83430db21b7431e863300853a0e3348e7f27da3a0a14dc66905354fb6028940ea7bb19ac32453cb8cd607540d553c78dde21b29ddc33f035d4e4620f85b8a71f0ce40d75387a7ce4e5a9c2c88511614e0e333940ea6fb19a42278426a6ef215445853738cca1aea9b8c669084d4db617e8756a6d308cc9b0c0890002022a9afc13d10e221bc3ef945b00f20ea406d535386ce047a9a5c5db0b7d0a36374828ca68b0e5409a5343805a0c1407553418dce16d42694d6583da3592830c0091f693a2620986310a893a1628c8da29d031bbca044e5f80b201e2146c28d04b900fe01f8e5e9cf716d46e74e75855a093a01fc1ed1b8a39d40f9864d202600247da81bb08761064230806b00da00fa0f3c23703cd39d6729866d281e1974739c64d242539be1b5822f0791399e32d83e89cbf371432680091f6a39660dd819a8e0f1b6c38387849ca7193432592d89c8b0aac1254e41896e1b5a715c64b1f71389e27090609c4b10ec21a8f8e9b3f1ba41438d9e9bfb147c6fe4e218c9a4b3270dc16f1c330a840ae4e1787ea3b5270ac28105b9383612084bf0dad382e28a83da9c13192c9684e0589620fa26ffc3850e831d043dc4dfd8562368a6fdc28f04b537ce28c8df29bf306ec01f46838d0605b26fac51f1b4537ce1568da29bdf142439042df8002022216dc2df076e0b6a6edc31926f1375e373939c89f313e42694dd58af214246e74dd388061b0c43845a98b4216a43204dd1a42207cc8084dcf8dce13523c1c2f5107d1e063c186470f01373632691be9aeb35d41ee4dcb90aa21c26e4c64f0c9a46326e3c26904953716327864d238936ee3748db78cda4eb26dac1f303351c7638f871d0f960e0c68ccd190f7136a623484189b47033c05f4d9f865209726cdc16d02d2049c6ccc2f905b1365e32e8d958cda503a19bc32d066e0f226c8c5ed06ea04826c3c65d040636060bf81689afb19b432e93769af70a4467d4d778a2a14648644d7588c21c843d886c49ad3379441f4d65854205b26b0c50908c20fb26afc21502d135761b987ae9ab313942624d5583da066a6a9c18502d13536037803e9a7f05bc0f681689a6719b432d940e9a3321d44594d17851e33ee374833d04b933e621d841899ef1b142bc935699e716442644ce38c9e48ba66dc46907b922ae365888510e1227e1c193ec862f157c18b48938272)) (q (ReplayFast.packedGroup 6 0x598e24882151abe01ac01583e8acc32f9c0d5452f8a5e101c1f54217871e085ab2fcdcb08d95976ab2815ea90f521c099565b89ca131ab2cc2fd0eb1595e1c58132acab01ec3f8862aaca711a420e5651909a21c2b27c51719e5593642e84eeac9706ec02056498c1a04cab23c46112c159163de8786823717ac08d564382320d9c1b881acac83549c24587e0a0df138c83750b789c6138485b563f89c61384858563d84761b5a7adc4e309c23d6ab1dcd63114d222e408888aac73226c432859aa0df1384837563784d657b2b1ac51f2c670ab406056318b6e10aab17c4f3099958462309610ac5b1454262562ba4a645a418c9288ac5305b417c8168ac4f08f4b0f562586320672b11c2c102d95886066809cac3f05a40b682f9032558761fa83d8ac370b4c0b5561984d60272b0bc4e92649585619d81acac2708cc1a5561183da4d6ab07c3950265583628b83daac170ae40b65609841205b2b03c56309fd581622983c8ac0717fc9a556018a1256daaffc3ef08c251e2afec20302cd57ee2b18506abf30dac1b19484abef0e3c02155f5842605b2af9c011124957c607e95ee889b0e1c1a54449889211327f7c3f507b53fa67f78fe8abdf0d9c08e55ed86320932a38c42b2a4251c2af5c62d0c5e141aaf4c6370c76141aaf3c7bd0ef957963018130abc70bec07355dd89a2577426a55e1872a04daaefc47b0da24f5aaeec5db0a0d576e2ef87a6abb30824a4d41df83be07641a55431841205a2241c483085650c421355d78596096aaeac30d2b5d574e19d8718a7f34fe40e155d18bb6178c21455cf8ada1d42ae6c269055a092aae5c2691cc557261348e44ab8f11dc2248426ab8b14b426855c387ba509c2645473867656baa19c5b1286651cc21555c18af2063aadfc591083556f619c825c8a0b14fc1f545038a0a18d42815565861a5592addc5171841113622683c8a92b0c741265025a92a10aa7f4cfe909d240927f7c4e109c63fba0e4c1c903fe06aaa16c66b285955d609e95748f0704ec3c1489f8f96227aabec13b2af922ae09e88aaa83f04eca0f54fd827a53f2a76c38729d90c5e09d831690fb17d443e482785ca209a3eac13b0fa954b624d952ca9d704f4a754085800a02129ebc65b27ad51361a7944ca9235244a5142258abe0892208c7cf0821089e1b08226a82319b4a08410b8bae042aa28c2ed28a11f763e687dcab2b1c0caca558f860e563aac3c5612b0d53e62ec94f8831f1bac26a418d831e0f0c0c6544b85f6512aa47d48f295150ce3399432a7431b849d0546f8dc251baa4bc209292d1fbe2ec87eeab7319dc214552f872254ba029c37100a51c162b68704ab6f198c1f655178732545aadac66307d556ce2b89452a8730c24a1c5445897e5112a1fc309287d53161c694c4ab6319dc0d753438ae64d0aad7c6eb04b922462f38890905717b441555ad8af2142426a4dfb8dbe37eaad5c66b03a2054c00281ab282a096aad4c4b30111569e2f287acab4b0a540a945c3864a54422e0c5c30c5a1702ad1c65d2b43080c0b6559f8a3e0f6aacec66105a605b2acdc6e5059a096aaccc6df0e194cfe1de83bf267d565e2ae874aab2b0dbc18195938f5618d43ac55918bbe1eaaac7c56d0eb11dce1b487730f55563609d82ed2811562e11086ccab1308c41c78161042d53ce1e183bf29e5209e1c2855501721c6c0ab80d9056e209c3f9558785ea1d2aac2c0db09e2560e42d87f4ab0318ac3f88078aadf1d8cab7557f990a0362abec56105ea517aabdc5d90f2555e642e84f0aaef55c43e35575894a00d4436884b088555ce3898756aae31b64aac556f86fe1edaab6c51519e555ae3308648aad3245401a8a6aaacf20cc453556583da06baab1c1d10359558632c8800aabf1b8c29c84d4aabb122ca85555b8dca556633293a2aaaf1a2c32455558d4e1922455c22d095622aa3c1c5610f05554e0098b9aa9fb0bc4a7e541f85ea1584a0f5551811e0432aa7c6ef0f21553644b874caa9700c422f54fd802208a4a7e80daaa9302dc0aa82dcaa8f209c15a554590de550e43185248fab1f3c17a85610faa1d2aaa0c6e504bd54fe17b82dcaa7b14546ac553b845e07aa82ad53b20aa138c8e4553b89c213948275539864e0972a69d52329a554de09c813d007554d62b780ea9ae735cc0b98e00aa67081c0b44e298ce21afa6fbce2904d237daa98c0fb0bc2047aa97c0c90c1204caa96c5510bee18aaa95c677084d014e02994ae8e0b0c0c3828758aa5308e404655278ce2083c0d75431a8625254733552585a652a2a91c3eb095e0fb2a90c429095a10aaa8fc6670db61e543c2551d850e0972a8dc8070ad203141db80e6aa3301542ee8454aa2f183c3e35515851e1b7c38755138c7e16cc32384d4aa23082c0fe834aaa1f097417b825e8fcb18bc31887e4a8e712b43738e6f0dce373ca3984d2aa1b138c263550b8cde10aa163c333058e097aa84c8fb0026264aa83c30d0499541628c84c8aa07145c264550183a206aaa7fc267049953f6a2d945ca9f750ec08854f986c21e3a9f6c10f27da01daa7bc6df04b553d61be83b2a9e7094414c54f185f605aaa63c4b3298d53be17f82f702d553b61a5832705b107a62f0812083cb07941df81e8a8af08b425586cc8a97515c03c45478a9618bc2a354eb894a173c437541585f2) (q (ReplayFast.packedGroup 6 0x1c7ebc485c083f707ec38f505b814a54fcad74e279c4e484490b84e520ad389e9158e2720b548ae27484e324555e2e2a385450aca0fa2bc4c5bd0bba54aabc3c239009207aabc2c6d703115e0e1c8825eaf03073414381ad0c8e097238fc17f0e3d5926b24806aaeef0d3cbbb577f8dd6096abbed5170c1e566c099577b8bda047abbcc64504b51f8e3f188b4aed720ac2f693cb023d1c7e0e3976b0c861c7abbbc2eb10695dd61648164aee70ce40d35771903e22d2bb7c24101115db6197833b0f8d5dae0e381fb03555da636e84d2aecf0e3c11a834aaecb15c43a857638db61c3c384857106061d5abb0c6450c8610a426984d50bc651c62b19470abcf19b4af3575d8bb6158c2fe83c8aea710dc20d574185ee0bf438556e98aea0c243ab56698bfe0f229e0c4e12cd145be32f88009b5b0984b4e43e1ae1e19bc328974109065d7409f82a92782398cb59831b06220c3cb899465198a0bac005916f0a325ba41f08dad2ea545bebb0901d2822122cb18916eaec34c24ab0930a82b305640d8816f02a55d062419740aebf54842f5845ead1b5a340af575dae1e1954badc48323a55d6632f91f6815b013c05694aeadd3138cb7457578a2e570ab33c6e72ccd227e2fc889ead2712bcb4956278cb6589a455c7d1115559063379640a86719cca1942278f9a089ab8ac6612e2914be32f852eac131974b0455d98ce25762baac6e32bad585633a9614893b1274ac555c78cde571a282c65f0a095d4e0bb817527c15d4628483ef07c95d3e0898076ae9b19548ce53c1ae1e4f02ba5c65523ed5d2610497478cba05a26ccc67b2a66128cb1183871b315d1632691d4ad1707cca15567fa9961af29e1c1ff06954f069e193c12d1558ce3289028abbf198cb3f8d5f2bbe381611f8e04a7834f04b1997438cc64d62b8fc01f2c3d5c2e36d93beac675c2cb19925d2cea4c52b85d70b27825b44331866710025b02b19d71f2c655cf61c882d8ae3f4f04b8f970bad364c5ab6cc0052d854f06b9f93c12c6758cc98a53c1a7825b621a0c36506815b6691296e524b94f0632f93c1244a4c5c154968e8efb1e543be568ba7865cfc97653c3ad164f0cb9e86632d3658cc32686512db24cba9e1d68b0cc25a6c326865127864cd4b859330ae7b19548e9800b000a00248498f211f82138c06781050135521e10a9486ac47198410396232e795a2eba1968b2c6648cab45d7432dca58ccb45926cae875d14ba1865f27865a6c91a5745ae86197c9e1968b2dca5acc18e926eae874874b729741ad16495ab9fc7d907a256fab45c2a92d665a2c0af483986324d3a38fd4cd02a50f86390871f16c205743e5821d10720f82b9ed533040e5c54a455025890a4092b9dc48507d95ce62508892a7ab1e549ea573785563312b9ad44500d55cce32a90ceae631644b29572f8d2e1a943be569d8ce65a72b96c1d12e571e5434c569d8db65a72b94c5792a195c9e32a91d2adb71b6cb6d56658ce65992b18c6732c615c960e8940aae470ac466254438f9e510ab90c26104955c7e33093c0ae3b00247e0571b9a62036ab8cc1ef107d5c5e09c813b01355c56168821102d95c4e09d80ba8ecb1f2c3e68764ae231454900570fa9ae0f3cb06570d8cde5582b85c6692ad55c263778792ae0f19349385403a8064e5a97fc65125fd5c1626b8788ae071b649d347898f120932b80c64d25f91e263c48766aad71b64ab556ff8f2a1a5ab7ec65522715b8e33596e2adf719548da52a98c9a4aa2b7cc66b03a60cac0d652a98ca24aa28bcc64d22f1598e32692a0abbf124452c94a9042a598c1f485652bbe104ab7bc6df0c915bd625e8412ade7194488f56f183620672b77c31d26f15a763ca969caddb194498f56eb861a4de2b74c51909895b9e18d9378adcb0c64b59569d8e1e1c2cae8969cac671464b1956e383aa113c34d56e18f421c42b6fc65123fd5b7620383e6adb71e5438756d9a6664e0c99b56d7886e3e52b6ac4371f2d5b4e326932eada3193498856cf8caa5b2ab66c65124d55b2e32891f4ad9319ac40054998cca0744a4c56c78caa477ab62c65523455b0e32a9192ad83194498956bf8ca23cd2b5ec64d245d5aee326865523e55ae63268f32ad6f193498e56b58caa47a28bbc65122ed5ace154824ea4eb0c7493a56b18ca245eab57c65121615ab6326911cad57218429353258ca24c92b54c651261d5a9e328931aad4b193485756a386364d3a892c64d0ca24492b50c65122555a7e32890e8a44f16449134f65886e3d92b4ec56d09fd40961f4902507d95a6e2c9831d01ed5a666b188b4ad2f047c05a44d989ba136441f56958ce610aab49c6370c6212d42de8424ad231cd43245491841219c4a48568f863a093a9e1c67327854096242902529c95a36127968b83da0c34ad856898db647fa9cec6e927395a1e2ca841aad0b12d4a7156838cea503ab40c5e908bd59fe248821527ae52a2b3ec207292159ee38787092cef0c0ca3044838cde120a3c4c7892ced59e618c831d235559de130870eaceb0c6473a56738f125452b38c65f278114fe29f8a58acdf21343fc566d84d6092ab35c2a1294558162289604acd313a48345667879216a427b84cc88fb123c23e83c8a6b31644679850926b1040e081809eaccb16dc21455758bae55d2b13c491042a357cb31962700d5) (ReplayFast.packedGroup 6 0x18841d380050006224408381e5023223242f6867901da03e4469885311821d843c880c91136232c4328618845f0dc41a5823b045e0014001810703ca014c2f68d530e9b190c34b411587864dba051c00107220bec06188d101f2028c429811506e20d2c0c2822f0d0d04561c882fb0186234407c80010146214c0aa81150c4e0ebc1d5813d001e220448380030046512ca1f88ef0ade246448886f50e9a05ee0bd881111312206440888b8bda0dd408348818002028c46880f9000a03ec08a888a8147028c440944a91170e4417d80c3027a214c0018023004a1fb4a25943f0d0e56d4317856f0e2204dc2678da500d2254c4a188fb1256222c4a74df1896e115a468c391018623440994d93865637c40da8d9290a7501c16a411581860bec1c88027022a04bc03f8063069619041b68686822b009c06182fb072203e408a834b1b5e01fc3438137014618b4429411581f2030c17d8391077e0db408a86872896018c31d808893ef04ec4d689a7135626944d1841707ae39324c5c13b032e27cc4c589cf13f627dc445c141111536ce1b881e091170f5c6f4417d875e0eac441888b02f936be1c796129b3b12e422b467f8472078216fc67f05bd35fe0bc94e10f21186631086190ec225f62618598919f0e1c16e4877879638ca40ecd83036a3792343d76f280a097416e864502d10cae0db81bb1afd0b7e70381f31b3908ce0018118810739447078629075e0e8430c813b027204f443b8687116e020c119805700fa018c032800512ce51244b9845912e207dc40e885708e2105c4bc80ff2a4d08ce0418139027604f47288687116e21dc707948912ee0004002802112de0b7c11984b9096625c4a95897307ce233a16fc139027604f445b80ff06561bcc16f94c729650b7e09c813b12de25dc4b993a507ce0f5c22c8d891caa393421d8970846702244248233034d020e09c813b027a394434388b7010654bc09c813b027a394434388b710ee0e44707897d29a204d472182df0c1a08cc0c4497d827204ec4bb813d116e018c0328005289225cc010845912de0f9c4b888cf87ae362472a843b1c991a1e1c88e0f0d0e233c6d7800312fa046403183672f0d36be4678687010701f404182de919f1a1c707839101f25e1c0319489046603ec728813b000a000c00080890c6e18ec0838853077a39dc32384d504ba13fc6d78da51b66275a343c8771ca2383c09d813d119e36ac4668e2300021a1a711ce0f1ca204ec09e8dab2a5e000c00088210232590c2f385ed06da191c46484cf0e1e36926d5c0fb0bc220824bec13511a318b44104687827604f445d940b01f220ac460948511a611643b088c50d0e3a1a467c00110ee3944707813b027a0dc4a9888cd000a000c083953b03d6046402985ed190608ec07c88c511a6233cbce88c090ef0e447288e0f0cd621dc38c81af035a08bc0e9834b05fa0bdc4be8dab1c46000ca98813b027a233446888bf00a6048446295b90c5a179c2f681370e22232403486f5118e105c7344e239ca204ec09e83911c1e21dc38c866b035e06b40e9822f06960bf44be8dab2a620bdc0648003024222442f68db98e22133c6d288c89b57018c4248637000604824bec22f027604e409e88b700c61fec6dc48779c1e19ac728813b027204f443b81d51b5625f445b4dab81f2000cb21497d8722383c43b81cb03a60d2c17e961503a2394409d813912d225f4711952f05be019409c813b12e625dc31486270756003c001802112de0f9c1eb8dab080237a413a88472a99388e09c813b1c1e21dc0e581d31ca258544b481d10672000c6d9cded1b66099c7114db9827204ec4b794892b5225dc4b983e71b7121de707866b0cf20e4472883af07560e9c09d8139001e06acaf7887700c64d844b282df2df258541a5896905f25e844b142df872204d431882dea6c3018c1c880f9026a18c49b048778cf2394431083af074e04ec09c813d116e22ec1b386412c2a0bf417c88bf11a222e40a081c1102e228c43b979f11a557be09d8139027a08cc0fe88b701f204d4001862d2bdd5e860a081c1102a20340be579f8bda041abc3c1af034e19ac1b880052f0d5e7633f87611d0d5dbe16a82d90cc205a273bc1af035a08cc1b8834a9ca3383c00182fb0722512c061862f026e04cc3388e510946588c19c82d89ca30b5416e8339271e501402181ac9c8712fcbb74db987ae39426d7c001020e214c1b8836706ea06b4323870e9b4b36947198daf09d239da6d2cdb91b4a13947214db989c2138c6dc4dc39ca2370c28b8e709c1f001470786551bbd02c6128979101620402a56c36d29595e6e27b976881d30bec0745799827604e44bc897f0eba2602b0ac2f7089957de3308d81840236029cfc2f72c2a57dc9cf57978f2a199ca8f877f0c02176c2dd579586325894bc9c14704994f9615e828304b54f0e10994d8a45b1b7c12e52278c8a05aa074c56901d1488e2ed86010791457633a8786841b08349e1513ba27645742c885932595457696a8595258144ee8b4915f0b1e457289ad147227644dc2c79134a28f4f942ca859323b9450616182c9026544fe89f922d22821654911513fa28e164c2c7913ea28f489c8a357918dd6134aa38d5d128e152de33594b6af1f177420f85beaf1b19dc0d5578985020af4bbf553f851e054a915c6591c51))))) (q (q (q (ReplayFast.packedGroup 6 0x16d4a1a80b119f524d6169853d126a5152a02c5ff0fc94fae33195b72a4659a29ebc53d1cee4eb607f818ea70b180c304818e823b17b41ba811ca6df1b843369644a6c31344b0184d4a303195492451318c9a4602743c3f52c1939e62bc84ce9cef0b34aa04e698f960e0ca2e404b809654a272dcd491a961d7c6734e5588d20f62728c65f0bb613fc29c95232cd20fb2424c0891092518a726c66729bd38ce37193a69c470d5c5684e0f8a7239ea266c6e70999381e00084569bd31bac27d82910e1d1cee32d873a81eb00e407a4dc38cbe4eda6e0c59501ed36e62c795049b5f07b40cf4dab886e10626c7c6690c91362633293ac9aff0824a594d53836a066a4fbc65b2d0526c60488a06935f054414c498b8cbe5b22478c30d2a4d23ae374833b04bd234619d80a4919b004c04d48c18322054a44ccaf111e2004c4c248818cde19649c6482194b6259404a8a66834b0694324481d82e6056a408c6e1276d202e32e829a8ff7198c0a6816a8fdb1b9c6db47af8dc2579a3c7c01711911dbe0f9815a8ec317b40904711871a0d1a194c18105020ca22a2c6050a891bd6322816304b50e56ad0816d072a0d2a34fc28f2b31189e375838b2f05187e19580e68c33063cbc885630c0a15222f5c7a90f5e16842f2979084ef187c13b44738dd60ebcbaa8705051e5294a3e43af8eae51842b684d0830b061410081688407080c0b4823f27ad0eae1b483a18f52533cbcd87ac86030c04bbf432b8ad215bc2684329aef205aa16fc6e52bad0b562f683750f56002467d811e846708f4046422faae21b5a10bc31f063644c20f2c5630bca0f22098c391019604c20bec5fb0f9608b49f5417b819604ca08cd37f0f8d04563b787c6820f12b422b84590bd21a62051c32928d101fe20b85c910da219c2cd401d814601fc17d83910186045416a801d05ba04e409e80030fda512c473856f0a5e041a08ac07f01860bec09e813907560ebc31380a302aa0e4408a82d90e26003c0018023003a50fc46b88eb02f61d2a08ac13d0272028c03f80c30006009400e87ed2896239cada856f020f51f46e140c987ae11ca041c6cd270a1ee203fc0a3010604ec09c807f291225dc09c813b027a22dc0ca86290c4e003c0028001003e0084721896312de25ec0648965065605f40da8d8e8193390c4bd823903ca56a433c897311060f5c4448847080101fe09c813b014604f445b808300fa01944b9807f019225dc002802112de0f9c1eb8d891bd206d4a9b407f814604e409d813d116e01944b9806312ce01fc1c88083022a25940cb896d28ce04641a5836906c6041c19383292a5e5df401089772f3225bc1f383d71cb5041e09c813b014604f445b80630722041c08cc1390276028c17b8969022a259417c896302820a844404115827204ec09e80a3116e01f4041819502320ef408a4119814604e409d813d116e018c03f839106960d941b5801f0d0d041e00f976e814708bc1c8821706da0bdc1a58119048201fc6d7823901460004041813b000a000c08394af0c5a17b409b869f05920b7a117c21706da0bdc002800305310466051800106da54c409d813d119a0e4417b834b0c420e9c1d080050006041ca79829f053204642f688c10dda091407688d30ec21e3cab38320842f028c00080830c420ebc1d583a7027604f4007822f042e0554002823306ce0dd430c85eb117e22ec46088b911a60cac0a08dab02f2233440587612a9d17ae30c86f504660d9c1de839100c61a1c06481230bd518661198367042e08bc0518083027604f40b086188deb08cc1ba8367077e08bc10b800502aa028c0418195027604f437a95890c33007c30c46f5a912028c00080830c420ebc1d583a7027604f40078dab0ff622fc45d88c1119a22e4469832b02821d846bf4233842e0e4411994890dea041c388862d0c6a04dc169936c8deb0e4415f881084670004119881d042e0e4409186f505f2357a37ac34b030a0804343421780020e4437a821710422074119812310a5208610b86f5045e028c000839101060d9c1ba88530192048c2f58dab0006001441085e7099e22622f5c22f01460004041806300ca001400f88210042179c2f583e711a236ac21289f691a304ec4c588d11375085e11780a300020e440418195027604f4a4489af077e0d9c1ba82170c320224318813501f600143fdce4301121fecad484b9084a0f9c34f8d9313ed26bea4486f5045e028c0008391010604eca98881d069600140018107295e179c2f684cf113236bc120869f05bf364c4cd89a513660b7c4d74899827604f446688bb1182232c46488d31b26130c6d287612a3e39e2388c00101462074a98822f010604ec09e80050006041ca5785e70bda133c3888da5119226a44fc8daf0042234237ac22f01460004041813b027a0a841e183bd05fa0be4a9886f52912000c08386370bce17b40448db88deb08cc40e81230de9207607c82328deb54c444c806300ca04ec0028003020e0084a5785e70bda109438886f5103a23444f989f5079627e237ac9ad133a269c4d889a3134a26a420b86f507964b1a468c13b103a065c4df89bd0796270a44cc13b027a22fc45c88bb0282220600297131b81204609b862d020d186645e88bb032e2302117c083032a0e4400080a306e204541179531027604f41a58239119a) (ReplayFast.packedGroup 6 0x123e1b783730fa21f2c3e78b8317122e14208c3bf077a1b5c33286a50f4219243918752805b1c043ac402b86de0dcc1b48b7506ea296c0148b77069a123c2f781390c06183c306860917022e245bd8b7f0ec61f2c1bf849b2a5a154443a850c80530dbc1b9802d00560f24014860f171100a6016802b0792180c014408b933a1c04a1c4029869a0dbc1b9836916ea0dd452d802d0052241c01583c9091e022c087803516f200c42f78b810ec615cc208858a8ae70dcc1b4836f16ea0dfc43588b30f71143641988b30642580c12544118b32166c261841518522df2045c3c90ffe21949f3880916ea296c24785ef027218245bf86030c1e18345c08b8916f61f2c1bf87630f6e127c2cc850d0c5500ae1b783730052241c1ba8a5b06d22dd41a683bf076a18bc2a685710ae65c4c5c2899d05ea022c02b802b2882036c01a87f916f21f7c28d8b8308171a4436b408b80e20434401945b01ae01ce05b813680e303b4b64402b86de0dcc2b9899d0ae22e1417a87cf0aca2dfc1ba8a5b2e261534317813906d22dd41de834d077e0ed402b802b006a01c40398b790116043436780ed170204cc05b84110bee17e45bd8b890eda5e3a045c6c1272a0ecc436837d0bee2d940348b7a805715cc4ce801115b2003c2b88b8505ea15945bf97130a9a04443ff88031036516c06b80b916e650540c88b6502aa0df410f81f880530dd41b9836f14b604e41b48b75069a0efc1da8029133a102c317854d0ae21594b898b8516fe1f3c17a802b001e0234045803102221b04404806300ca2d945bd87450bee2e0c31584992c9900ae17a87cf05de510407680312d920234031813300562d9405b8ad906fa0874abe458b8c122dfa247c0ef0c062e02205c021005a0efc04583c90c12102c24787e480530ef41df8573005100b61ba837306de296c1b48b75077a0d341df86350bd21e742f287a30f4a177c5bc8b8101de5de44018805272a516c3ef977d005a162c014c029011a001c075458b96ea296c5c080ef16fa2de405a899d0b16022c08090430816412421a9045090a10922c5c00f00561ff456c402d94b62de4bbe8b75170203bc5be813900aa241c01a84a5005a02d44ce8f4d1eba35e42ad886d0b0e162c7ab8f550cde1f4a016cb7514b62e040778b7d005a4ec4080840b1eee2f7c114c53b099d00b6007802d00f608a456c577d811e590c0759343001e00a456c8907006a1294114807aaef3043c0868035011e590c483802901d55c4e2b585732c855936b268b788eab1c043aa56c981de2e043018134acd32e0cb26c6911c815916250886d272a043c01880350112241ab21d615133a024c5be5615812e02444d45613ac26585455a85c7157158562e485cf1589584e2e985d70b9a3482ac4c4c30be25512025c63b0c6a011c6ce804b08be5114ac453ed871604da1cfc60f0265009601293b087370e7c1cd93ecac1712e402556038e361eda064c5f7019152d63e685cb0bea1d74a5a55ef8276158443a5579aeba176c26584b7084e16e2293c3d70172149a395c72b28c104561c681149f87167404a85d10dee55e4450451b8956146a7c0cf811f8649640df8f9e9f0347547c081bb23393f0e0db81b51f8542a617690a8abcf007c04655d7812a18f625482ed0c7956a6a0493f7038956263348698aacf172c3c9555386c60e241a5554f8cba582aaa6c24d098e1bdc3b35541841219c40d7865d2c120e1ca1655058562147c05f412b8256048c03481af29360d12a7ac769033e1ec40f687daa9e7132c38754a7a94e3c2aa70c09305dd531e1a9835d06b22dd2a57c14110f552965a585cf1671518e2c79502a87f19548d4447b88f60f229e0c4c31c6a4ed2098c1310269415682a91c323da13a482853558caa48da8d3d23724a60c748a45159a78249242729062a0df41bc92750b7a58e16448b24275a16e099c13a92a2a16f42c41349078a153025406d431386220c4a238d089216e42a218ac499082e11c2189c313062a45627b9cf6f1f5a0c647bc4f6f863e0c6c7b74da1821e0c8c0dd81b523f92f96326919a97bf3dc42708f7297730ecc360810c976f17c4261854f2c9a21ba03fc5f3093201fa5d3c30d0f09245e8d38651233524562aa886c910f022c032806316d91d1611094f4862f1534317863b0276142418b809101262e045ba8b7d16ee2e0c2f880ef0ada1f44315886f170a20246b193fb10860bd408795970062245c06c851f08010c5e2a6863b062e1d14007888717be2edc3e8808b011a00c444985f700ca2f32443c00f0a9a18ec09d85f1122a221c31580311012023436795531211245606687d1174e2f94077856d016a04046d047458a9a04ec3a285f1122a18ac3e883ad174e246607782ee922b20246b186cf01b60bb45ba47458a9a18bc09d8b81176a2f7c17687d105de036c07687f91ac61f7ca968135179a015c03289150a3708b403c43178a9a04ec3e782f50e8a036c688945b112e21bc2f88bb52b2e146c18b47458f9e1d14284854d0c5e18ec00789170062224c44385f7176e2f34032808a922f04ec007808d287e245c5db85cd0be224643e7886d272a2ee40488b770026241a5dcc411016e4d5408649199772004c48c4bb7976a004c48a4917922e2edc255890a922f004c2538916a87f2ecc0098912853b0efc1e1829ca80f)) (q (ReplayFast.packedGroup 6 0x46426585b9062e2e241d4855d0ac22ddc4ce80c500490ea620a84cb06ea0dcc1b78a5b16f2175c3e880270c7618c424b81392e1a15041ea847516f617ecb2f4317ae1a1f1a08cc7a106e60dbc5c287d1004e18ec31884970c6e0dd452d813906d22dd41a683b516fe154c0a58b8902321f1cab0866f0d621acc2df8b7b16ca03b42fb837d044218ac3c18809133a5544a25414b8aa61f4401384970c6e0dd41b9836f14b604e41b48b7506fe1d1206ac3730d8e009c31b87a70cca1a6a016c0270c760ef4016402b895a2dea013c36f06e60dd452d83bd004e174c5be802b170a15b4016402b86e60da41b7802b17120dd452d80270b9a2e042e98b7d2eba18442e28603079215ac2b7899d00cf0bd45bb8b7f0e2a2dd41bf9597270e2232015c37306de0dd452d80270b9a2e042eb8b790ba62df41df92230ad615b42b78b77170a2674b34802985ea0ed41b9836f06ea296c2e68b810c021db43e386590e26174c5be861d2b2e4eec44a8221110a2d9436486b30cf22274aed402786ea0dcc1b78a5b06d22dd41a6802916ee00ac247814b1706019c1e485e50bbe2e042b9802716f5019e1b9836f00ce2e240148b7702962e0c253802b06ea296c1b4834d077e0ed431a80d50ace15d45bf899d062e1db43e387290e461d3c14d87a681ab0dcc1b780d516fa15340338b8900522ddc0a58b83094e00ac247837514b604e41da8b8507ca21d4315883d112e222440488650a4e2dfc2b487c70e261b341d4874a8ad30dd41b9836f14b60da45ba875b0eda2e04077897c8a4f0dd41b9836f14b60da45ba834d076a15a44ce9643016a1b3c2c5876d17010f961b9836f0052052c5c18b8501aa019c5c4802b06ea296c1b48b75069a0efc1da83e516fe15a44ce9643016a162c3b68b810be6149a2c5c7c70e6e42d438987332b0e09644479079272a0c7408643e586e60dbc5c2837514b604e41a685f10bee2e045bd876d2a2e196435886b916ca0884a10969116e503561b9836f00ce2e240148b7702962e0c253802b076a07942b683e50ade2dfc5c2876d133a1f1c38993bb0faa08842fb8b650d722dea033c37306de00ac2c583c900ce15b439a8b8480cf00ac2c583c90a9a0dcc1b7802916ee052c5c184a7091e0dd452d834d077e0ed406a8b8500ce19e43cd87470bf22dfc2b4899d2c8602d485a87b32b0e39f436447478cf204e443a88890d9103562a681390ace15d45bf899d2c8617e4437862b1126516c4048031021a03b409980b701aa003c009808d120d162e247837306de00a45bb837514b60da45ba834d077e17a42f285df16f22df45c085570b15019e1b9836f00522ddc2ae802b091e0dd452d836916ea0d341df8067079217a42ef8b790b162e02033c37306de1cd45be836916ea0dfc0148b770aba052c5c184a7091e0dd452d8139069a0efc1da86350e8a2dfc2b4899d2c861d1c2fd8b7b0f3a2dcc38b941f2b0e08b4110888f120e2d949ca806700e204323a3c2f5027221bc3c1889328b608b401880db120e003c04647458bf21c5443a88b3112e1edc3a3875b0dda1e9a39ac37306de00a45bb814b1706129c01585e503ca0f245bf856f0bf21c543ea899c8ae70dcc1b7802916ee052c5c184a70056123c1ba8a5b06d22dd41de834d077e0f242f485e516f22df41e585570b162e2435c8b652b16222436088470d9e100c0479643001e03aa293cb7d16ea296c5c080ef16ee2e0c253899d2c860c5c3678b7f100a159c4428b8528ae562c43c89070817003c44343e586e60dbc0148b7702962e0c253802b06ea296c1b4834d077e0ed40f28b7f0ade0c5c4ce402796fa155c253813901de17cc43a862b111220245fe94570d9e043c56c89072c8600c40138232829700ac1b9836f00520da41df840b17121a8435286ad0d5606a40a583e50dad029e06280a687cb0dcc1b78b7d16f62ddc1b48b75076a1e6c34887c716f219249c683cb0e662dfc1f283d724f6104695f831b2489052e1b9836f00522ddc2058b8900561aac5bd849b0d4a1a840a58b850aba123c1ba8a5b02720efc1da85e503ca0f245bf856f133a1b5c2fb879b10de1f1c32488630e261cd42938b7288170dcc1b783bf0822102c5bc4411805615cc1e4841106e60dbc0a58b8500522ddc1ba8a5b069a1d142fd85f916f62dfc0f2856916fa2674b2180b507961e745b9871721191e76a44952f00ca03b4483801310f11d161b9836f00522ddc250802b0ae60f241b48b7506fe052c5c2855d091e0dd452d8139069a18ac41e880927ce4e5c38a871716fe2dcc0f285692c860434076952e8c1f0f2c847458b894204e4077876300fe17d4b228b7b0c562024087803500ca241a2b9c37306d20dbc5ba837f00522ddc0a58b850aba123c1ba8a5b027217a42ef8b79170212843b1850d8bea3462208c37306de00a45bb814b170a1574015837514b604e41b48b750e2610441e485e90bca177c28644118c6a1c4c1b9836906de2dd41bf802916ee052c5c2855d0056123c1ba8a5b02720efc1da86d70f361a44aac8b790dc61284a0c85fb0bea17e45bd8b8116fe16e4299848b026d052e247837306de00a45bb837514b604e41de83bf0dae10443d0869117121d64a1c875316f215342b68567133a590caac872709422dfc5b985f905ce02e40a5450d96f22df45c084a110f9) (q (ReplayFast.packedGroup 6 0x94016802914b62df42e9802b00e20434401880527f621340338b8301062dec2568b79006a19f43e44083804e18c41b78373077a0ed42fd85f70be62e245bf8b810eda1caca4487c7170a2dcc38982e92b2d019e1a6837506e60dbc52d802516fa174c1b48027005a0ed45ba802b00e20434402884d100621741de802900ea12c425b8b7b16f217ec2f9803507962e245c087c909e21db433c86ed2bb500ae1da834d077a0dd41b7837306d22dd40138025005a00a430b8631092e18dc52d813900ae00ac5bd85fb0bee17cc5c48b7f17021db43958737170a2dcc174837b00ce2e0c25b86ad16f253745b280350b7e087c076810880cf08b49c9402b895a12c45bc8b83006a4fd4347402994b601d45be85d30c62125c31b8139005202d40338b830fa2224c41e862b006a4e2c4048b79021a1b3c25a80ed00e22e045bb8057026603149f48b7f082a00ac1eb846e80cf01b452d8b7d0ba6125c25d84b716ee2de402a83cb006a3614449402994b601d45be85d30c7600a4075899d00ce1f446b38b83002612ec5bb40678c76125c09c88930c5600d44048b79021a12d40388b7700ae019c9af402994b62df42e984970272003c0418b830fa221c431587df1012146c014810c810701b45be8a5b097612dc5bb8b7900aa0f2c01a8f52805b01b41da834d077a2dd452d807516fa174c31d84970272023cb2180e701d6003c0418b83097612c425b8b7716f62de402a83cb011600d46c2802d0c55020eb2183bd0c76023c075800f01ce02dc1da834d16ea01d45be85d3092e04e43e88083006a2de425a84ad16ee2dec045883d10e2218436180c516fe0f5c1ff84e30a45022e2fb80c516fd020e11687d116fa174c31884970c6e04e4016807b0c561fa49ca810f01da03bc0388b81018a2dfc9f485f708f22dea03acb7d0c76184c2ab85590ab6153c5bb8b85133a2dfc25a84bd0e562de44838b8906fe01d4347808f014d01d63ff93e72ae64e5a012c02706e60dbc0128b8309762ddc03a855d0abe022c5c2407586ea0dcc1b78a5b004e00945c184b716f2175c2588b7b097e241c25d8b770c62125c09c834d00ea023c347880510121f7c041862b2a5a17ec2f98b7f17122e043b686a12af1020e1ba837306de296c0138025170612dc5bc84bf120e00d425d8b77092e1f3c1d88b8500f61c04ac7801515b101d61da834d06de0dcc1b48b7506ea296c0138497004a2e0c25f8907096e2de401a85d7077a18ec25d8b7700ce00b42588b7b0c6e04e4af484ff0e022e143e7862b2a5a17cc5bf84cb170100b640487f1021e01d4014c05700e10096013863b092e0dd41b9836f14b604e41b48b75077a1f440128b810b9a00a425c84b5095a241c5bb8b7b0be600b45bf952d0aa20f5c404886f0d9e210c047840100cf003c00980eb133900b61b9836f004a2e040138029095a2dec2f984b516ee12e4483837514b617343e88497027200b45c2855d10ea2224a2b402d86e60da41b78b7506ea296c0128b81005a1b3c0478027005212b45bd85f30972241c2e687d10c76125c31b8139077a0d3438087550e5614043898725171214f41bf861f02fa5064069899c805b0dcc1b780251702009c01484ad16f617cc25a8b7706ea296c2e687d10c76125c09c836916ea0ef43ff939527ce21b42ae8b850eaa1cac389956f171100a61b9836906de2dd41ba8a5b004a2e0407785cd004e125c1a683b516f200a42f885f316fe2dec25984af120e2ddc01a822d021e4ff440280570fbe201c03d8013133900a61b9836f16f20da45ba837514b600945c080ef0b9a1f44013849702720d340168b8500ce00a448380350106043c9ff8b7e80530ed41b7837306d22dd41ba8a5b004e125c318863b0fa200945c0806700522e2407785cd0c6e04e425e84b316ee2dec2ae841710ea20f403f888910ca1d6c24e85970f8e2d9426086590d66227428040838fa204e401a810f27fa4e5402b886d2a3615844ce40678b9a04e404786cf272a21b42b080a9133900a61b9836906de2dd41ba8a5b004a2e0407785cd004e18ec31b83bd06fe1d8c2fa8029170a1c043aa87130f6e22b49ca88670d9e166404784c10a0100a62fa837306d20dbc5ba876306fe0dd452d85cd0fa2009c24b8139077a0d341da8029011e1ee445988752bde154c4ce80a716fd00a62fa876306fe03bc2e6849702721b3c03387ff272a1edc416886d0e261c5c190856116e609144ce80c305b10096013863b0c6e0dd41b9836f14b60da45ba802d170a00943ad879b0f2e1db45c4837f00522de42eb814b16fe132c27e40678bae125c09c88ad11664e5443a868f0aba241c25e8b768053125c25c84ad120e2dec11685fb010500961b9836f005a2e140138631092e18dc1da8025097212d4256890716ee2dec116855d00521e9c33c84470d9616e443f84c1099621845bf83d70bee148438987150f8e2e22014c37306de009c01284ad16f612d45bb802d170a18ec318863706d20ef43d086ff01aa16e427d84cb08b22dfc08c80010bee03ac4ce802900ce2e2206ac37306de00b45c28027004a12e4483822d0c62125c1ba8a5b02720da45ba83bd069a0ed42108317113a2e241bf939305d20bcc17a8b7315b22674061816310a500961b9836f005a2e1401386310c6e0dd452d83bd076a2de42eb80d50dfe) (ReplayFast.packedGroup 6 0x17242e78b4c90672cec2e38b3690631f2c43a802d09422cd43578af28fab0dfc1c18b0e8c5317e43e587e50f7222cc31487d516162c0c2e484a110e918a609d86210c5227344e989d70796201a3eac2230bf21f943dc88b50f962b441a889cf002e1f523f2c37f070630b23eac5f90f961ee445788b528b62b4406c8351017230b2286c7cb0a1a088c3ea8c7918be276462285f50b92128409d837f06a220fa286c7cb162e2ce4a52899516a60e0c250813b0a191f561ab822302821f546478cb913d60dfc2fa813b04591f563e583830faa33b466c89fb0bea1724250813b107d1f5612391b48f6f1f2c3db8c9b18a634145048ccb165604ec04a822302824f7a3dbc7cb0bf21edc6178c3d160227441c18351044604ec3a047b78f6e2c6c5888b290faa2cb23dbc357044605043f287b719321f3c50347e5993a282c3e7c13b113d1ede2fc84c323de37ac38d8c8906fe08b23d3c8330f6e584c3d387cf2c86531c09c87e513562b9c5ec8ba3002e24623f2c7cb0bf21f94250883110de26a4572945b002e036a419cb9917122f8c5ee8bc717562ef45eb824709860f2c93f47b78f6e1f3e5c68bb116ee2ecc5cd87d517691ede3e587b713562f445738bc317b22dfc09d80170b9e12842fa8c8521511ede3e585f90fca12843e7808f0f6e20c625087cb0796173c403899f172e04ec9da48078bf21f2c1c1871b1c8e50623e7c76100621f3a3f2cbc1178a2e3c5ce8b790fab130c38d824725391f3e2fc87cb09421ecc3dbcb9313522f4c1c1871b02761724a0c47b3894236943e485cf2ca11e9e52e8a6314c202d4536961314d2299c1c184a11b4a1f2c2fc871b28311e8e3d587ad0df60a6a346c5e90d1a1eb21b6c779299d02b61b680ac8dff590c37f479da4d2193c5f247978dd60b243a5825a8f0f181c3be44238ce6108a3c1c56d0e0a4db412d477d8db6199c3be47758dc618023aad77f0e971cd405247478b4e18c4316863f12ba10923a2c5a70c6218b4247818f0cd21814a3b473d9bf64db434f4735ab4205b4a7795528e670a24051472b899603f405a47178cde521a38ac6dd0ef253ca37fc70d288e2082366c6450e1918362ad95848a8b0fac2a283e880d3183403495e081c314b407080ca891b032ca23873e88f7123423d46c98522566a363c13b0a2e02f2359c29129ed1ac639e825c8d1f19343288f3a8cfb3b9c3258ee88c6f17f42df463386360672311c66103020b040b3461f8a0a4d0c22e461d85ba05fc1a5461787720b0c0c84613a02a00fc807432985720ca2308c63b27dd0176037805c8c03197c29c85df89aa173626883ed2a4617fc2ed94e90791165e1a78247289a20bc190458b84460d5c1d9436786ce03f4bbd457385ce02e406b456f8cd650ba2b4c3892901158609d89148abb129431945238bee155409d849b07ae20f443085228ab302441ac9451198604322a9c1c729820d2a18bc659062d148612e852104bd152e9e596e30d5e4df2293c6e309a613442cf852b0791148617b95b1290a51fc02144a7894e056a28dc66302d5140643188ae89fb1a6c34e87a1075913b629b83c889bb385c8b54435886a3d9225fd3ed020112d69a085b528160cfc448810089670cfca9344af89f64d02253c0590031127695a9010892f001cb4b448f831e51c4bc8446fa7ae4eba22cc25d2a1e010a210c6e9286a4e7cade44018d8a0fb43d88dee87ff188c30e94fa87cb330c088439f87320e7a1ddc36907750ec61b4979e875b08fc17c834a8753024c2e9943b021908862fa87cb02720d4c1104323847e08bca2943178f7a19b435e4079846a3044120894904762f0c1df821907721fac418807b00f200c4019805700b22adc68e860d026a54c407c80ed1a4e33641be8351032e0c8c3b186ab1a550bd624d80c885e70bcc07685f901f603e45e28b9d09861d8c2cc42f38b8e174c5e280fb14c50ba63f9945b10c221bc26e8522845b1f2c1a782218ec61d020bec7ab2ed60d241a386fb070e096a0a5d3972ee207e208cc3330f0e0e4c12f41098bb20d8408740d5868a0d241c481aa81a70e5c3e340c59eda3dbc7bc40c382e6029e155815c81430e1ca40408b8952157c00982ed01225162041d35f075a0ec42a580da80eb1b7427d84d080e30e34abb406786c255ea016c5fb0057126c43a4029827217649e387ee804f155c1e593f2804b0dcc1b7836906ea0ef41a68b7514b604e401384970c7600945be85d300ea00a448384bf097a12cc25c8b8316ee2dec5bc87d1079600ac047964301ce03ac045800f1ba500ae1b9836f004e00a448384bd16ee00945be84b916f20f2c25f8b830fa212cc1a683bd06d22dd41ba8a5b00ea174c31884970c6e04e4015862b10de202442e810d0d9e13b40768b81098216ec2de8775084d00ae1b9836f004e00a448384b316f612f45bb84bf17060dd452d802516fa174c318849702720da45ba83bd069a0ed42fd85f70be62e245bf8b810eda1cac39b87c7170a2dcc38982e906f6565c9c9888f04424e545b2810d00c601c2014c025004e0dbc1b9837514b60da45ba83bd069a0ed401680290c2e00ac5bb84b5095e12ec5bc8b7b170600d434785fb0bee17cc116880517122dfc5c087df0eda1cac0508737170a015c5b982e900e20dec084402b876a0d341de837506de0dcc1b48b75004e)))) (q (q (ReplayFast.packedGroup 6 0xe40e1810f022203b41a287e504ee2b4404988b518e617d49cb427793b603bc4e741c38f960b841db88050d82205c1d981c30fca06541dd4253816a094c6408c7718fa2a344ef8c3b0a9e130c2f8835d0072024c05c8db104b30ffc4494253844605041298acf15922b344c084c3012a4142129c3570072071440c86c10222025c0488a30845f054c05a822f1a562cf455e8c65178e34bc692814104b108be170815304a610a41174253816a2de45318bc1178a58545e184c3214d08be05a822f04a609dc5408ab712e22a4c1ab87ce84ef04e41ae827718be30c462e89d31cd2153c0498279a8b615ca13bc35d02721f2c0a08277194e347c6938383012e451c5dc42778272227c6548ca504b3025c261905084a72ce45818b13149a0d5c09c889e845f02d41d2822316722c0c5898b3b166e29344c780b9012e153c26183a9213a16548564221877e0f0cac9407780ee555c0a5c6d7077e1ea203bd59506121c4c376874f0e0208bc1918649077208641df823b046a0904345868d02a620aca6786a1274e5c34351805504a61f2c03b814b16d62de45318ae1177e0e1409c835905d6504a0a5c7cb2c261c4c11085f502960d1c1a180ed048a096c398825914ea2ad44708ab3156e0e1409e827884b304e41ae82b304ee23dc59b803304b10ace3e58bed18be31744938c5b070a09e62a7849f283109de1ae81390f960bac0a08279104a4f8c3609409021a0e1404b8c0e8297052c13b4221ac262ae46308b3b1a421dcc4a5414b8442052a13bcc3f163a335c54e8773126d08863e5837f0ec64e6445693e7272a20bc2868a4d05662a020a5cb351566316c66a82eb06fe088203bc0552c26054c389839d029601dc1cd841704ee24e46208ce1153e133c58f4277882e17d43e5837f0ec64e5c45693e7272a20bc286827705662a0a286c35101de36821cdc39b007200dc46e88db11ae1d8c0a091e680ef143403b837f070a300a03bc7cb273222b403b93951546311c673893d012e186a286c951157e31ac5a18d37099f00dc286407791621f7c9f38499099e0acc52a88ff00ee2bea267c499151224bc5fa80778072016403b42b382825ddc6c98dde82971f2c389814b14d62e945c08ae9179a04e41bf85fb270e5dda0a5c7130bea165c398814b099e0aca0a5c909173e2e2c56e8b6700b20e0c0ab814a856717d41bf8763272e22b445788671052166c20b8b7b15c62db45c882eb02ae091c15945978bea1f2c2cb837f0ec6133c9cb88ad10ce166c2cc84171796130c5e44597974624245ba8a5f1742153c25294c7006a025c44944cf8bea1d8c0778a5b148e236409e8830873b0154b0981530e260d1c1a180ed048a5e4412d8731073a133c2cb85f50df6299c5348a650986105c7e346fb8f9604e437d8b6516f62dfc5be83850932153ca0c46fb86b2043c12c87ff16de4f9c1c293968b2f29ac5e98b8106b20962267c4cf2ad2105c5af44cf94ca00d4487439d873a00e401b88e511ce23a446d88d711c6130c0a0841723b90e763e5839b1f0e0e742678a8918e631e4497813906ba153c2fc855c899f1f2c2fa8417150631a4633892902720d742a7855c873b0d5c0a0827704b22d3420b8b3e84ef295420b8a4e84b3025c08787ff10064f9c9e2827b073a0bac9cb93990bf22d02129c0552c26096439884cf0b2e09dc1294597967a2af43d18c6484a7094c2cb87711711165e37d839b0b2e105c5678d4b0a1a2d6a1cdc39b1f411bee6258c8117f231bc0cb86fa84ef584c1a3834301da091413b8b8918ca320463b8c7d12622a34637854f098617c409e835d082e39742ae427780aa584c13b8b3d157a1e8e4a68bc71a4a1dce1758141012e18a6019887a84ef094c3ce877104ee2bf417586288ee324745368be317ba2f5c5e7813d094a025c26184171cba2eda13bc2770736105c2cbcac11a722d24286c09705d652ba1cdcfcb036e3e0a13bc3571a7a2b3c6a58b5b12b6126404b82eb028201641cd827684b3059c12c825b06850966286805504b2165c64a8cad19822e646588bff032e094c37dc4171f41165e02a8597167a2bac5918afd04a6091c0cb8f9a8b2f0154b09859719be2f1c60a8247032e05048cc459785c6094c31481571f1a3dec2cb824702822e92314cb7114f2307c0a0809710f5165e7c98f7b082e05045e7450d80aa2c346328c8118762fe4637825302ae105c7c9430986121d5c3a986350df6192434586d7077e19b43d1430987860ef4170830906060c1c17e86d70cf21a2c34886930c92054c37d97650ea218d42a685670ada1eac3b9875b0ed61b9c37487710f4e1434314859718962c3462c8c65190230ec63b8c7d06a20dec11184a10b920f2c2f884c31c6a20fa2cbc7d50b2e32846568cc1196e27c43db8cbc8fab2cf45ad8b5116662d644cc87b789420f2c04a93c08b2f088c0a087b70b2e33ac6698cf519e2337c26183cb2385165e123837b1bc646b48dc859727be13a4076808f0122047456447b7942228745008a31048e0f2c8d64629827627c44ef8999140205041238de08a1b1edc28686290faa214c38d8df71d15214e09d898913d227b40a084c31bd51f561ab85f90f961f54111889f106232446458c8d13c212841e58095276920c63e5837f282e5dda3eac7cb0faa1ee445988b515a2086c41888339066) (ReplayFast.packedGroup 6 0x17dc2fc8b4884db173c1e584a1130e26444c18999130a26542fd821b06ae1f2c1c283d710de20fc8df885d04da09bc2784501827626444c9898f132a0f2c1eb8e2c85c319e4b74849f0a4a102c3ab875126da0ef417086ed0f3e0f2428084a10aaa143409d86211312264c4cc86090796201c4ca45558f962d441e58e388a1b12842f785250a1a173c013839b011e00c40909437012a025c4b1450d8bde0e045a88af7160e2b941ab821b0a1a20fa292c5570abe264a286c5cf10662c542fe889f294914062f78381166e2c0c579898f166a2b845898b3d0aae04ec24d821b06ae227c3e5883f167217f441944098ae2196c20444cf847e197406e43e58cb2102cb74898d160204ec17683e5164a1a4472094bb04320efc11d8af10d4a1a9c56f8b33164e0d5c3e58385106a4f9c2f487ad0bf60ffe3ad87b887cb1964b74898d093e2ca42ad813b0816173c1f286d70d4e1a4c35286a907fd127e38095ce88170c0c381875281bb0c1c06e43ff95be2c9c5998af1160226342fd84990f960e14159c21b05da0aca1f2c219078608ec11a8241047e51843ab87d715e22b7c595854d0aea2c0447a898d05da0d5c09e84a507761a9459943bb8f960e142fc883e87032bbc1c1838115f909c625085570b9e009c138883e87530d5c0a08d688737173c2ab8871109a1f22184c1411dc90b9601b95d685670d5c41f429d824605ea12cc2530f1e250a129c0150022281a110cb5102ae32da0a5c1731df904460a9800b0539043e0da8db480ef45648379264804b0094a088308804b0c24389959500ee191c36c86e50dc61c9439187272872052c33c86910d26088408783b5069a0ef41b483750f4a1d64317854d0ada15c405a8253056600940888259012e02544bb4259844a0b941238ccb04b23362172cca704b2326a112d07720f6138483941119b4a0ad404b8225022209661e590868223174c0888bbd1422328401c83e50ae504462e985f904b22e34644803906fe500c08842598ba609dc45688af272a516c08883a50072268a112c09705ca08945018259192d0b9650e8cad19be0bb42b980b906f6091caa387f2844b174c04b87cb0bf20b945c789e519160bb41bf8225272e506449988ad09364e546518065022200c472142e58f96174c04b8277113e22b445788b3272a516c016810d074a284c07689a513ea1abc2de821b0d9e304a15ac2b505ca2af44b88a93012a096215acab115222a6c15a896e85cb173c25083cb045e260454c8aa5012a091c839422f8f9617e4a0c837f07062a3a012cda506ea0da41a6802505ca08bc1d48c6513be30ec62c8039074a59bc3e442e598be2a1c4ec8c530b9e00e404987c927360442159c0b505660e7463842b385662a545618ac912ea2a8415ac2e304ee0e0c05c8247115e20a415a42b385660c8c04882e507350c8e09c8a07146228544fc84a10f9617e42eb837f28310b9604882e51a4a096465242e581220bb42eb803902225104401800f28b60644a2894a900e50ace5148cb319ca0244123907884a70dd405a815304a60acc5e88c7116962b0c514814106450ace1598375069a009462f8b09186e2a1c4ec82e518a5094e1ba80b506d20d341298025073a36941dd822f951a2a0453f87cb0bf21f9411743bb8752319458689df18763164172c03905ca005c11543a98ba61f2c2fc87e5272e22b4457939528b60ea404983a5022200e461843a993a6274401c87b2874b024c2b9439d93ae31745428c3518ee314409d85d70706070e3e585f90385094e05a825305662a545648a5112ea2a8413b83830f9604ec9f38a6704465dda129c0b504a60acc1ce8b3716a2264c59485d700721f2c2fc80912e710e7609c822302820c8c518889f13d10c8e048905284a704e405a964304a60e6c159c27520a9094e4cf89b5134a26a44d187cb0bf20e0c117c5cf03871284a0c410f8442052c34986912872565438987ab2b22171431a85e50bda514c3ac80b502a60edc170822f021e0acc0e18965133a26ac4d489ad2c86094a0e1c13b03862f745348b7f17a22f645ca87cb07060d64b21855b0bea4e5ca0c94fd115e22d424c891328b62b443fe821d0815070e2aa83231712296c5b982772c86070a191c0b50646299c535882104a7130c12943238aaa0d64b21825306460e6e5c9825917ad0d0eb4c827686470c8c2618b968647155405c857307521fcc07693e7068a09dc5f180ef17550ace56c8aeb15b62b9c523898315ca58542a7825984ee070eb4c8572821f052c34886932b221eac2e286350bca17b411782e1076e054c05a862d0e26043c0e18b0d14922c2457f8b07286e261c3e5835d007217e42a780b904b1070e0e18a5514a629444b184c3012a094e82890ab04d241da0e1c3570cf200e40e1809702221ffc401880527ce516c42687c904a626244ca899904ef0e0c3dd42538ab6035c05b813714b2102459585731621070e09c8b4d162a2d2c5a889930bea0e0c05c85550f9602441ff9418821f052c34886932b221eac2e285e50bda08bc1708153016a19e411182530f96043c1ab8141038604e401c81c510324fdc360940902220e0c04b809113d1070e0a083570446415454a89750f9e2b0a087c713021e2a245438a8512d229ec2fa854f09860e0c05c93970a021492087c7cb05c20edc389813906ba)) (q (ReplayFast.packedGroup 6 0x1d840278a03094a173c31541bd837a01e412c41bd837e044c0de890a837f0bac6868c09176234143e58385104e0d5c0a0858b19320b94688880d01b255240bc41bda1521fcca2d93e702262ecc5de8b690bf21f2c1c294eb07022eb2089c2eb06ae0504136407b8d4a032462889d117d6314c4928c5916ee0e142fc80110f9601ec04787610062013c62684a50b9e595203dc01105e2190c06d94fd28b60d44a758c3d189a1a4422a836d0d4e10aa019c6ed0066096403d95f313a101ee17580791346230c4b78141012e174c314407985d6004404a89471242242c3e5838506ae05049f040338dda00cc461892504de242a019c0b500f201ec62889d114fe0bc41ae8033045501ee0a08eb700f62aa404a896e80f7025c4d84079816a268c5bb8bbd16d21bfc53087cb070a0d64a7e40558cb20f0c3ab87530dda153431a8409099e5ba4120802f081608ec0a994610116127c0df801500aa01e405a86451d7e0c2437f40798cb20f0c3ab863507fe015404586592dd2102c24f840907865184267823b02a6090401787570c6a15343a986ed037e005425483b90d4a032411a83bf0432191403c8113037a01ec3f88309135626a44da85cf0f9617e431541bd895200c401b8121135626a44da808f0796173c3e585f927e5044e1758015022600c401b8121023e023c06d945b037a0f2c2e7860c837b2f5c5b782e5069e03e45d0411385d60054254807b2bae18f43f487eb011e4fdca2d811d01b202dc0898bd101720b845c9411386ae050434281c480f30bac00a84a907861d5c2a6823504760864b7482e900f200c403d811304fa575c5e08c0f037a349213ec2eb143a26944df81bd870a162a03cc2eb002a0f0c3a986ed0eae153431a946104760efcb748121023e023c2688079178228541ab81412e3501e611d801505d20bac2548235043201e450e8a17134a26fc2fc835702820e1476f84d91dc501e611d801505d20bac254821901b6516c03c827d03790ba63e58d6b02822f1a13ec5f90be209f20dec01505d6036ca2d84a910de171c0de827d81f634ba0dec01505d6036c3f98865095206f40a082f2837b0bac06d945b10de171c3fc880f0fea4f8c775826d04fa05e476f8ee3069e5acc9ba82e880ab022c32c96e90816127c20483c328c2133c11d8153048200bc3ab86350a9a1d4c37681bf002a12a435280c9046a0efc10c86450c860f9402a83ff18ba274c5f68c5f18ca2de417883850f9617e428680310242023ca7e81bd037206ac76e450d80f651643ef808f10e204742e380fb18c10ffe348804f08bd015605a8015048208ec322864307fe3a8402a869103923b947998ebf1dfa06dc37f43ff80620ffc348845e87ff2de40198a8087cb005411d824102a600bc064842d07ca01547508037006a296a1f2c015095208ec1df821907ca048404784d107fe275c5be82f1006e51621ffc4a90796173c78e8e9d1ada3c549f980370a262dfa1f2c015095208d411d83c3077e08641dc803100f61fa43f5884b28b6210c1f2849702390f9601881ab09a20ffc1e586f107ca3c7478a851516fd0ffe63889d705e2036405b80b901f21a1c61a43e5879614343e441bf8d4a08ec12080c9046a0efc32181bf05e2005c1f2826f126224ac48f892d0f9617e41c283ff011e024c46d8761006206ac027892709420f2c1cd850d9dbe06dc77b43ff8f96036c01387f3124e4f9c1c043e59222241c4828913123a025485487cb0bf20e143f993e7004e24341c0c69107fe1eb2013c4a10b9e009a172c7cb070a5172137c2f106ae050413689232e36023c04888e5023a06ac76e819701f224ea136c0951a6242a20dfc241046a08ec1df8219119622fc45d88bd05d60d5c35286d311aa1eb42fc83850eb61402064c13d027622fc45d81411bd9022e20484cf0cb2127c20596e907ca09b41e1824128c21d5c31a808b027a04ec45c408b848208d411d83c3077e08641dc8525011606fc0648ae7132a2c2417288fc837f0ee410c83bf078608ec11a8241011614940df899516722c2447e86912a96575a0dfc241046a08ec1e183bf04320ee4064c6d302a61eb435286a70cb619743ad826f037e2bb45828b0d019223ca0dfc75b070209bc29281bf15d62b5c477838500261ee4b4c90a8870309bc4c88999130a22e4064c49b00b20e1406493770f7106fe1ab802f0a4a0bb404a83811692240c1eb80132bae3c8c0df8ee0870309bc3ad802f0a020e041c282d711322bd467d83d7092e3aea280c7cb0e81022e292899315ee2c1c5728b4b05da0d5c0458b370d221eb435286a70eb62d4413787cb1bfd022e47d801309522c1c1768ae5006e5164045807b011e29443f5811d28b6036405b80b9162a0b8607c868684db1964b74849f099e10241f285250816191436b86a70d221a4c35286a90cb6054c17086350c5e159c280826d166e2d444c98af7160e2cfc5728b4b09421f2c1c285f904360bb41eb835715a2227c1dd88b510b22c5441987b908da0bf43ad8415075e16e2136d6e9093e1404292840b04da2c0c579898f166a2b8459e8b3905da086c24d83570776227c2e98b13149a0bf41ba82b387220d2a136c4a10b9e09b42868b5915ce2be45848b410f960e142fd82b28a1b173c250850d07ae2b8c5a48af5160a0d5c10d82ed077514361e592b684df) (q (ReplayFast.packedGroup 6 0xd9c5e640fd8bda0dd424d85fb037a1ee42e785c70eb603f45e241138bda0dd45e08bc9174212842fd81bd0f7217243ad80fd17a503e633c807b0816127c04180170abe0bc409d80f902820d5c8c98ee502ae044c0df82e502fa516c04780da837f127c1108d3905fa51843a98d470f420f5c1a58387035233ac0cb919c82fb0d5c09d87cb070a0b94ac6945b27ee036c0e281c1012200c40cb8d9115422a541b482fd089903e600b855f05e204ec33c849f08165ba40be8c5d18ee319c25087cb070a17ec0df8223107e0d741a88a85188603e408e42238b8a17242eb8c73150a57c46c88c4300620d440cb93f8837f1f2c09d808f016a036c1ba85ed0fe63444a2d93e7076621bc3dc83510b921d6c62180fd18e505f600b855f05e204ec33c849f08165ba411187f30fea1fe4a2d8d6327ce212c42d86c3037e023c05a83750bda08ac1c282e506a2090462d8c3f093606f42fd85c70f7231843ad80fd81fa05f2120c7cb0942173c3e481bd10de00c462085f506ce31aa115cc6518de0f2c2e786f109e20f5c37694db18f906fe1158c650f9200e40df422b85ca0d741a881bf0f92316c5408c3f093606f42f695f10b8e3182111c0170abe0bc409d849f08161ff406d80d9011e02dc0df822318de316c3e584a1073608ac2fc8c688447157c06c80b70276127c205822306ea08ac12081f718be02e461882fd0565090624d8c6518fa0f2c2fb83d71c5e0e6a115c5670a92151c3a885fd2ed107de24d81f68447126c5408a8d03ef1f2c2fd839a837f00c46c88a83151a2a041c287cb0b9e0f2c25085fb037a21bc438883f103e210c42681b90de2110423481f680f7102c24f8083002e157c178813b00f606fc5fc8bf117da2fbc3e584a10b9e17ec437839b28b600c401c80db14de08760478d90837f005c2af82f10276127c0a083571dca044c6078c1f182e12843e585fb037e036c047809114ee0dd42f681210062071440c93f7005a50242e4837f183657c460041bf8f960d5c0a087f51a22516c9fb858b10de07141bf85c90bae00c46008c1b06ce29da089c14102261bb43a885670006134482a407b8abe04ec03d4083802e157c09d8223043a01ee5b78b6b16da2d945b880c90942173c6b181bc80ab5ba402a8223043a266a02ac49f08165ba402a89c3136e272c4df899b1382155c17587cb09420f2c2e785fb075238dc1cd838306fe00e44dc89bb12ce0bf43204055893e102cb74805502f235cc0418141134a01ec4d4408393ae020c4e94179a38a3b941fa91d2810712841e591c51c6e01ec0a089df13aa1f2c2fd839b006200dc04688be80f7173c2508557133a26d44d382eb0f960e142fd827104e620fa02ac49f08165ba402a899d134a26a44da89a705d612842ab83cb0b9e1f2c1c285fb1c6e20fc1ac834f12ca0ec44d04055893e102cb74805513ae277c4e989d507961f2c25085fb00f638dc1cd407b8072222c4b44055add20bac1ab81412326055c0418055146227a450f87cb070a0bf400e8ad12812518442c93f700f628a2041c15702820d5c17596e9143a284c4f287cb070a0bf400e827d2812518442b93f7142e01ee17a81f3038101562ab96e909420f2c2e78de5237e379c02a89f1144e0bf41eb9461147101561c283bb107e17bc2fd8a2113ce159c22d404f899e196420580330dae1a4c0a98409093e1a4432e86a90d4a19e4353808b2dd2013c007807b05d6020c02a89bd1346281c5088a0514060d5c0a085cf0bf612640bc8ddd003a06fa0bcc3850f965ba4172883f101a15340bc936d037f055c4f14083844608745b4405582765ba4205849f001e01ec175805519fa2eb46808c0501920d5ca2d82e480ab04ecb74840b093e003c03d82eb00aa0324a2d8083180e340c5d7835705c9020e0648d630b9e156c09d8499010606f4606408381921fe4407855b02760bac04181bd177a050408981790dda055c3a982fd194106f63e585fb0c5501565d880550072222c55440838276358c04180c91a1a2ec41c28e228193156c85440838f9618948548d0c80f731444e88beb18b22ddc6278c4d0ab604ec178821d070a1f2c24c85fb0b9e21b4315883f1096358c1a6835d06a2036c53f8c3d011e17b43b095f10062315403cc4170885013e33c804f18a227445f58c59189e31342ad813b0f9612642fd85cf10da18ac42587f100f22494a22803100f501e610e80111cbd013e33c804f0192020c111807881072ec44858bbd16d22ebc5d6855b012a004402c84990bf6173c041407986ae05048e28ee502760bac12c801100f2156c4a38921128224fc27387cb070a12642fd883e819319e4a2280310192088c02a40c982762ec45de8baf175a156c3e584990bf6173c436884b00f70f44222405585d60d5c0a081c51032205440b884f278a01546868d031a02025424c85cf04fe1944222405582761f2c41d838518123014603855b0b9e12642fd8874809f0bac4de89a314222814501821d070a0d5c0a087cb009e230ca228031038a4fdc6f69408809f126410e82eb027a016401b974f0b1500ce0458409099e196424f840b2dd2191432183b904320efc1e1823b046a0904a3087570ea6054c01786350a9a1bb406486a500aa00cc03d82eb037a26f44d18a071412230c508838506ae05042fc87cb05ca2b449e2827f011e) (ReplayFast.packedGroup 6 0x42cc0248097012626dc1c289de809308741bf838514e100ce183801f004a08fc36b84d70e1e1b643ab862f0c6a5184b7486dd2db600cc02494bf009e0dc408f800903aa0362027c025047e1b5c00f84d70e1e1b64183946100665ba434a804f056503660c9800103c1013e26b80b50cf2076c0c9804f28d6423203dd76703b64cfa024c0a1047e1b5c34a86650cf201242dc84270d5e1aac0d7839103be539c0c98db3000642cc027c4d70106003c00e804f012e024c0e089d8809f135c041821d044217e407e9397115e516c0cc84a1150202544b8404987220d2c1b8810080670c1c00f8025047e1b5c26b870f0db21d5ca3096e90dba1914b6d95170c5e18d411f86d70d2a135c3328679006616f42dc80ed082a537421386af01f602d402490b30106013c09c80f901b2024c03d40d98272173c25280350886214440481090216025c0be407b8272173c46a82411195013e10f813d027622da024c23f0dae06fc04440338cf2036c007827100f600cc024804f04560362024c04904da17d42ce88a9272d012606c808b18fa012462c40d994722844024c4c307964b4a019c27100f600cc0248a3d190207dc68a404984da167444d88a127ce516c9cb80c904dd00ce138804f1ab5007e11f86d70d2a199433c8307004a50e43a987592b1e1c4c32c938d0c6a18bc2b395590dc21b8c39187270066036c007801f06e20d2c1bc804901b209c62e385d10b9e34b206cc07b01b2013c136859d113622849f3945b0f6a4e5c064875d04df17e4519426d84da27644ed89d1098621dc0e0426d827609b430a84a1272e314c6178c55115e130c05c954284db1f2c07e94190bea31e2027c22f272e22bca2d826d0276032402784a118ad09b651b80791476283c261887701f908be2fa85f91aa1036606c8d5b148a08ae6438d1b1aae04ec3db40d98f9a03644ef8c8118fa316461d813b094202e4ac440d98b3a1bdc450945b019228e451e8a1109860f2c968407b80f6319450e808b1a6901ee03d8c631a52286c6558343019101ee03d8c611432022e064963b0b3901ee2fa875d272e22b445786ef28b61e442ce83a318be274c61880b901b101261b8834b06f219e40248d211a4a348c62e85cb0bea1d749cb835b11521e42024c37106960de40078679011608ac03d804900ab01540058120845708ac6a28d431a8e28a43e685f502765062115c22b1a96353c5188cb718ee17c43e6813b05c602e4abf422b8bf203f49cb813b074e22b45158a2f0dde1d743c8408b8b9217546a4401f847e1b5c34a86350c5e00cc33c9613003e022c111c38b2901070e55a8ac31592070c554419992de032453f408b816a022c6d2821d04420ad41178a81094229fa045c19912ea2ad45618ac9155204ec0e1401f816a08fc36b86350c5e00cc00f83792902022c0ccc19906f60dfc65b419999d60e0c646408b86f25204a73818b020205b40f6834b03a606c403b83130331007e11f86d70c6a18bc01980db003e022a0e0c9d313a2070c4ef41bf8012077cafa818a81171a54b09823f01b6003c317808b037e0702045c695047e036c007862f0cf2022c0dfc0ed000a062ca54813081b706440c995f529cd022e115808b06b2025c111810d0bf2500a045c1bf0116036c4e941bf827206fc07e8c81190e24c42f887cd06c21572019c23f0dae1a5433285b9084e1abc0b6814d0065088e0898359012e088c52242418f9617e407e9575094206fc089894481f303e404541bf894206fa115c22b18f630dc4ec836105ce5382115c11306b2025c51b822385da0bba10fc21d043e08865438ab7159625dc0fb8aaa843f17e407e9397115a1bbc10f808b0b3a2a0210fc4a1094a237a10ecabd13022ac45468ad503ef0f2c7e141c1810607040fb8ab515862b2403d80fc83ef020c0fb8d4518e228a41b0821c83ef07041ce835903ee0876176809105dd07de51888c9140e12a407e41c1827a04e4472417d9516315c0be8c7a837f316449284a501f905f61e584a1088203f442889df1876358c1d2411d98fa311454389d918a61d7c049860e82271bdc04b87dc81fb17e402740f986c2036c50e8a1713ca26fc46289d3043e227a06dc36101261f7408686f71006317c13c8c308117318c50d8d29157632ac05c85588107020c04585d10ba62aea045c083156a176469140838b9e17542eb8ac680f71284252894280f3286c2508a0e80ab062caa081e0809f1f2ca0c4033847e062a012c0250c86191432c840b093e133c04580330dae1a9c33c86910d261a94354865b0cba054c027805502760bc42af801700f603e403c8b7917122df45bd84a10b9e07dc0de80311ac61ff406d821d14b501e6205849f0106005c2af82f1027619e407e81130f960e140be8bc1179212842fd811d107e21c41ac834f109a299c5d085ed1b2257c4018807917a504762e485d717a6299c07d811c82fb1f2c2af813b019234446b183b306b20d3c0be8bbf14c62e7424d81bd0bda57c42e38bc482fb02541e585cf0c1a09cc8274113978e2f5c1e58095210d03f62af813b093e102cb74808f016a036c3f987f50ff2516c6b193e71096216c36180fd178e2f3c5eb83cb0b9e1bc427883d70dda536c5ee40fd870a0b941a7811301fa2e745cf84a10b9e06f207ec7cb0cf203f45df84a10b9e1f2443780310bea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x321c52280b900c9013e2f884c30b8e1f34ab388a1114a1bbc42e84eb00f2020c04488750ac2393c1eb8a26809b199434e81550a9a18bc33c87db02da012c02685c7098617c402780550f9a559c45088a510ba13ac03c8083011239c443a408987e24bd2041cc590116284203cc75d264501562618055190e01e432080b5284a429a03ccbf7170e06a40418c4880ab0154b9e84c30b8e02dc0328a45139201e432081a913fe020e0cb876324cd01e626180b512fe025c8534065812a0bb4277958301ad015626185c713662fa45dd813b012a0bb43e58bb709de12a442f891b1ac6035c05b839100ca04da027c34d06960e1c027805506ae0d3c5d44055809e2e1c1a88c48809f0d7c1ad835516e90136026804f06be0d6c5c0404f97c20d5c63f404d809a508c6138a3b1ab62f8463f8385043604ec17687cb28ba4f140a3827e809b153433c87cd0ba21e4c44d86ef27ce206c0268c5513b62fd46408b8102760e1410d85f910da07e42548057125e18442278088809b022c4e38a3d135a0e1410d85f90f7207d43af819513fa0d2432080ed022625e200ec23f0c5e1b5cb6d870f0c8a00ccada86dd0cca1a743768679009a05843ed804b009e015400e8bd3145635246398d4b183604ec3e682ed0bf20e1410d8ad10a02229c72d80670c822b1202ac05517aa0d5c63a405586be0d6c5be401d80aa04ec00e405594620154517401d847e1b5c38786df0dda19e403c8bd71a9e31dc60f87cd2ace0bb410d88a7003a2b4203cc5f1047e1c3c36f87cb00aa2f5463a8c1d05da0e1410d83b3045a344467483870c820b6456380b728a101562f8823f0dae1c3c36f86ed0cf21d74ab3889b27ce1ee400ec37905b202dc00e404f9a8a2f446388d47145230646a1835f02760bb41c2821b0bea1d74280404b8c5e18d49c8401d847e0e441a5834d0dae1c3c32287db0cca1a74376854d0c5e18d433c801d032600240258457082a107c245813501da013c09e813b1191013e02780830bf201e404880551456341c00989548123342c517801312ad00761c88635003a02442458e068123003c2a6862f104618440008135082a390c076804f00f2020e6a78d4b12b21f342f885cb2ace1bbc686807b895221b203cc7cb0bf201ec02a8bd3145601e460d407b8f962f545178c1d00f30bb41c2821b28bd01562e5875d2c72559a027cc7518a231dc639892b095252d2026d4a902da084c01a404987ae126c2364035819604da019c6ad297e05b2013c3070065007e11f86d7060e009c00f854d0067514cab88756804f0c1c3eb95712b65007e11f86d70d2a19e41838025003e1bb401380330e1e5b6c32286d90dba1d5ca3086352dd2012402680b5010600d463a8c5d13ae31446388a850f9a0d843c9813b0942229443a85f90bee31dc3558c66806b08fc36b86950cf2013ca8b8035146228bc5038975145228544fc87cb0ebe17e42508028806b08fc36b8695010619e402a834f00f2348c6858d4f158e351425087cb0e3617e40488893196a00c401a807b12ae1f6c032808880f30d3c3c9889b11424f9ca2d93c500f2351c561875f012242d203cc07915920dfc3af85f90f7101e61a782ed012251443ee827b0a320c74856405581062a846758cd719ca33a466483590f9617e43c984a10dde1582027d5170d2a013c4ba83231451013e34a80830276013c04890b2809f2b240e1837f15410136183822280670c1c37e856d2ab21d5a013c01f0dda08fc36b86950cf20c1c01284d70e1e5b6c32286d90dbe1b74b74875728c218d431780330092009c0508569029a05b40c5404986e2013402a402789ae08fc05a80830092009c027807913ea286c08980ed01de16f450c4079804e135c05a8083009e01e404b835905da022c06c8cdd01b603b407785bd1a59036e67f82ef07ea0fac8494079942e022c694404f812e0d64027808b00f233bc68783cb09e2423c07c907280f3025c1ac813900f2334406d84ef215a41dc07cc85f063a202408640db89861464689855901da16f206cc09709e2421442f85191ac6514203cc4a101b1013e04b8139009e01e45078a3701b30f2c6d393f30a264212027c09702721f340898067044e03b445085bd10ba13c41e5843d14122edc50540278272135c041802713a627744e889d90f9a019c25083cb1142229443a885d0a2613aa013c4d70106024c01380db009e03643ee8c4501da03bc2de8c7881b7545c63240d9809e019c3ee88a101da21742de84f109de0f2c26195171a29013ea8b8c86804f024c09c84d701061f2c0278c6318ae31ec2fc8026809f1f2c3d8809309ae02d403387dd044e228437780ed10ba16f427884ef009e047421e85f90ac1013e63084c318bd012626b8083047e088402494bf043a1f2c2fc804f15022a2c53f896914fa12841aa97090ac1013e3e5804f027602540458abb004e2aba045c09505da16741ad808b1142003c9e28193027e09fa027c7cb09ae020c4b8896f12fe25b425083cb0b3a1d7c72493c680930884024871b2a2e0872024ca93152225ac54b81f714f500ce183801f004a08fc36b84d70e1e1b643ab862f0c6a5184b7486dd0c8a5b6c34a866500660de4a73834b2902062c1b88049295205b435784270b720404098404989ae08fc1bc834b06e202d436b862f0f8e520434a867900f6) (ReplayFast.packedGroup 6 0x534416b829c80235b6c36d87950e120c0c07780a10eae18bcb3b96e900220e34128833d02f500463ca86670d2e02d4b6d829100a61b6c32495150e120284b3b824502160c0c07780db0eae1534317863b0c6a5d8cb74836b0cf21bb43ad878502fa113cad885b703c24f3433f8219005e197432d807b0052009c008817900ce04147508017002a044a033cd7300ce044c4b9897712ea12a42fb80ff12fd019e32a8096802300444b788df155a2a9c5558aaf155229cc54d813b05e21f4425585f70ba20df4741401181261f34033801101ae230a049ca0f0126342a008c8a11146516c4428c2b141a342400887fc8053037401488f516622cac5978b270bb20472014c0b9023e12a43e680670052228c4428c2b16aa17dc5a240b991fa23e4064890080f700bc07e807b027223d426e80b880f7009c086809302265bf403d410d84b23b4c32a8ed081fb00bc06e810d027a1e3407e8355154104f64bf813d155d043644d88a3105a22140868c2b1106237a086c97b021a04f626e809681bb293c52588d714a2294c52b85f7093604f406e417da8fa16eca1a839303be115a09cc11f0fba0d84033889b114620b444281391856024c4cb413996422bdc1be8320823f2d3c5ab8b4716ba174c08e40b991ae22e447d8901012602e206bc09312a6253c4ab89430bee035a086cccf18160434556407b80f6094c00a8a0f1412283450285d1023b17dc4554113919622dc46388c30192234a03dc113146a28fc4bd8a2d144628343e685d10fde17dc377807a822712ac365887f111220b4423840313e626f44b7810d86fa0d4c1904049adb602d41b586db0f2a1c24181804901f1042e07786db0d6a0a6a077c6db2db61e543848303016a199c34b80a12cee1d5c31a862f0efe1df4bb1810d01de5ba408583b903ae072c11b8239068200bc148800c82171b6cb6d87950e120c0c05a86670d2e0284b3b87570c6a18bc3bf877d021a03bc1b5834b066a042a086c77d0f2a199c36d877f2db602d438483030b6e0cdc0ec80f8821705440f040ef889e13442dd40a18f2a199c34b96db016a0dac36d870906061d3c07780a106961f043bf9553062d03be223844b079216b43df877c804f3afc013905281431b6c3ca87090cce03bc050877e81ff153c06e40ef8db61e5438486670d2e4e0c394872d0efa03fc07741098b8e2eda07ec5d10f1503763e685d101b903be05a81cb03b20ee436d87950e12199c1a0947d271a03bc394877c81f318d431d845681df17742dd863108ad037643686ef0f1501ee09e855100f5036e1cb804281b3199c3ca86db04760cdc1a587c50efd02e62e884f11bb21e2a05ac6670db6192433387950db602d405c877e816b0e2cb6d83630db61e5438486670d320c0c05a40d7893600a2064c5f709361f3401440b98cce1e543528698816b1b4c1a540a18e52192204bc0171e2d022e166853d01150246baa82cb0cc21d2a045d77f0dd651f4382937e811323449cf947281070ce49c78459035901f616882c1069501e6142828b069501ce2da934119f60cf4336870680cb0a44916807509f6150c05a80070e5617849a940558dc61352027c20f0356582c035404d80fa5922025c66302d101260038009053100d62d987d3084a191c240847509a6135425f85630bce0f22019c1ad0f0217a46ae402dac1e01aa015c6e32ab1009e0b9905c803f007c81e90ff09c6446200fc02d206e13a487c401d847e1b5c013862f0ace15d400e802b003e05841098215006900b627284e1206500ae11f80dc803f0c1c3a9823f0cb2007c0b680dc803f1c9caac401d847e1b5c01385710aea15b42b3854d0c5e007c3328679060e0094376874f0e1e5b6c06e869d0c8a1b74019801d0056012402789d9141228dc2ce85d1113622949f3802d0d5e012c4e2804d146500b63e586c514420854016813d26d2232a027c23f0cf21bb402486650d3a15343178635009e2f6c63d8d0f06ae025402a86c51a76058465d80650b8e174c6a88acb01f616f2032c383093617ec176813b0f9600b40de9419104a358c13d82ad01ad0156176809506ae04ec3e5854d0d5e012c6118d51045e0e1410d85c715a20ecc41f885f1a2213c41fd80c8809f04ec3e5854d047e17440458b7f18a60d7c044889b114a4f9c0168c690d5e012c5f98c79009b0e142fa875d0f7101266ab8c7d011628e2015c025060e007c11f86d7004e159c2b685750ae21d3c06e801d0c5e5b6c3878645006656d40aa86dd0dbe1bb42a686350cf201343578161042608541a5834d009e019402a80730056346c6ad8c871a8216e404a85f7082a01242b9402b82761f342e880890116020c4528c6f0bee00aa039cc3b0116331a02ac34b069a17e402a8079012230e40398caf197e025417685b901ae1054024c7f327160122048c7cb02761744044808b114a00b46194079993e022c61740558e360e0c17380b900aa1f8c15b406580ca01e44f18a0f00aa22a404440798bf201e444d808913de28ec02a85b91162105442a8049144902262e8879280f317e49f3938b00aa279c4f683d7093616e420a846c80cb28f45228083144e16e42e887930bee0f5c24d841511364e2c23640558e3609da027c34b069a171c261804f00aa1f2c0328a0f13de289438d83d725f50196039806518ae148c6364055998e)) (q (ReplayFast.packedGroup 6 0x94c32a941125b5162e327932e8aeb194c96845738ca649aa2b7c65324c915ae329924e894f05ccb0e83f5094d0b8e28f82e288fb196423e456982de056a2b2c6550ac3193c96b455f8caa492a2aec6531f71156e80286512001156624185248aab5b3492545538c9e409a2a7cdb502861dba2a6c22d0311149e32a864f2571120632a92cc87c719142d885270ce610aca9083e30902599a293c5292c5d149632a92b68a4719547d745218caa194c95d4513841e52ca286c2bb04b514068ad8663227913ee27d801089f337a42a182b309f20da4a67440985161024ad744f99bd2150c03a879f0c6d13c616181df2e3e5922277c5090542368a275c6e70761139e32a91608853107421484c889b31ba49db44cfac0a1a6a265c31b097b50046b2819e89570f746ea841c894b12946cc44a98ce250c4b0482091c0a09c435e44a58cd6081ca6c949b2859127e3d083468913168427c447d8f7a19b40ae815b054207b49d096470d8911e61fa94a088eb14f49d0444d889a23aa239c145049511c636f93dc88db1b7c14d445b88d2587222cc53b07c91156b7e9160889f0984aea444d8dd20cec9cf825c87970f2c1f5444b89ae0042221d3450195110619494e72a7d0666372819888531184b00441f8a2a3fba205c0792459102602181ae8517170c197828a88071bac1478dfb2b5e06a41c380ef0ef21e84ad5834687ff367c1a543e58dba173442243cb87020fa21d9c6eb076314ec2e69346875357ac9a543a783a259821d2c28f0dbe37ec0d48139059205ec1b4825c86271b8c18943a38b425e6a1cfc6590f7a51bc2b6836c873b10a4a909680873710746b084c88733132cb0343978636093206bc5fd01ad0e4e32892ae871b4a54b45925e87133a8c78c84371e4d0e16a8b86bc870744043289128870314a423e437f86320c6c8bf437d8caa49f21bdc65523790de637184d328e201521bac65d06450dc61b8837524ea45321bac31b0632460a1b8d241255a0c7c8aa436f880a0f221b6c7392cb21d0a1a6c34d090a132c21243678dc6149c2d384d286c30e3c0c441e188ee07821aec3692b4d0d6e2509544843b11e410e4359884e190c1f440358b661f4c21293490069062e375818a86af15ac2b2947c86ab19bc213842908ee07021a6c34d29c9040e08181008687191436683430e110d4e11e84b9008e579a1a8c62702650d3e3758520869b190cb9d434386de1eb21a0c1c1079239bc21243018dd60c042904337879257442934035890a00d219ac02d012e0fa2180c22b064a0cbca4094b0811b00b404683b90265039eaf1830101cd0c8e36e829a864353942ee941a862b199434d94e7071e0e4c0c442f9863e0be20c5c66309a2062c26a43138cc2557c29c818b09a10c262d99760860f194491843038c9a43c216bcf1705ae484a17cc5930ed10bd6186825f05cd0bce326933a85e3193499242ef8ca244c2176c1bb2c4907062d381c085d7388496742e98896111c1e440d381a61aea173d62b05ce0c7c18d914e85cf4f6c8a442e59ca64b8a069c0d30f8e1afc1dc8e4085c70ac406042e18c9a192c32791c885bf11c416f92cf09ca4b7a16fc4e32c2d0b5e0b991c485a3195496a42c18cb2545a15bc17f03020d2a15ac66b2cf90ace148922c853b193c98e412da9ba55742ee8123025a16f2105c2ab2d19069637594a3034a097a021c1fd0416010caa981ac85334e14b2b4297895a115a145c325051315bc1a5427d8a12527213dc4f7079109e6374866d0f09028e2f5836f014502b619e8cfb2cca16dc056810084ef4d3c31c8cc484e7522c19784a284e31cdc30583ec81630a24a9c40a5af220294ad78101016252b2137c46926f509b632a8fb484a71454ae142418ca23f5a117c57926c5064e0c9825a845b1deca62922b0e2108ae17c82ff2efd089e25c808683bf0ee40ef4223889e5372086c10d04b5088621d81052c95087ea90842908960f2210ec4890791086632690d0840719448f641f9a39619348fd41f7a392192c8e341f5887606ec6a641d983b203920f0c4870791077e11e964883b30c14a7841d58b22164c94b41cb887656fa0e4d66b2801070e06a81ac8383167c1e441bf89ae004403b41bd8cb64e0a0d4c70b0e1e15b49b6419985be0b2c0c9c73504bd03167b980c51f360c747d2418b8bb653a49f5417daf2e0042049c6ed0125013e338804e82f70be430e4179839a154a09ec6672e5904ee32e871682730edc30b41198dd2046208fc3312f050476194847282271974101410d85fe4f22085c66b299103fe192978081fb124473340ef86d20db206ec65d2785036e33881c881b30c6412440c981920f6a06bc5670791032605f801702b902e621d8050816b0c640cf40a189621b1204bc565097a0f22049c22509ca13a493f40538be6014a03dd1c50c9a47ca033c48b2c61009e2fb802680a70c542e48dca80931954969402984ce092a013c55107ae126c00ad6ab1079004636d86670022555436d87950cce5b6c05a836b0e120c0c008823b069600541cb83890efd005605a96db06d61b6c3ca87090606004411d834b0cce1f143bf833301b21f6c32c87570c6a1df4b3b83350c5e26bc1b5829709a207849be85ba80231e5433386972db61b6c384830301421d5cb7496770c5e03bc0858011009258c49d98399073e) (q (ReplayFast.packedGroup 6 0x2a405782db0ea20f24080830b024e0c34196834b010236bc035459ba22e166c2e6452f808e1226bca845486fb0004790410f86fa011c17b80250912115408786e70b6a4d1c292410fa5ea429c1338e452642193c08744899bb657b413390930a7e42ca1bec04706fa122422a85a11cf614241338e450bc24414707912089130c640ce95ed04ce0504a32903886fb011c17b91170912429a024cd8b1b1a5022023c5bd009217cc01280a30ab211541be8655258614bc0aa8fb500020b5c32784ab02b64b5c23081ed0ca601ac96c8045008e4f52297c52f04ea1672297c1b5210e19b432792d70ca606749a692d9061a10b400895af0e0e158427985a886fb11342af404986fa0124297461dadea14d4016437d85ee0df22f9c2f7090115869c187950da21d32298d41124d90bde17b85310caa00942b084d70fb21154a6b85ed824643ea2b0c6530ac2004496c45318caa17b42f98155256e14c4001861c8a6300942f686550a6217ca30ec2d70c9e057496b865305564b644c592da8a6314c425345ed8c3a17cc32a924b1f6a0554000800705ae421c13385ec8c3b0bdc2f9855f0caa06d46a9819d089607b4186829f25b517ce2de85f30092145c17b964f08aa50d430dc2a1018117fe32a90fa8a63083c52c849101fa14c403580212de917ce32a85592586009487d85f31b8a194c96b92d9002217ee26b84c68beb135c2728011258d17ce2c8812308a90896112809309c64a6a0a3c173028d065ea3281451cc5051e40e814702b90526a088ec0828f05240a38247033905260cb81488bdb05240ad8197832e09322f1c5e309fd17460da824b1aa6055c0a4459b82e651922b5c5150a2e44022a9c03f1e31129e87d8489210d09b63278f3c821f17e498e40258b9e043c012865500023c5c0b9876e821f0094087826c804b009422a865524960cfc25a8653259a4b642b0847daa3e257c00842f78ab2183a14fc66d0cb21ef467b936e84f3193480040a38b6a01cc67d9435067a501c13c82f7053e1e6c0514475a8223cda239d0e50cea185ca08912086fb4bd46dd9298859b401c326900a804b00942e7429d9fe619347fb42758a8601d415982910e29052e2bc8ba6814f194c32a92c6804b0a74012855904ea052c24a847d02e605741509465014e129c87b84752591052e13a829d004a1b9c0a58db702e6029c239414b90723c8439d814b014e1dd477f427584ea0a74012855906fa11f40b984a70ede057415082cd092a49f2166c2cd0d6615aa23ec4951e490b360b985fa84eb0b34012827508f914e684b90992ae2425223ec2cd004a12541bec02506fa11f4297c7ed251d11f60b986e71b7609dc0ae85ed24ad0df614e802506fa1fb4782437d853a36ec79042cd853a00942ac852f06fa0b34792817308f90df62ac829d1e4a05cc3b7815d054217d41be452f8a5e0b343ba92ec8a5f4a4c6dd92ec853b000c14e40a18cda1ef432c80a1062d13ae32990fe88e75044980444b855611cc053429d88960a740128275892a09d2244c2671cc509d637382750912504498091210cb6178428485de891309d4a088489260109d612282ab0c9e092c1338275212606f4857444b8ab20a740019411059b427c2cd9314853b00942ac829d059a12541be42cd859a0a7401285590896125623484aa8897153c92e429d853a16f4166c08900490a7614e80250dce0b34047844b1b76122491f90ef2e464a92244c65b09d5112eaaf85390a5e394426842cd9b76000c83c429d804a1b9c947827724ad05f6373848882e3194c88940499b761492012c171204601242e8855902e24c3423483d519b6018428492630cea19643de93a128de0a840af81ed062e1b142588025092a17fc3d7404982e2012414e817d059a1b6c155844a82fb05c42ac80ed059a4de4155830d02fa112e6e3931e859b05c494c81710dd209dc226926282e305c42ac901f0896154a0b8c5d10ab20b34b98855902e22c643708659276d05c63ad837d0be639840b845f38caa4b220b8c51526ea16240b842cd81da1ba4166833b0ca6193cb98931302fa4c42166c6e904ee497466d826f0a12145c93690e5059a4e822e8c5d10be6408a2e8c5f30ba20a72305c653261d17462f985d125ea182c30d8719061a4a649b381bd263d186e8c081f3016a4a62305c5d10be6574c8c086e904ed14167fa85052055112e32987d9089640a22f9c5cf0be6149c30d844d0c9e27dc305461b9b76193c3ce81f3016a4a8230bc2ab2cba4de230ac6530caa4b62308c98b2629183e32a92c28c1b1954923460ba5424cb4ae49411265d17ee70c88ea8bf31b846e145f591d649722e8c5590caa17d42e885f90c9e3eda2fcc5f903964b5a2fcc64f258917d632a92cd0be719542ac92c30b3a17be00884d70fb105c615580a726f239143908171106117b615088ea89c3138c27090a28bd70ceca3445e1855203022acd4330ab11776a1991748bb3145c060406183e60182027c48b009e53722ebc4612c3917566e691d48ba71924bac91d28ab315648f485d50ab219cc12985d28bab1564bad45d3a82247da2e8c64f259d173e32a90128b9b000c79745cb8caa171e32792828b8b504484642c78dd20b1a2bac6550ae916f632a92808b431954843459d8ca64b622cdc2671c89165ea0890b28ab350cc24085590ce6) (ReplayFast.packedGroup 6 0x196c0ac80b104521b7414d8459071e1734880973721c1173632691272e6e439a2ded0890c96422a085c1d10012041c085447b80165aba114c0b109d605642de85cd0cca196c345935108c2107420c8579085a08a4a74847b0bca179ca5b867f24a25a8c974468b8cca44841559737074e43822e6c0b109d605642de865b0b9a0ec49a8864708c210742bc822929d211ec2f3867f0d0b4b9432592e08cff4de4b9b830d0c2e04048d345cda1fe192c87e45bd8b7a1994328933305565cdc1d3926a8b7b196c32691250ca24cec1d893392d46191c30b9270864719ac1d341598eea02c4275832302b216f49439723246d16f605884eb064605642de928703a22d840f694b28b7b13ac058832302b2196c33888ed07274a8432592a282b30aa433f8e6304c20e4c0ac925087275c8c92543238cb60c8c371829b2cc6196c27583230dc60a6c058864d1c660aa4731826102b249a2191c0b10cb6173434283230726196c36e85bc86475c8c32685f306464902342c5cd0cb619c447685f28b9b02c432d867f0b9a0a6c32686852d1649ca342c65b05365c8c93445cd81620aa427586dd0b9a3314328927682b307cc0ac8db48b9b191c154972316c207b41f28461083210dc2e6467f8ce20b82275c4eb0cfe196c27cc46d0c350bee27c82b30d66019419882fb05b919fe27586eb1b1209c2275c4eb0cbe0ecc36e829b0c3737142b291f289d703d432d84ea8b4719542cbc44b25b513ae1d986dd053601ec1d986dd053602c4327844b265d0ece30a83808627433c32a84ea86070c0c87542e1ad665594a15427185c2186a058c2710dd6168c33183130316064c29482c326da02c42cb88ed051e1cf400295af0e160e943bb844106b9044e089864d1fda368c75840b18cfe001413886eb0b4619fc0058663032602c49db82a1031614241d9868508e519fe05882710b461bac9df82710b46371433f45978b4609c433183b305ee168c331859704e102c613885a30dd6198c0c982a1031614241d980b10016001423986512d5e3cd46d1911e83f707ec1a58287064a56ba1ffcd8707fd1a1613885a30c9a19fe33183b30b2e4472320c2b90586361ca76863daa3a0d2a31cc671010518de14795aa8c57002c82e462999f210ec72c80591bf11886729932d0ca24b5a2dec5bd0c9a4a1a138c5a30c4209c2313d2a10c9a4a02312c5cf1ff918863318dd68c374cb432991f284e3168c18982708c031184a7a44a98c9a409a138c27109524a022fed1cd0996466a254c2710b46524496e86630996492a138c5a3016209c432684a906ea4a82254c64d06ea198c99884cb095249a2138c2710be7194495142718cc6194499a84cb24d600247eb84370832118413845cd80123e8a2dec29b255516a626b8e788b47484c18386dd0c9a362491745a180123e522cdc4372d0d165e0c587550a12186a254c6630951014e24c805283bf08c40ef44a58cd61292204c66b0811069633181a4843f19a410f45318bfa5012297c66b2ac50e662ed83988a4319dc24744fb8cce5caa0ccc66103311006330961a87d31b949f24025827e00921f2c65b080100ce33a8032804319c401042f7ae6643ea058c65b01620fa429d83e5097e524417b44bf82fa464a1f4c65b07d202c425f84fb06ea1e7418984a884e3196cb048271292d13ee18980f52922468c872926d2b9a49aa25fc65b0162481c8c986710ca623b491844bb8c9e4b8a257d24f0c9649321f4c3e905b50e3e32d93a88107078c041838f271d0fa633187552912062a1cfc57323450bde2af91a2831b193c90a40b1831a0b6c331879703161d5428482a10162030486740b18162115432a817381664b72089cff31fce368c75540b1831614a40b980b108f6043c1c040b18cc61e5c867875505860ae4150818b0a121bac1f4811305ee0d2c77280b11b46414a0b9c39f0316198c29a85290f2e05cc23d439f8626198c3aa8271031614a41f482f7082612ec1cf4475a2463ce46d190b488e743ec202cf171b46421a1cfc66326e6159217bc663031614d42948797080a0f240b9c5a302e65e420c6c18d05b614ec33183e505ee0e06b6591c48617473432691fc85ef14ec33183e50c290b6e8c9829f8caa484a0c6c0f5031a464c33184cb23f109a63269194831b03d40c686630996092632a92dc831b03d486d923506365004156819d26ce48cc0db92312ae248ba0bec6550ca6485a0b9c5e7097d043e2d1979a81eb16f48da40b3863e3702040c0f503390116ab891c68043196c24880fd041e38a403581ab097600840229528808f0d2c10286d3062d00960408047004a043c05985f3008e0204134817d0cea185c0b9847301521b9c29e945500ea0e7a0b9c0b30be60204023826902fa000c33a861728ca05cc23a417da4d613ec093d2690c9a492a059c081008e0094059810f9c8a14c4a839526819314f4a2a80cb09ae5882059c26720d619d430b85968153195496d40818ab2183c023802501025e5422a80a90be639ec25780030a12048c2ff82a92b96032479a40a9808e0204bca845505ee009409183d5089602a473d93410ac604a4a0885488153445c8539321055250ac13381ed04920c3414f4081804a14bc091810f0a5e0094023824505ee05542cd86e70b6a39ec9a0817d095e000c2b1818d0a42180429a83810166)))) (q (q (ReplayFast.packedGroup 6 0x23632a91e4806b0b341818407006a025c0d28155089a062c1f196f3034a025c01a844d053216fc203800b02aa0f8c2848005056100d60c58407011a002c01a82cd2d820b340c596f3012e1bac20385df00160b341ac82b1834a0ac40c586512d5e368c79a42cd812e101c6dd82cc811b177c0d281550316025c203800905c2002c2f0808d06825b040aa82e106690d66284818f2bba15e420242e1812e34cc17043358012090421b865122f65a1c99a41a5812e101c1ac82990b7e069422683e306dd069629a80b1012e1bac0d28335228100d601a80b086b3101c058845f012e1bac19a836f0162025c203845f0dd60cd41478dfb2b5e54e41c3830d02f654fc0d8819d240d0d0629a85290dd602c4242834107be00b425c835888bf025c203845f0d5a0b841b7445f8162025c20385e7069b34cc1b74035890a544c29a8529012e1bac0588485006a0d042d995e92f21062e0c5848325850236058818f28fa0ea42cf834d2bd2023422f42e18dd60a3c1708dfb2b5e06a41c3849e831743ec04b840700161bac0c58509031e15e420e84ef08c257741ab83e689df063c14794672b5d0f8e375828f2b560b820c5c4070bbe002c1f1818a880b0d5c9ab83e687c70ac4202418b880e025c0c583e3034a07ee19482c303f50f8e04b818b089a0f8a0c5c0b1012e101c375818b1b760cd41f1c407012e0b341b743358cc60ca40c98d8129da0b0c31e418b8bbe025c20386eb07aa002c19a913d20861404769818b21790cd620380970bbe17a41f183348317062c2778192866b002419a910321c243f47b1861d863e290219ac0b10012577c19a45e98162025c00485e721b244f419acef11f1e1bac0059057019e041404d809909ae0984a3e825b0a120a8419a45e79b3e0ca49e9834b0cc636022efc005080d16fe22686eb031e51f42ef85db0c86020c9c285be8ae30a1412d43df87be15c214cc6eb0cee0d3c04182988bc336ec04b4571816214a430e44078c36025c1f1c6eb1b110236334808c879719547c743219c563eda04bc0b10042025a01ac0350641023605884850c7e02321c1c64d1de9025e04b85cd012e196c36e829b0c4d025e20387ed012e0f8c2b883cb070515c61f180b114b214242f0430386064b6a1f1c0970d5a0dba04bc7ed080e02c452c85350cb603f424886ad0dba0a6c1f18571021e025c03581ed285618da2b8c6ad080e1fb436e865b05360f8c31b96e50cfd0f8e86d83e32465101e2aa865b0dba0a6c09343cbadce448a057ce7b0b6a4d0408080af0bce57ea1b7c30724250236213941b26fa111c2d381c1011a14a4b6e4035821e1b7405883090b6600d41b783cb27725da21f1c2ad280248d219acef11b46415a190c3350c8602c4242941b0642109c1f185a7005a12e40e0852909e60f9c2038571011a4df41a143358dba02c4242973b0a6a0cd42cf84f7084a17a4b3d46adabbe02c2354c4cb266d0dbe1b785de8d4f19a481246a1ada64b6a1b7c5350a5202c41b783ca8cff45e48b04637ad5a43ea275c31f076316549b143a7ae964b6a1c6d43f24a10d8632897068163120c058422985de08a2058c0b109d5044e962864b258d02c605883610226197c37183b1221d044e08980b126290d8608980b1262a02c41b086e30cbe4f74347436181621a84089867f06c21bac3ba83a725910d8605886a102261dd41c64113816219fc08986eb06c21a9cb6086370d1d1a9e05886a102261bac33f8361074f5b0414786b124b9044e0589293022602c4350867f05560e9a089c0b10d42044c949925d2d464c5a1d3c3230d1d044e35080b1074e044c044910f2e4649721d3c0b125260e9c35080b10d521a9c33a86168d53376c8b98e7b0a76443a353c0b124b90e9e05892930d420ac433f80b12d16497433a83a70d1d072618d819f03da07221ffc32907fd1a8605892250d4202c4351c3750d1d1a860588697ad824b0a347d6d125851a2e2d9848e8cff02c433f848323bd19fe05884831632029c36e8d8889d702c480f445984ce52521b0c0b125850bee375825f20b61cdc1b0427584ea0bea1d4c18f075251f21c7c68f1e32192c78d415986ea01ea089c53b1cf64eba058c1590162362436e855a8163196c05881590226116414e411382b21a32058c7ed0eea056408980b109d60e3c0aa80b70ab637ec14795af061a0e1c16e822b2a7e06c40e8819d2005156eb199012871f02c40ac815509d6044c05b868d05c31bac6fd828f2b5e0e1c16e83bd07425d02166c65b0dd60a6c1c741138fda044c32d829b0dba02c40ac866505c219fcb59855b063640b2089c68b0cb602c40ac84eb022605641664113816e0aa400580050bbe1424089468d9ca6409a345c6dd0c8e056427580b105c21a2c95490068d175acc731800b0ab60c6c7f8826b20610b86170867f8be6401a0acc7ed02b10eae33595008607194499941598eea056432d84eb0dd60a6c181838f9bf60a3c0d483ab2b5d0c0e0ac80b106060e3a257d11f0c9644721c7c6eb04ee196c375829b071e12ba181c15901621bac32682770cb61bac14d838f0ca249c2114ce5325ad05660ac865b04521b8c14d83b10606196c11486e30762056405893a70cfe440cb5190e08cff196c371829b07625ab2114c65b02b208a433f86dd05361164181467f845217362f992808453) (ReplayFast.packedGroup 6 0xc6c5b1445982aa14fc306440b82aa195429f92c28327195425d406d8e0a064a014d6270052013629291d28053102c036819908aa00a402691a120d2499c22c923c809b0d4c014840b00da198422a81990b820134a549525054211e4986872d099641da396c595063e0d2426587271f5243b400081d91cfe3c2223cd0ad253e099c06c402988160d4c036845500520b44a9284790a2e3084b27926085a346aca9295bb218500a6036819908160d4c330845505a252a4a9282a100521cb4b2787368e5b164ca81910e805300a4bca964f21e500a694b802921490b460cc866108aa44d4a9281d505a21ce21c2d64f1ebd0b46b2784cb218907568f38171ac9e435a036c06d24c60d4c205806d08aa0134986817105a200043938fce82e352a40b88595063e1974327841d0caa1184a7a92ce82e30a8439a911b05925e5494f404d86a6102c89b913520a247c410a94a9063e0a840ea838505920b0c0268170870b47c4a0091b283ab0e14a544171a6c63e12036c40b06a601b40b884550c1a55b4936417180da102c89791a90bc246aa036c35308161cb40ea82150cba52a422a82c9058601b402681712ada1cec393964f1ed11ceeb27912c82e3193c053846d262101b6a5482c91abe08540b8859102de33cc28b806c82e3197498b85932a0605c20eac45529520a840ea97952ada41f43ec84e3250d07569ae81d526ea4a52396c40b06a644d4a5482a10e5a0b24a81937521a91ce6a8190ca8e5b11549ae937523751ca68f385e123c9102e205855f0e5111e6329864f21d255c4873440b8e5252a42059525090211d615085d90bfd102e32e8475030a0854a5496290e521cac09194ed0586102c30a44759abe05bca5482a10cba1ca423a81992a4a1ce439682d1280241dc784847924fd1ce6a5482a10bb2197439bc737099643ba39bd041005243ca23ac72908ea120239ad32b215a37d47984475a952357c0b782a1042a1ca41a9860f0bb2048c23a858f00db1074264846107ae14540358ecf00da006223ac123225a145423a417182e211b432791108e5b446c26590ec8e531ca48f44385a0a20a8432e8ee3070a0b248668da30332147c9f84385899646ca11fc61b0702199438d823f07091ca61a987288e57197410a81231b351ca6394861b2ae20e02394d1f70a2a47e4a2791de8e4f06d43a44725883e4b5a391c2b929d91c86bab85fe8e3f118456985fe8e3753b420543538cba122c10a835329b91c6638c90f9106e4b4a38ccad326f644021a9c06b06a605a238bd4e70d351c46321864501051c3e33187078b7e47e21efc66307be56da0c9c663204a5cec323952f03251c160cc8663090a0f8a0f1c20703c6191c9c747038b224d8a380c03523a51bfe27187d88dfb19dc242941b0a621c7a37dd4792d26538a37bc58f2a191bc6b5191928d970edc36546ef8ada1ce20f1c2070106078cade97730c860b0c42095328daf20dc8fb46cf99b656b420e46cd8b660de2365c3c3057601e2361d70f21a91b061e791e48c5f19dc12943b9882a0bea019c0330db64572063d53b03d656c41dc834480eb18bc07540658d6601d40638064804714f416984010046123235ec6dd09e65712302c42d08c210922b1c5b309a613542b185490c0a1d1a011c02301951aeea3884d48d5b5c3cb994691ad9601e603c94f68d035d2c1e7c5151c160f3c26243c187820f621a8c60306a1197e2bc8054891b24d424640818b220204adf40558a7a0152319c6e3083a56b41ee448d8cc21b8c169853d0919087610e96948bcf06ec31944f5863a179a24bd7050a390a0e375832b09ea0a0c24b4289841a0a2231ec2e906a90bee8e991df01ea0bec44091f70bd3145433795c28bcf164c9b145e18b264dd22b8c6df04ed0af615e857085f703d433791e923261bac3458559227247142f08ffd2aba537424585790b3e169c03d96cb1102088c2ef8f87065613cc032947d20a614b4b3d93630d220c3417d45e1a38a19bc34591390dd601ecb65827723460d3c290854b061a15e47c3936320a603a603280750d66000c074422f869e1484186822e8bbf19a410e82e9084d16fe2c7839a8b2f42c485a8011215d14fe15885290cbe14ee1cd858f0caa140490945298caa4b6c22585288a6b1a043b345298caa484ca4882db0caa198c92584cb0a03159430a970b25b913be32a8f16894f43e4969853f202110a6b85932285c3163c94441a5800a03d400281a523be19540d292c28533338c8c941a5800a0a640d282e1085210dc32a805123f110a60d2800108510b8617081a5004a186c0de96ca893f00d47e7445f8852101c8fc44298caa3e1a203c58f2ea50a66002829903490fb630b91ee859b0f5432885d30dc25a220d2c00507da0b842038003034a471496e84a70b1e0b32203c2e10b2e47121f6c2e1000a00948e242e187da0b84b6c43eda4260b8617083ed000a101c32a800320a6138cb658429285247e2214c03f2e1647ca203c0050caa52448d144058b1e10a21f6c00507da471400085650c2a3ed4b8581b50c664b721f6d49124950f8e01a812307da0f7e094978a86b3138c28e4341804a47a219ac2b50c350b8600282b0859b4d5ca1e42b1834a0a6601a96b4834b00d4966418b8ca219548f140b186364d9201ac035016214ec52c40979c4a5b5201ac7750069)) (q (ReplayFast.packedGroup 6 0xf7c1e2865509820dac18d85dd22d10f7ebca83c5866a157a1d6c65d28390a96273804d066a0f14152979523010a96bca85730dda1e74334956b054a099c32e9383075a107cb4d9278875b384c70883ad24a10f1619a97951df90eb69ba937b1c1658b42bf858908ca0fe49f942a59c261bb41259495054a0eb4b869278854b4dec28a93751c160a9423584650afe0fe4a21871c875b19cca6f926c873f4b9c96a956b04a64ba21c5cf3907ea4b72158d2db04a64b32139c46918490136139804d0562476c8d7833505724672158c273236a09cc1588273009a47e2158c4830562524433185bf0392467a1c2c5b305fd0dee18d836baf26067219ac67104125d24b048d7f291a06ba081c57902050bfe36e86bb2ed10be61048d7f2c125d24a4695b085a30c6c0db819c84e7149407a848308150136026827323a50ad61ba974484e71494026c04d07021b6c33693bc84ab19cc2db96652ebe040211fc06f00b508e626b84cc842f0f3401e42078052075410382170caa193c0159282842f00a40ea8207235a193401591b6840f0754a08820703aa085c014948f00561e7210bc6610995081e01481d5040e00ac0c94207a91e075433080290bfa193401591fd099646920f1c03524ad0756014818701ea523c0ea80290f3a0dd41cf41d583aa1cac24441df806a14920ead48f29520a8439584552cf2093a0c3c65d1bad030609185628053589c014404d8eb612ea014d48f009a35f4014404d809a03048d0865d005236542b740c1830e01341a986550052075401f92cf018215d20eac65d005236543054187809a47a20b8cd6f1ae220f2060c65d270600a2026c0f5009a03040b884552f2a157a0b8c61b00523934395413b89ae004427085f5210503061a9861b0052468ca54866d1abe197410a80c10dc25c54a9283170f7a0eb43ed879b08c21ebc3bf8579065a11549c48738818352a4150872b26ba1152047c6532f2a1954927406d8b1e38ec20d4029811e0ac4047848100da023c1a984550b8200a48e891f1226a523c32e94a923420a8418f80c103320b248f78547219a001c28f8f8519da290412a829b23d503068f891a1063e093c8d9408fac4e04ec036802906a6023c0cc810d042a1974a548d5f059219542a384550b820304356919d239e47646bb82068183479c0b891da811f04ec32a94a90542523c04791db01824672047c35300da44d4a5482a108aa523c0148187011e5494168800703c5023e22a808f03aa5a3c8cc41d5a80255b48dd4187a3ce075467995252e2104eeb13813b00da0d4c0c394a92276077a103c007040d077e16481de840f0c7c2c9949f05f233b423087b1291a1f6c7c08bd8830f01b41a9813b08aa52a416491c1237e593c863413b80da00a409d8207047211540c3823f056a171c3318216847f1154003823f26aa1d240da8faa847f115422c831d000e5d0c1394239890a000c37d4207827601b40c382070716115425285cb042f19ec150968e840f061c036802902760d4c00382152952115415082072d1e48e491d964f21be5674ab69242840f1154bca87271f4d061ea47806d027645a4944979524a504ee036813b0cc6061c11c91cc830f198cb9d8509226630848e6413b8052001c036948f239a061cb8a94a92a4a04ec150913508aa078c168919c83c7115410b81e301820e145208c210a2e4344ab8831283c71ce48e7418780da47340c391a9233a1784897418780da47341a9865d29521154150808f018255b426591ba818350048d7408f8e52473a036c06d2d6a4b34036c187033200a4091808f07be118403680c10caa030400381e3293e477a0f1cf8b1b56479a060c123033203040f186630b7e4b0a0f1c66302aa14ec96540c1a382431c8e58db92399023e0608655011e47a2060d2cd011f081c32a80c1040e061c0918199011e4af495f90f51b724aca047c0290246023c0f186530bfe145ca8186c715a65834262858f0afa161c24d85571c624fca0f1d2cb2206392c72485172a062b4cb0684c50af6161423185570ca64fca060c2070052061c09180c10c861c8429240c18caa001c0918199018207b4100823f0aba078c6a9924a847f0acc39186b28183048c0cc816d054208fc95e90f50a32030211fc00302d2048cb0f823d0e3e01aa103c1870332048c10a865d2952357caa782c3047d061ea47818725320bfc0c38029000e081a17fc18723e2468415cc31b0cba12f2103c65524924b5423c8fb2830f061c19a8206847316fc8e04207830e198c103823905720dec33186550b7e46c215cd2890b7e49f211cc187040e00a400382390caa001c11c91f903923df4203919e8473198c2fe8239057216fc92342b982aa0c6c29f827396c63ec211cc6630bfa055429f92ca840f00a40c38003000e198cb9d8509090a51e435383c527b210920c3c0f5291e1cac3308207030e476c265919c840f048c10384752951081e09194a90542176486741df8a4a540c2ff41a789964b720c3c655248a132c95f410d840e078c13981a70c86191425181ab29360cbcb24823906960ae40c3810d02c9069e13981e3040e19eca9996290586077ca45834b0c8e0c9412e836b034d09ce10382c92eea19ec37a864305fe09ca1c5c2070c860e2c2514029a91e00a21c5d49b07160d1205dc0cf017512ee32a850088f3) (q (ReplayFast.packedGroup 6 0x5cfc7964053898a144428583f52c3a0f4c20b849922e617d418c8e6d269e014a1f8c1090ba63b541ac8f388213002c75f81091e9a5a6c7ae410987ea002c09f865104fe42d2076c5dd07e2002c076810909c610f474f94291d5110f627194d7098a10f479684370a8b0f041eb83d2887b5a8ca14826f9d5a048c76341099d7a3b0c2038e9281db042427180ed1fb650a47e440ed87ea138c26285110a1603b42e3961d04ca098ca8683d32e2e10dc21e85f51cda01fa084c00b02123d541378f5c82130fd4005813f0ca258741ed827f214a36fc6de843708c6106c08483d284ff0c6ca008765049a067c0ce82a7054607bc0ab81b904fe006c9f1958c87e3177400585452d7219a475f84e30b8e131413282630a161444a8697170af210ac23083d907e23ce42fac31b280215f40cf8765054e5c622f4cecd02463aca2a2c5450ba7138cb9485d28a8b5a94334865107ea0f8407683cf2c3a1184213842b085a15e41e984d70bd242d418d96a30f121b642a245e9803e42ec09196a31fd117769318fa3001641ac27185dd0bd23c04a148efa8bd30fd41e9843724b91776005906b09c654342bc8efd0ba70fd4b0e860507a50dfe1bf85cb25310dfe1bf907909c6027c8a981050a3a3eb21bfc37f0499172e126831b2645172600590a68b8f138c126830d020654322ced60d21c90496092834a8b3354acbc284b70311162e01a910b0056441a2c4c3f51df90bce32882f28b0f0c6caa64581a8224b922bfc035256d15d697f92b68ae700d497f457184c239122b7d40b229d1596241927c8ac75adc175455dadda4b322abc64b25ad15168159121024645f2050c317014258f229fc56b099114ee9699737202114a633687c50ed6539c34c45018d1a5cdc34244e79c124b3a266c6510c964ae225ec25b119e097225dc20d03110b3601a86fc85070ef414142758caa0b32032c06504e90e960c183a4894b00d42a244a38cce5bfa250c0292451107601a8618810b02140264381827e14a215ec6d905790c2e002804c840f00a48c84203840e01320eac1d50099062e20a81a4805300a402640ab8a2a513a03dcffd031647a410180ab00f6474a137c58f08360f44a14407b870234cc185838104de120c338865b00f646c430b970323c901ee236807a8617196c1c08d95070209bc241919f23ce15c4b5191b084df196c38340ab831647a4101838109420c2c25180ab083a1b6c13791bb04ee46a220ec26f23761084b98845481571074055801109ae131428a91f6815707e405581f30f391076234841d0af2164422a833f1906547c0f680ab03f1128e1c084a109460c2e185826f054a4802185c6d90cb20a6c152830a89470e04336956089430f5402684a109460bec8fb97372345128e1ea82fb09461b048e044a3841647da250d1df2e1a0e0224ac1f308d20f1a02dc06f00ba0f5c00c815700b50d6e2348e5519b610742f885510b020d6c6d4447d8dca020a23cc66f07731b8c9d14313890e4e92133c0350771062e01a91d3031650cc0c5849523bd062e13386e303164e9c8d1426784ce1b741c042678316080c13391a3062646b48e586710c2d0c4e0c58203234619c40c991f723f21924026803505f6477c18496ef2df9099e122804d006a11e417d4203809a464a0c5c04d00f600ac03d818b040603d41c091f72326376c9a78455061a16d4a8f4203831603d437891f88317464c0b8c6eb04ed0566337868a809b099c7fe847d009a099c0ac818b23a205c48e1418b84ce056438041718cb6193432884a123d5056623e826702b2099c23e804d02e2062c86680dd0592568c03c8202831719743cb864d06260dd4868417184ce062c02684a3094a1bac0b844a588d21b5a0b8c3ad02e1128e133847d23d112268668035219105660ac91c288fb01340cc847d009a099c24484a52396128c36144a5a3b2120c8f28405240219b437485d28947197406e82c92b4201e4b6f44898946099c24483cf04de4702244c4a304ce013424484a50976473c6dc91da89771c3c8ef44a5a38a5ccc16480dd2b461a42251c5e904ce013424191bf0cde197432896f723ad128623691ec891319749ce804c88fb099c7fe44798dd6064a23ac035260111ae01a92ec88cb1b7c9d540a78e22029a133c04d0cba099a222c5150151102e8168405203d0f16301813684cf185423685648317066402640a7963211c4053404d809a03d20acc159070105c6326818b06ea4782026c04d02e20cd48d182b923f105c6026865d0c364e0c1c0404d81ea19542b2804d06ea1672026c04d00060cd48438267049a0c3430a855f259a102c18d92dc811f11a467c404d81ea173c30a804d011e05c4124c6dd032711a436741718c2a023c36e83ad0c1d023e30a808f009a0f140c982490caa193c23480ed083210741b58e5519b6172418d8551094217c42cc886910ca21340b8805d08890926234841d0b1e09241378469083a15e420c842d08b20dac186936f0b151166a8f93d5084b0c34b784193878a013430a8193084a19541b5831b25a91096986839f8db60eb20c9c6ed0caa0dac186831b0816064c9658669073d102e23e856487bf40fc015903a854b11a4a4f427d84fa0f6a047c0f5011e0f7c7fd408f866a01341528455011e5e5432a8d97248e09cc929408f88aa0cd404742a5854a) (ReplayFast.packedGroup 6 0xdc00c92571a665b32029c5b100a9012600c803700924a3c69985f2809300dc024848300a6127c328800b1a6650447ad8fe1098a5cdc2848a591e91014e029866d1a665044328865b001601fc155973702be07b41f28461092236ac810407fa63242e421b841909c61314230975107a5014e01a8d332dd9012600c8fc1006e006402480530982504400592ff2e024c046d68e4480a750cc97a40498016193402984c100fe424484a97530af21944024909680ff014ca8685790982193400592ff25fa0126024801080a71934005865100a61b9c336941125fe4bb497e93012ea61e540a5937880a74bac97b92f92ea600442bc804988b200e607c85e2806f006401b80391f563f04241800b1eb204fc01a865b00923f4c271864d1fbe131432886650a123f8c4008a591fca5cdc7a54049806a3f2418d9401049a06740cf82a705461934132821b038a4fdc37b8048807300dc00c80c500724a3c01a800b00a641dc83f840720e9014e95380352532138ca1492928073014c01c8651001642d409f831b2d4609fcb59937907de03f4282403980fe03b427184c50a1229640a4819f02b6057c0cd8247013a027c00b803907a505260f9902c81db00d4991407f806a5a8c03f837f07de03f48114053801619340299303063601fc9bc92f501da4c02062c0c509064a3a084c1f3078d031624180c5021219343288149260a4c2c98486691bb623b4184917082930c6c9bc93008213193498180ed8e26002c18d94012d6609340ce82a104c206c40a9858b0a7a515406583052a69014e84d831b1482014a062d2f500161934029930300ff543427184c50be25c5c18d940106fe15f4126819d0eca0a9c15183fb07fa09940d9883e80a7426c18d865126f214e201bcfa30032078c01b92630016014c271925d285249ba029d071080e419a01bc0190037120c92b401980363a8400d801900a600dc785800b0c9a031420b807e818b19442da8f351e665044a8f96eb1e6d01fe75a8ddb029100de77e801b8032014c00d8fa31f560fd41ed85091cf650447ba8ddb1fb1006e00c8053003601fca1983f5006e4a4a05ac16f04c2054a03fd4330c9a0fd4005803707b6142473d917306325b946ed80b5049e055c6e7946d0af24d8c1ef401b8032014c1fa801b24ba00de21b83db0a125d4c1e985790471006e1fa827c8033014c00d8019006e3a6474d8ea9280219341558ea300563a9a01bcefd1e16193401b8f25086e3ce4b438ed4806f00dc21b8da91e720c6cb59937900fe00ac79b407f9d62048c76540379e5a0c6cb5196b304dd006600d8053006e01fc07680c51f560fd4005813f1f9219347ac83c11caa06740cf824d08c6086c132824f038a055c40c974f003103b67d583f50ca20f6c32685091f9239547eb86dd09aa15e420d80ed00563f6cb738fd881db3f7c7a3831b02465acc21a407f9f4600de03f801b00a603b41fa83db0a1200dc94940ed87ea0f6c284803701da0dfc98b40ed801604fc07690a480ff006c02983f507b6142492e8037886e5d4c2d483d28037014c03f801b006e3a6c75496a31d22042474a8ddb08f23a9a084c5b32ab900de03f801b00a63c2c00580370ca219bc76a83191bb63afc9b1857905fe0de479f40378b66194433786cd05fe3d04b738f3e803701fc02980371f560fd40058109018a19bc7ac8f75016a58741268461049e109c0ab842d037e006a084c66f0bae18fa01bc00b00a601fc01b83f52c3a0f6c23085092a2641e48a981050be61b7426a80f38af203ca01bc64d07ea002c08483192c4a5b946ed80b5049a093c0ab801b28da006401b83de837f02541e94109ac3a11841fa83db0a12544c084837f22fd0426005813f01da413203fcefd00a60fd4326961d07b61184328850924d61b7426884d707a610b49b8926880a701fc797800b00fe06fc02981091d42002c75f84e30c9a1944262950d0af20e241f883d307ae106479243f1885a10dc22c8f2887133c9c1c4854482133c2c7508ebf09c6193432884c52a1a15e408483d71e660fc420bc5111da90fc61f085c704c20184b4e85e882130f641e9846107e101fe029807f1f9e0fd40848423082e0f4a211c4372619105e26b96b700225bb2084c67307ea587423096b72dda004426b83d3085a109a03fc00b00a606fc211807f02120fd47a890750c9a10dc1ed843d07a501fe1fa849909c61944326807f2c3a54341e98579085a105c7e584591f9901fe1fa84e3098a142c3ad961d2a1a0f4cb8b8579085a105c261807f0a230c64078c10501e1130e73284591cd512661fa864d2c3a19441ed843d098e0f4c2bc842d082e428422c90a2887b130c1e8841b02764282211c00b0ba60fd4326961d0ca2118421e84d70846131a21ec75b0b2d06fe93180531dfa002c7d183f50c9a10f40df84e32c3a54341e9841724b906fe833906d086e06fc1e9443d87ea41ac271961d2a1a1184211c3d30af20fc6216842280a7014c94c80530bba17241f88f2e86ff0c6c1bf824c87e33f3c1fa85cb26460dfe18d9401033e06740ab801b003200de04a803707a503b61fa865104fd014e029800b20f203b4084950d1e1e163c783410989c60fd4b0e950d07a6105c94940ed8ba63c2a029c0ed0bba002c1bf810909c6099413183f12a1a5c5c029843d285214748b9443d9db2))))) (q (q (q (ReplayFast.packedGroup 6 0x4954bc8843709ae00f446683d28137004c04e8009249616247d180cd01330f6c28480168027004c04c80b122f50266009865122c1004e04e80130afe002437580350ae60a3cad7830d1f82290497e80110f2a556c3c1870a80270274009809901360fd404f80cd8cda1bac00596af1bf60a3cab081a90f2a5a9204fc00907b602c428480171fad026e0588f348133004c05892d880271944009803b8016421a009c09d1e2e00247da8105002e142400983da802f0414a3e818f09ae15e404f844f26c5004e2ab955b25b638e471b83f707f250cc96184ab08ce02640688017002605740ad803b007a0abc0f781b9087220fa04cc09b0df2026204ec09d0aaa37ec14782a12b5e05741c3834702de0d94ad2409d806a055404e80cd22b6194407e916c819b027405b8035260600d40058155019a03f484b40cd863e06740d880f1001200d47e28dfb1c3654fa05bc6510afd027604e80b70ca2033400581550212040c07e904a821345ec6fd828f05420b14ad7834706ca4e04ad2410382aa03f437590bf019e54148c2955905dd03360aa80fd1dad02de8b0809d813a02dc06640fd9bf60a3cad78387068e0efc1de836501db0644ad240cd801602c4b5740b78ca200240589335063e02dc7f785090193063c2bc80f6816f0c7c75283b126c63ca42bc866f091d02c66fd828f054256bc0ae830d02de02be649819c813b002c8438009013a0984ad7977f05420e1c0ae834702de0d940a9409d9f6a04149b584d701e65e4203fc6512095019e002801880c300e49ea4053a66201260159336806f194499a4019806e006478b4041877203b201bc0b7006e120c0244037809200dc00c800b008200d4831924f00ee09ac731824b1c8a438415092512c32033422e40418082014c03094110a01018601a800b0bf214ec03080671fce5cdc846406784d606fc126830d0205018680b973725c9014e020800b00a64b1c84181132cda17e415592c880a7002c01a8053064216f40a592df259e0b7cb368d592c320a841548509019a032c2574053801601042fc83030556421cb3692d88083002c04e867900fe196c02080b103e608fa020c00b006a010407e839b001600d402080fd0b1e44ec84780af25cd012605b8049006e0064029405ba82240ba029c05b00a6492c00581f1001650ccb1892d908c201847a981091fcd0186135824d061a08e4030901080a7002c0339063249e49147ce826b019245240828e631c8a4384928809f00a601da064d43300ee4924a6b812321c1019e00580c900ce410c6ed85c4819303240df81c4819350cc96c80af84d6398c126830d0246040c87c405b80160324057924720c6493c9228f9d2002016cb3640af801605540ab826304d658dcb36824d061a099411c80af043509968b98f7122b63fe402dc05b19b5098e8418f53210212547f3423984d6040a10dcdd120223ecc1e3849d2581040eb2d84e50205055e7dc9017258e125495d40c98016055c9239063249e09ac731824b1c8a43841509251019201dc92487d9024645220abc157001607c60e281bf210d07168b28ddb0b0106feb1b916082af002c843812325b209ac73190fa809302dc02480192495012600580370032012404e92dd06365a8cb599379016243ec181802b0259012600580370032027433c807f0016012407e41498636163c300949e8163406c7f380b1202d03f696392cb0162420a024c679009200ac18196e725b901260058049008101fe005813f00fd012602492dd0b1e161a04ec5bd013a0b942f38320813b4b7c05892e2803f007ca14910280834b5496880b1210900de01b8d33003200dc02086ed001604fc94490731f4e159470e8e1f006a49fc05c9429293e513c02884db09be17dc04e40418082492a04ec43110ea21ca020c04109063ed401a81490cb602742f381bb259636d40a580fc813b4b8c2df92c48083120c020407f9f7a3d4c6c18d8506360272020c0412ae2055c32d807f01f9055eb51973725d101fe01a8a5900fe142489d84c881fb406c2df900e80ff00d407e8a59024604a4a6a4041806a4b5418d96a32d664de42534037806e01fc00c86272496055ca1992b725ae3ed40df875b0dda06ec5208e592a6e0c4418781ef00821a3a0dfc2a302ee05720abc157037e19ccb8682b0837f4ae47d781bb2c4a36d48ad80672019055e96b8fb5037636d40ab4041887633e4020846327261a243e68e8129f1055e347814b202500de03f8627003201fc0938fb50dda4b74005813f0bce38f484480370cad052e72c843b19f207b4a418df882934b3c2f392d480ff01fc05bc019250101fe00c807f016e492a076c6590f5e1ef42ed83990dde13fa05bc00b282203b405b82a925b64adc28f847281db4b6cb9b8ddb22c217b480940c58db6199c3248795002200e49ea84a302a21c2c2b684ff0bb61a943be409d833e09340ce81ef03e2098c13295a880ff006492586790dda002c09f807f210d012609f92b7009201fe96e86571c6e00de18d9401033e1d9401b4049801604fc8429083211e513ca4f83d704fd00de12682a7054607bc1328ad08033012401b80191e4219446998f34809300dc78580371dfa006401b8f210092002c75f80351e5e0f847648f3906b25a8c76a81231d5d012600c80371e423a8401a8f2f1e72101c79240378092) (ReplayFast.packedGroup 6 0x44ca738d9f06961b4c34c809f088e02b49e882a102ba05bc0af81ed0486021caae848b0eda0622056c01b0076199c36986990dd2363c3bc80ad2aba1adc11382430ca205bc3b79028815f01c4064800b1102120c96d908725b254f495b40ad8ef2542a04fc34b0da61c5a03bc00b00e222042418013013e498cb668076813f01c42418013007622042a3801b081a002c281809f1102199c1db833302321d4c07293d10b5a16942bb82e9079207843688314813f006c038888102aa027c374825d1c2a4f4204fc0710906002c009801b015a00ec6cf88810a8e1ba42068503015e0a0412d817b013d02be333875301ca0d2ca7385770da61a643cc8779043a04ba038c005001200ec00d86e91b12004c005955b019202bc08380f7027601c2057c01b0076556c6cf866702aa50d467d80af05420aec0a8814f024a1b4c34c93cf0f3236745f38242820f367c3748d890132041c089c2810a19041e333834b29ce1b4c34c93cf0f3203e46ce810708ae03ac31885410262081403540f782060c0c08985912d6245aca9e90b680e34bb4a6b807081e30bc4273403b8036113401d40afa86a33ec140839105b9027e1868251015d00ee093803b0c4102762c880f681330ccc16293d0803f56ac14786df1bf648b403f872f0d3e0d74385401b803e1b7c00d828f2b5637ec91682a1065e0c9403f82bd013d01fe147922d1bf61b7c0d4835d0f5a18d439e401f803618840e8866b003e5e34a4281ed013a009e140809928f5007e00d862103a219ac00f80090026002c01380f100fe055c270851d2d4d055e2c887d92ea63d6a03fd17300fe138c3289429230d03c68bb96a90ca23f442cd9328804f004c00d862103a219ac00f8027001644ec263810309ca4b6204ec56902a5007e19c81ac80370014078801f003605c40ab80f1013a0a3c00585890322566c2ce4191a0d6138cb16926c813b03c404e417181e2492a0abc0f10aa901de03b92450ad61312078c0090076001400f848301e2002c08140f181e2007c009888102ae04b433783030ab6094c0f98fc125fe08fc78841578cde044c2bc950b2aba11840ab817109c6194426293070a3244220b8d2bd201a5c8c87a4157ab86094c56983d90ad60fd47674113aa1a596c29f92ba82130bcc1724089864202243268fdc82075abc84340f181e2120c00f40f18026002c85380050026007c064828f0dbe37ec91686b1070e5c340d48369068e4bd479790232642048c6fe9116804f004c966401f803e497400f800b20d6009c078801f0dee49ba078c01f013b004c9314027803e494c2aa9247051e004c924858f245a0c340139428803f007c01dc28f245a0c346fd82a1033a06c404e402789ae59cc3b3401f8012007c98986512586007e064801f0ca200dc2038fd6803f007c064803b01e24b9c2c7865b0735007e004800b0192007c01384e102064bc498d83cf26325c3c372851d222609dc8b981232041040e32880278026032400f800b2566420c963953d09ca4b2426286e50a2e596c87b913b04ee048c807401f8016007cb5784e30ca21bdc9848fe31d1a3a3c21b84c707a615ec1e783c1098a5c3c013401f8016421c009800b01e24aec9738fb90b1e0a94a819017003e13ac091916481e31394a1492dc8193004c2ae40b1adda4b42038d035222a4434a9e911280271bac0048013014a01c404195bd0cd60a3c31040a5867a16d40524071802605640588035019201c492b40cd9b461424ae0841a80e3004c066828f2b5e0cc408786eb0136002407886cb00e103c614786eb002656bc198830d013637ec07880fd82f65bc4a9f40f180260a3cad783311bf60a84bc480f0819b15cc2bf40c98dd6004c04d83a10c4237ec147870b2b5e06a439893ac8163004c0ac800b0dd6004c04d8009019202c4066926b021e047c14795af1bf600140d483a100e21b2c835926d1dfa37f487240f1a9ce0272066c0c901620334ab88126819b493caad8360816303340588013021e1bac04d828f1bf606a41d080092b5e0cc4038822b01a31094a9f40718cca0d2ca7386d32a7e1c5c1188457020e18c40388188819b0324058801300164b64b57830302e2156c0028f351bfa048cb7940b181621bac32c829b0c41032637685550ca202dcaad86ed0026002c18181710ab600148438f171bfa17b205bc6ed0c41026e143953881131bb43288320802f4e141e440138112005c00986eb0ca245ec14795ab0cfd02268b08017802602240058035002e004c04d9093016e0324117846a819300d421b9687260502de00480351f81026e05b8009006a002c7d7908125764afc14795af061a4d8c1d885790a424aca04cc2352aa5005e0098089000a026c00986eb002e026423d8dfb051e0a84ad795ab01fe0cbc1d09741013f0d2c0e3809da70254fa04cc6eb013237ec14795af2b5603fc18683a10e1606a439880c88133027404c83f51e6902760048fd6802f002c8439061019a005c2848cdb25ba0ec418695af2a4e0a3c80b409b8ca2002400580130dd6026c04f80cd01fe192c04e9088819b08bc961409f8dd603fc3258fb7013b56ac1d582810419026e22684150dda0ea428490870dda336c7da92dd076223c42ad4013800a004c8a58013013a0024005803501363e7c83292451df20414328925b051e005ca1995af0e2a)) (q (ReplayFast.packedGroup 6 0x6a2020c1550026005c02086b305660e1c14886df00f6065403281a90f420d1cb5a970f020d019636486ad2d6901060158064802f1b7c0098665018200443ca8041002e1a041a040178cca004436f87950082135c05184f309ee51ac3c184550e1609849b580171f0e11442b040c180260304ab88681002647a2060c01300f600aca3583a723f203047c384eb08aa0b8c083c1232e6503060098ded28d601ec0008ee507ea37f40609732808f1ccc1f482c7008d040e04480132d9d03ae04480d780265aea060c12308aa0c7c2ca968707b651b43b4819f033a1d9c21784330a1e05dc0ba835f07750226044801300f6153c80940898152022407692b701820094096955d0af24b34009950305ed030696192cd0182009496e8445289d030696186e5259a00940ca80d701d6566c73b8363018103ae37280eb00260c3408182f715a658440cf410380260bdca31802501ef0e2cb0640d781ae39dc18680f681af1b9406b830d01d7097c15085d921f5035e01290fb2a062d8c2c78fbc81a703aca2385330e7d03062078123068d022604492808153004c07a408981aa022407680250152030436e866f2aba122ca6e82232b8e169c2cf844901a613cc26880d7068503c62ef859f043d030636e80a9018203b401292dd22c20c7c0ce8143020502a60768525002603b40548455258600940b940a9815200040aa806501da048c07840a981da14940aa80650152004c22a80251f6a4b0c84384eb25b902a6054812300260b8c17b4103804a06540ae82a105ea03de5b18fb481e3004c84392db09de37f417b40ed8026471206ac01307650326334868a816b10540aa82fa81130224ab880b081131b8caac80888163004c30d4089802609c201dd299251e3c2c74390ee802700240094019812600540e880050246006200ac1d1290a5e3409e969d046a0a4caa94013802a004c044803b03a25e340f6815b02de56940a982930419024e0e88005290a19a4a19838501aa0efc049408f863a164c24b4067a5a6459c27a92e8803319dcbc681c303fa024a009c009002600ec05a806680270064009800b20f1019e00c800b215e0064005864d210d006600c808f0162019c155832280cf004c0339292811f0064033808f002a1844058c0670d1d0066004808f0026069400c40afaae24ba2033c00900cd01c6891831b21c9019e0338013011e069401a801500160064335898b018a01c430b932125b61bdc99b4071a5324a9c37b928080cf0024038808f002600d400a80672e06158c0578fd5265e185c96b86752ea6163c99840af806a158c00980670c9a02bc33a861725b501de03b8fd4815f3ed405c92dc815b5c0495b408f8012023c97680150026002c05680af00c2019a057c0af011e5c02057c08f256d02b6056808f256e3f0401d9701260602bc37b92f4815f0c8c15482ab2ea6441432f9300815b023c009928e81270ef4076408f811e024c0098067016a1a3a049c0132526023e0098089011e02d4033408f8126004c044803b03a2144c7d584371b524022030c1d10022023c030409380264a02047c1d1027a0e8c6f893d4811301c40098067002a19c4b8186170d4101de3268fb480e3004c31340158016040c00a807700e2004c05a92a280ef005499680150c9a4b6200ac071002a18840e89485061a004c9b2807680b750cc0e8867700aa18f402d86350c7e5be43d594cb0d31016e33b81d12f1a070c00281ff077a57e44604033acca58c42db833f19061ae401940558b4e0c4a00ac0090d2e015402d808f001601c40098093011202b405784e3086e5434b8b84c507a610642bd85850a120fbc2a8849b08c2188419183e705520aac72b8014815f002c03892bb0c42074419180af05420aa4155826121fe4b9430f8152815b01c497c92d101e210dc191841905520aac2309119287a4c9a044c00b002601c402a805b0126023c7e2808903a219ac19182a905563d9c7f0943d02161abc0d5408f80e202b47eb80b1016a023c27184370a8a1312047d2df039602e40478229021212cc80b40ad801601c40098093a5364a141c9973f044a07448ab84c72816163c958405b80aa002c03886510c96004c02d826b015e188202dc093250649fc0e884c70b1e016a04cd27b03163c0a02dc65125121f642b740558d2e00240568099006a03247eb805501ee01c433a86e71ca64cb40e8832303260aac02d820f03550156038811302320c8c15482ab22f6015421b810725cd046611481090b364b7a089c679087608a4b438108820f0c741d84055883615e4b43912b00aa4cf2064c0ad013201c413586510c960934064830d0cea558c31040c980e20934186852f04520c7497140ad801200d405680c901ef4bfc95d40c9813201c413580af006a1334056c071013202b406480b583a219ac0d681ab061a07b40ad80b5049903260448005071e032425781230d1a023c22d92de81930aa405d40ad80e2026413580ad015f07443359507035902b604c826b00e212d426086510212192c71e8e3f1cc639141ad90fd0246405204cc0132546004c03bc651250101c6004803a807b041420d934d007a160c0d995808077004c033401ba8224b82009c00b0026006c01d866700ee01c419d956280ef0a3cb4e8009018901c600480050aaa01dc03880af003600ec33380990dd2) (q (ReplayFast.packedGroup 6 0x6c427d93d5096e50320adc15b05b603e40c880c506dd064673d8509000a0f6c1fa8ef282eb3e540ad92250af25d4c2da81a10af2131c908415b80160b6a07cc19101f2056c32d819082b74e0c1b740f982b600d4014800902ea199c0ff84ad01f2076c3cd832d0d321aac24194930f0103e601a80290bf200240ba848303fe12b401a80290cc603e4209812f0949056e01a8029001600d401486630cce056c0fd869d0f3608ac04f415b82b600d42fc817504724b6c8438f17259a37cc87d42398bf205d4b85815b04720a84b57823f0495090620c8437048108fe01a826b263e3cd488f8e85266508e601a87fb0051056e01a802903b6198c0ad851b03020e520c8d21d047e06442ba839f047106460c8839f0ae9090e005823980e608bc1ba81dd018906460c8803104724ada11fc073001608ba11ac667014a1e0434e8699046a04043e180f9096e0d2c08b83c88473061c014823125fd08d633380a50f8a1e02118c01127aa002c01c419180e606447e0800708a608c411a8009005207549a08e7b0a56141a11ac37525e908c62608009005106467e093d500e6001c004802903aa16d40c887ae845f39340ea422b876a0e441ca407380e6501c19e828d005235ec2108245097e011c0128916814b1a7434c84b7292501ce33380730dd2199c044864880e71ba419e80730b6a06443c240a381460024052417782ee483a114c04726a9089e023920a844b183c8ef422380520b6a10fc24d24f502fe0c482c11c510256156851729ae092c04a80be843b0f14080420d8caa081a0f0d023041a407410e830b1d5e0784b06421d809a08740e5855a843b071414e420d809a0714106868c8437534c74484a4841b066433183290dbe0a3c104869f0e1653a42f287e6841351843eb95b4840b06646fd83a5058611020e2c55b04120dd410281c5203a404c7f5902b03f2408a104c6652ad50816005804c838b120c0e280350816408a0ffd68528f107ee0c094ef02a507160e2970b0ab507160e2901d1c9a404c811902b0616107c75741f989c658b20f9c279038a193480d831b148200247a241f1836e589400b41ef86965d0403c411d83de3ffc2ad804d023a07ec6fd41ef8026189208ec245038a04747ff80472005047636e804d03a637ec147811d058648b43859599068e1e841ae41e58c6e39d435041e187ea404a0e9c6dd1bf60a3ca9c82cb058601fc1d2844083970b246fd41c7801201320e2c1871ffe070e009802500f506fe1fa916083730fd496141af811211b20d0c4d70022389a09ac035030e4bca03ac0750269043608680290cba1e5a0bcc1a103a654ac9d286950a9904be6c380dd06960afc09741778ca248820adc2bf02ed04be32e80dd056e05aa086c04d2a4a0752083c2592a122ca206fc0e3025e037a071c10d041235fcaec80e32b62530c0bc8329068903b6230896126c1039e07681ad035e074c10640e3821a082432e967f292d037e0ad865d1afe082408394c302f2188c3e3402782a654fc013402f891e169c1a78325060206e431d847706aa204c25c84b7005e037c073888101c606fa06fc32508de037c0dfd76d097506e6247884903821bac1808357065600ba070d6410206083caae848b00aa0d440359449037218f415d80e0837306e414581d32a2256c20dcd78d0b865212021c28b035e010c12e410d809a588c08681d4820f59fc08341b3802615620c8c6e7032257a426941918dce134c6e795eb03c905ee9e983fe82ef0b3ca734175806a05c6002802882b7080c086804c82a300a48c440a18cda02841dc8151004a19b4009861703f10286012801300f6083c641845502a2028400991e90b225cfc9ba91ca81430094009807b041e02842894151804a004c0ad841500f605c40a8834082e30094009815b00f6083c64184552a4e0c3433681750026185c12681710df247fa0bac0891b2905c600987d907d9056e012866d02b61b9caac406580ca05c20b9c0132e4d0196012867502e6185cb38806482e719d4009861704e905c63ad812482bf004c8d1415b8026055e30b91f682a3083c64185130982022437087bd062e1f6c349846109261ebc1ee85bb0a1218d42ed801106d9050e00991f8827b195403d413b848a011a098c6450c865cba097c4870b5e542a089c013237e009495f40ed864a0cbc14440898226004c32d8659074e0224b9383cf2d690226089865b01da009496e812f24960dec044412f81da044c240812f0c1e009496e865b00264adc32c83a70a2a19141059281184218e48b0412f804a4b7432d8013256e196405583a681db03b408941258026474c01293028227197490981130cba0494b6184e30c550496089812f2c5a0492097c65b0cba4872092c6590cba48ca08cc00905b5044e32e92288207549c081955d025a519a085c01323ea009499a41098766004c1b74107af1a062411d859882075374245955d041e144c3bd818900d61a5470640eb853e04fc10140c186ce13cc19b40b5808e1964372801305361e72023c0470caa4a0400b80470c9e004c96b83b30dbe3622023c013008e46d2032c0132395011e00b80130cb613e406a40178112195400b801323a5005e00b80890083004cb7d40178112195400980b501121954044801302aa03ac08182fb0dbe004c03d80170d660a440208795008e) (ReplayFast.packedGroup 6 0x589415480d880f3001c9019237032e438202ad18d0276466a027d385026500ce00396c4805f00cc01782da80671974a548d5f042a13c2017c007027604448d1400780aa020c87d800701420474107867129361bac019851300f200540278025005e1054009808b0d960ebc20486f3074201ac9c2847f26c21c24296827a814300bc00386eb03260352003c0330dba00bc06a8193000d00ce050808325b1001e00385cf009d001e02786550ce202fc0498015009e009406b90870006001c095803281af549c18694fe817f01542ff804e8143194c02740838caa013a02ace3300a901e6375863880ab00540278013006a04dc292404f809e015400a80130ce20ee430b91ca809f0054009804f235a015600a8013009e46d400a801300aa19c4015815680ab035c00a404f802a004c01a91d3002a004c1d9804f0ce20054009807b041e526c37586392a4e113402a80790312020c116818e80f3549c1978671041e526c2898015002608ec0f5834b00f21a4cba0408383121afc3038659297901560178415089a1bac076404f802a004c03d9527065e19c4107949b0dd6113406d93cb0742001c0f78015002600bc03d844d082a1bac31c820f2796000433e83a90a120f6c1fa81f68067083cb9a80be805f005400980a1005e01ec019804e805f038404980a100aa19dc00a80130dd6020c030854b01be18f401781e1001903860508677011e0bfc2d98655002a06cc1dc92dd22c25bbc96d40d583be00540098700818f077c03d404f802a06cc00985132a4e083cb20848b009e0d940bc935b018d02a601282e30a9e49e493084690c6502860928014812702a400a408f81aa0052030c0b10029016e161825e804f0afc167834a802b0cd400a401b800a3c5a00cd4752bca135200ac015004e016c03d4015804e006c0498019002a489402d84b3246a048c2c795032181016e02d80ea804f006400a92250012009c7ff8469000a01840478019002a4894234805d1de1023e00a92250032024c00480271ffe11a4002806103d20382030cf8f2c3a3a5a013c0090036024c00c8015244a12cc289923503a2163c091950301423d8200dc01b002a0dbc16d808f246a002403080268037024c00c8015244a023c91a836f05b60024030800b2b7e55b40ff8e250035023e049805b002a489400c858f06de131c264851500a20f44904913d011e486202dc36f00b61b7c08c40e1854a48d2050c015244a006425992350b1e540c05c90dc8033038400a80a100321154912921d00b602249ac40438cd61b7c02183b707860a1403c82fd0bf61c3200cc0e1243a006407580e301420a62071c71108e205f2070c0a100b61282050d21d027e0064049d22900b700d490e9213002a489432682db245e00240e8851301ce3ffa019c04f00020382017c67701c200ba013d1450c9a44f200ac02705f20054917402785f239ca00ac2f9002a0b6a00fc6dd09e61c342b384d0802b0be400a801f004e024c02d40278cee07440d681ab0602009a00fc01f05f248a200ac01f05f250cc9088015060d007e00f84c10052038c01994990141038e26080e30051007e16d8207089a03fc1b786df08ca0a3c00f4207a41a08ac103813f00324872115d21304565c0c183422b879e48ca103c207048a03aa103c4c103fb040c03d41e980ae070c01880e7adae36a2069c0d301c901860058060816b091405a403380e600ca04fc665013d037e33880e6814319bc06f4065814201920f0c6350505073eb728046839b0edc11541bd802611520d1cddb008d04be097810c8343004c9124147823a0782016c147008d006690981a10346464c0028009001606f491286772f1a5214242941b29ca07f43f0853129720b34016836f089a0064b5e41bd80123e5421b8051246a502c21b95bf2285068e16d81d12d79068603d81bd034207440e681a306de0a3c8b785eb00fd068e32381a317f506860e78fff036207440f4800b000a3ffc1c181a11a9a10b421f95b92e52417a0f4d225034a025c1c18d4d1f2906f603d81bd0906002c91281ff03d2502c103843700a248d2103cf4f0dee3e620ffc5912ea61bfc7a741e9a44a00d47b59753069a44fa0dec00900f50506aae807a81b303640a09464834319347cb4191806a48720bac02100f50496009822482434544adf928a811f1b64047411981124ea2088c245008e157a071d4990c42038ca1980892d05038e33b80e28217022414d40a5840e00d48c740158016005200bc013002e4662039c0730222029401291c50eb619440de810a8223004c0524073822201cc0909433024a0464906412582421d6c0e181250246004c17b802b026f0b8c1d34121824202960888137023258c42db8667014a1df435a940e826f0444039920c8243004c044938307650446088839f01490446039822f001202941ba8243046103e609b862d024102961d9800b0766004c03985cd01f205d4091855b014a04442bc85b72ca61a5a088c3b300260dbc0ba8191020102961d9801306de01cc0888175032200246c880a50f02199c3c28009025e0ef40ed8529046a1aacb1840a59b22199c2db81e903b602920c8c32d025d05d60ad83b3002601cc2e680f906de3934b1a83028223075c088415bade643ea088c17f0221046608c82db2e4a05d40ad920306de0044a8f830d033a)))) (q (q (ReplayFast.packedGroup 6 0x466c01581a323950156012803d05b5014e32a8053000e01cc22a91a30056068c8fb40538caa00f48c94011802213cc3ca93830b620ba4098403d8cce537c32e84d903a900ce1a98108803f091400f82030012014c0158053048a007c0198203007a001c02a865d06ea001418185552b3e132c1c5405380a6027c00380a3014a02a492585e728664b72054c05301464b0a052d2c5000e493400f943325c60c6c265866103c9028e20a800d0c41014e0298007024e014c019803d003e028cb698661048a007c0c380a48147091410180050151014e019803d048a007c10180350146014c1568e752b3e500418c800509ba01cc1c540538146007c029865d030e1aa2029c01f0cf2198440884cb00a5028e00f8033007a001c051802b24d902a628f8fef2d71028e12282032b3e00142c4409f813e001c7d1409f9f6a00f4019801f013e028c1fa959f1fb63f64330881100ed028e122801f04060014750409f803e00f418d819f03da50041508e7502da19847ec4057840208441a54033806601560c3801e8067001c0f1801f00aa00cc2654055806a4c0a019c0352606007c330803d063639d423a401f806602c402b8033007a065c009807b2aba169c31e83b308f2007c2b883a68067015401940978b4e03c202ac057007a11e402a80a92801022e003855f02bd015e0068108807b00f488782f702b6004c36e83ad21b50156a199234807b43ec20a8007007a0034b4f403d807a43ec20a82b9001a061cb50403d807a004c86d403d800e00f402a90e0807b00f402ac4150ca2195400690d2807b091410190d9218e00941bd9102805f00240174033800e481a017c005005e068401980130dba06447ca8ef307ea5d4cad683da805f00bc00c800706ea19740938627010619fa019c0130166004c0198375242500ce004800b005e0064019800722c2492c00996250632011401e9214808b197403c403d83763ed2019c007246e4a0c8398fa70442453a017c019001a00bc0048033030e048c01e868f2502011496b86dd000e064c0f94045800e00d42088faf25722904922403d801600240068033025e0a5436e83bd000a12341d7870b1b221c340c3802f06ba04042bc81230d1e00d432690272ca602b2019c0132426015c017c10f0dba003401986bd07921994368802f03ba133a017c375002600bc90940338a6e16ac26a402f801a0dd400981a1006a048c7ff80e72439006600686dd01161b2c00c8dfb0012001414782c52b5e007c9c281a90e7a17941b4811507920d2c36a802f01460d74a73809f2a7e0a5ca0a8188805f1b746fd84032a5e135200cc00d021a0b6c006810d0032001c0888054803300cc006813b021a0b6a006c019005e00f402280e901ae00340048dfb0542028c0e980050276036404b864d21ba417c0668ef481b30a3cad7830d0dba047c04d8dfb2ae203f206bc019008a028c01e813b01d200d406c8dfb0012001414781d305423e3c77895af241e436482b8da3061a147c52080d681b3011401e800d8276003416d4045807a011432e8375030e0294940803d008a19741ba8187034e0296b31864d09964cc2022c0450026483402280a501a9035e90a9571243103560099212814b0064022803d0026029491a94012d7a436cab880a9855a48ca052c0351cf650449a084f30c121522022c019005e00f401a84c1008a02a424491af237e03548ed831b2d660ad405240d5803200d403985d4815319540228007006a43d493d80a90822193cb5992b906ea483a054c035004a061c9074045808a080c32a80a901aa55c42d182da81ab0354012818c81ab035432790fd25c60aa4a0040d5a46a0b4490a40a9808e4822022c2030152464c022864d219e0aa4a0091f300e647e2022c07b218e03540008f7f05c6052c02291ca81ab0b5ca3240a9808e462a01ec0a9007a02fc063c0070abd02a60098007015100be0178224816b470401292ca801b197402682152c52357ca54801906ea03a404882c30e36061411b823d001a01ac23f841d01f65462017c6a3034100660178013003202ce3519224803300bc0098007003202a6903803d800e0dd40934019805e004c00c914306ea19fa00cc019005e00f41ba94a91abe061c15080090166001c054864d2542500499840b381220e92054c2e7015250047de8a4125c502a694492830c3a3e9a01ec02f0026484c054802f003200f402bc0132d7900f6009957121b6004c9098057002648cc28f85a11c02380c21b975307820f6c2bc858d08c60fcc1fa8543007a4172054c02f002600d490e80a9000e00d40c3916b24ae02cc98140a9805e004c0038035244a45cc92a813506ea0c7c977800914823efa00cc6dd00310286009921c81070c6403cc683033d00be22a802f009a020c03c80a1008e3ffc124922481435e5403d4079810600bc026807b08aa028432a80788143013403d86dd000e04749038007016a02840c990e28143001c17180a904e6497a041c0c7005f00bc1018083014255c432a826908aa020c0508655017e55c432681cf21a102fe00380be8143020c01784550caa001c05080bf82be4622050c0a12182462cb3a91968143001c01a80172dca068c86a4083a38a00bc22a8079010643649049625063206dc73a921500564862041c035008e112c0f88083220200ac87e4083808e) (q (ReplayFast.packedGroup 6 0x11f489a81bd00025cfcba98f8480ff0054009804d027901d600a80130caa3b92020c043001a010432a8007002a004c03d810300ea004cb634075800e005400991e9002a004c032807b00420094b9f81bd00ea3bb42c7950302463b1203ac0150026000422f404180820052021c655001a010c012805b802a004c0ba4043800e005400996b50caa00541fa80432e7e06f4b068015002601ec09190ce8087001c00a801300f6040c8ef400da496003400596c4801b492c00680070086492c2af81510012481c7d1864d24d25b3402d925d018a10dc028926e80b7010c835924b09c619a4ab5926d2c5a120c0124043800e498a01ac2c9050e095a012c00700860094014921c804b5c7400392f500ea009401a843700a2016c046929080b7016c0504035806a4bb203ac013241e0094947805b80b615d2012c075048a00d497680ad004a01cc2ba85ef22d500960488437257e163ca148437004a4a3c208807f033e10dc95f928f00fe500421b8025251e104403f819d004a4a3c20892bf1c5a14d404540918122014495f4091880e4c0a046c007006a4a3405680730241022e012927b0822087a03fc02524ad00d60129257006a15d40508053251d00d6056803500fe01cc8b5407f8026487415c930280eb001c97a405f85860cc412b4053851e48b436f8dfb0012066410283a52a7e06a41b280ef00fe19cc1ce40358aea014c01a928f00b708140564053800e00d402980132436089c90781770c9a0a3c90f800b2d3a41641ac923480a7009491c924500260094902864d0ca24964102925a806b009492b8415006a004c029831900163c84004819d2bda06c4130815302de407402290591f22483c082806f042e52aa02ad4e72b49014e1a9921c8087004c2928173237d00d6012804325da495c0d98013001e011c8e9837d0069010e0038171243900d629180250caa10445b14025a56e05cc00a4003804a00140018007044500960018025000e00a476d8eef06de1b7c327810b1de900960018ef3004a00d47858f211e4a357ca54813905920ffc76494631e71009600380031e5e001c0129211000a0832012c00702e1000e0038047004a498c0038025006a4a6400380431e2a001c0008fb300064214a938007089a004c186833908aa44ec9b14043800e004cb5a4025802600d4029805500b6009493e92b3238202d42f080a722e5009602d803500a60154009804300be01d48d68025251101d63ad937b08c2001c0448671041e545c362405f80be55b40de405f8672549a021c05b006a014c02a8013013246fc089858f0a4e194c02192ba80b700d402980550026016cb9f84552a4e0ce4b7d405b8026016c32a91ce80b7004c32a91b1089a549c8f383390bc206f202ac055008e004c1e7974c80ab011c0098055004a466a02ac047248e011c92b8515008e513c9294053806a014c00380010026016c02a805f25924a1c8e58fbb25d202e432992e1035e4b9202fc01300be01d432a920080eb004c2c786552ea63e2202fc01301190156009844d00a9016e00980470719015601291ba80a7011c00980351e1a3bfc795844d1e86163c77586531e7e010c136404d800e040a01ac04d00a6001c0aa8029002a00d2029c05300aa004c2778ee480ab001c20a800505f6040c2af4053802a481a026c007008e013490e923324520f3c909404d800e00a40028f211e6e3cbc1e78f16806701bcada95b707de1184a558d3f00bd00be0aa801520020724309901a80573cdc79286510cde200479a40238426014a00fc51b02de528c0f683c72bfe52aa00cc30d002f01cc12a4011800e00a46fd828f0dbe081468b82cb2a7201fa006c0132d89001e0038013002d001e0088007001a00646719194803300440068dc88023003400380190022485200cc00d000e1934015400d8066008c00f8019000e00bc1a9800d072500be0198023003e0134017800700320e4a019c01903aa00bc019404f80ea110a017c6dd075a00ba00cc65d0dd602443cb8055009e19040278159000e0064138404f80aa0b0c32e8797009d015632e875480a752a4026865d056e57f41a54049801201da019c0070c4100ae0589212802f001c30d40118c9a004c917800780920dd400b800700320122003c055000e06c40158017027600cc00892350dd60914029819d04ce0c345fd40078cd2001c223869b0962109a003c017048a01540038011005604ec1338033246a014e09d83cb027606d432a87492279001e02d80070022005c375803300a619a4024828f097a1d14060405b8092005c35e81c1031e5e6c2764055802e0024015813b05b5014e1db83bd068e543a024c017005604ec375880b06dd00ae04580070056481a01bc33100b500ce06480168057005c375880a802f00ac0198017006e004432e81a6806700cc01bc02b000e0dd42aa4035800a3bf2019c01700560ae40088375006d00ae00b8049005600cc03d801306de007c35e866905fe169c31e402b8056004c017836e8057005c02480bf05b600ac00891f72dce47e2019c01f2aba025c35e8032802f012400b83750b99005e01a8007002e4832024c00701d608a406380eb08960dec0088048807b5afc1fa92fe8023004433386e7007a1924009865d06dd004602985b1293a1e1c0084053805e00f60398007007a015422a8053231a) (ReplayFast.packedGroup 6 0x79c0358461006e015c0258025000a5874b5c40378302357a01ac007007500be9ae800c803706c40cd800c8033001c01296ed060658fcb16400f8042002c007401183ea0032007c00700220bac843800d0042004c00880190036011401a800f005e009431080370d42198420082d30db201e40c080d30632032c33f81230a12336c8094037801a003c39285151c1600fca27838a805f00d40228041006e010c02280350032010401b841500123edc026802f003e0a84b368d3325bd013600c97430246458a021c00d007e006201bc00d0032105497180091f7a06ec21d8d4d2bbe00ba01ac045006a006401b8025031601040214037806e10040c18f16806f006400280371e3a02ac78f401b8042004c008801b008b00d4313401b8036004c008804521f600446f986a0808b198431b80cf008a05ac0b794a107de02f4284851707d60092022c2a10175010e78f80378aa6003201ac00d006e006401a9089007e423c05c80091ea500d601b8035000a066402195df004a15ac6ac92d903320e946af4043833200640a38043004a101405b80070cc606641948209043653a40bd869f25cd010e2b58cda806f001c0068019259e00247d986290296051a01ac1cb0c410066347801900a6188200cc6270d1e002400692d71f6a179c1768a4125ba00648b040118042004c008801b000e017401b80250086002c02681b101120114b06803507b614540278e4d00a1013e00692870606132c9c180ae806b001c04481fb001e08140ad80dd025e0b2401a816d064e013a026c00900ba02140068037001e0094206805d038a010c022960d07b2066c02c81ed009a242a02ec009006e00940058043008a0f641ed8e0b08c2017402f86610332014202fc007006e0094021908d0ad63eec1818123040a019c943405d9c9a01cc333908d25923eec8b3842b020a03ca022c00d006e009402181b90cd2094c02292db0cc239340d3404d83ae076c0a68165004e43ea022c00f294e066496d401b8036008201bc037040a120c34b4037801a198c241927d006e01cc26592ca806f0034241927d0cc6020c8b940118042004c0038011082a002c00480371c9a010c06291610b225d0c01293750605010e00392cc806f001c0088037040a4b3496e9161000e003420a913b148607b4ba3814f0dea05b4164805f2a06056a01bc0050022002c0048015000e0b9c20a913b006e457c84293631f6500de00a800d05ce00dc7d38081229d00de0038015006e0d2417384150b8244ec0208025081a33347da80431d721c0c7694043801a02040df4037802a001c00682e725aa45a40408fbc802300340398011006e0c3403281c500da01d40229288806f00440398005001200dc130804d038a048c003800d04c24b740308042806f00440398005001200dc0ed815302de01940e2806d00ea3c7c7de805d2956118423483ef1cce009203ac2a500bd01b6003800d24fe0ae496a406582460034003806524fe4b5487c831b1cea132c33092d280cb4b74030d0fb0b1e540c02fc4050049014600692dd09964a0201bc009001600dc15b8d5f00a1016e6aa800c80a304bc0284037800e02240e64011806e017c20a8009006e0ca400594e702a60adc193809b006a191c008821d1b22045c34e8df10d3100460038415001200dc19494e702a6001415b832704ae505404d8647006a01cc0cc80110252016c34c82d50f4a16e4080405b800e511403584612bbe1c6401240378652053c14380371b0e0d2a028c0f9043900de1619227006d01360068007009a009496e82a50085013602692891e3e3ef412582a1003d01360068007080a010e1cb927e8083072400640138042035401080130c9a01049178013244a004c02184370b41010e003922900a256fc91a80732285010601080130c9a48bc009862b0906001c0128669002648a40028ef307ea5434a1383d88043001c01080292325008600391e9004201048e08483000e010401091c1036601ec01281410af2540c09690c6808300340038041008e0f840d9807b025a433a020d1df004300840de800d008e0c6404e4021800e00340448047008200840a481428043001c0068041008e0224021864d004247f42df8024808700348e691c7063601b2020c0730c35008603d970f0246086200ac195001b003400a80130082013402d8043004201848e080652d364732030c007001a0054009802103f9013602680218ca6008402092d880430034b818020809b001c0068015002601ec02091c3226605d402684b3004a47048e6858f2a06048c86340438086024c00640218042016e003804125990086020804300b601d4940800d0ce2001c006801505560224010820f004a14546ba405b80b601d400680150386004c03d8043008201fc0128483034a01841c082e080ff003400a801300f601fc045800d08960052045c00d002a070c0218041200e4a24152927c80ff18bc006405b801a0054009804300b601d410580f480eb010496d405b801a00540e1804100b600949ba92c920320a94974405b800e003400a801300f6010c0d2805b00c202241cd406180860104006801524fa030c789405b808601041c092868087001c02181af011e0032021c061001901060068043008201fc03a8015048a004c0aa865500f6016c00182fb000e0054009844d0ce2))) (q (ReplayFast.packedGroup 5 0x44013800d000e198c2658429263d00760038f2e8023004400dc1c5095100460038663000a004400d819905920814004821b0c76538c23084830ca20904989401b8906003400e80110036007c271800900e6198c26285092b6e118426593171b563f6a00ec0110036007c002801c803f01cc0059079001a198c26590b48037002c00d84830cc6411c9ac909e8037001400d801d8012138c33184c51e163eac2848032803700342718663001201e426283190a123b540198f7480230024241800b000a5ae403b86630066142426284e3213e004485740158006003c0108013000a005400d81c709525ae400f80768037006c00a84a902de009400296b907ea52ac024401b800e006a00ac007002a060400dc08902d5005600d8015000e02240b3821300aa008a00ac01b0016005401280072946199424195610426008c10494e700120a543d096e100721a7200ac01b038a202c36d800d002a001c04483d51bf6001400e80dd006a132c03c807101ee4c8a00ec0070cca02241ea8dfb00160014a7382b700120a543d086990d3a1b44216801d1b525b8426b9535007257441e9960707ea529c0658f2f1d7e00ac04a8ec88037006c0b781c5000a002432896bf1fae52ac00f803c8033002c00c401b8a36002c0b586610031000e0098021001e52a400582a10006098400d828f052a00dc02195f700f9010e01280430496009a021c24b20f207e49524037806e000c00d829500ae198ca66401b800600dc00d82c305920a1c02b82b70096009401fc0072dda5c3c0ad401b803617ca013c0072531006e00182a12e41000e001801b02c6054a00dc01b1b02009c01f82cf05a60b2400182a10012002c02195a5008a189c017867e808b00543d0938303520d243238377023613f2021c03f00360b2415086510be600bc8bd403f8246006e00182a1001200dc002800b0722054c0bf8161003600fc0cc871b008500fe00283910006054c0b182a1006e002c16c803f009a01140038637222e40e4408866909c6448ca14910e809b001cb5c8f2f1d7e204433484e31e7250a47924045801a193405d9079215e500440890b480875afc0ad80bb2d5d00fe006803705b2058c40094df0ca217cc2659334803704ccb2486310465000e01b80030722539a001c03f06e6000c00d82c905a6188400a82a103521b6c326862706e2093a020c0071f9d006e0d8805b007e0d941da8037029a1a1a001c03f0246000c1da8037003607b40a6976e8007001c01b800b000a00fc1b2812301ca0efc1da824503321c6c12e85030c8a05340b4806900c60f8c2ae840d2c7e041c001403f802a00dc02b80090fee) (q (ReplayFast.packedGroup 3 0xa8400e80251caa001494c800d000e5004127802f061a4c3499191750012005a002c00d004a0a84b0683cf000a5004017801f0cc20b4c36c910f1b1e18da00fd6d322fa01cc99b4005800a4a9400382d3007500760038025000a0fd41e68da91e5e001401283f5079e3cdc330802a803300fc169800706060f3cb7640118022066400c4011801a066414783a501a248b2005c0210026003c00180150016004400480408017001c0088563000e002c00890a7000e002c0028011003a071403780310542007c37684e90a0659b401380070cc6066416481d9043618ec04388c9019e445a00fc0070022007c102931e803f) (ReplayFast.packedGroup 2 0x28001000619547da8007001100160068005000600b42778002800f00340038003000a0dac123814502b900260068007000a17440014007800a011c0064005800a0a7c0014005800a001c0144005827e000e0108013001e000c00a800b004a004400c801b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36675 : (runProg 6 (evenMask 217) (s36675,get4 s36675 0) p36675).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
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
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 17] [63] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 60] [63] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 53] [63] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h52 h66 h79 h98 h116 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u15 := (R u79 Z724 79)
  have u32 := Z1625
  have u96 := Z1626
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
  have u55 := (R u119 Z2787 119)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u80 := (R u112 (R u96 (R u79 Z813 79) 96) 112)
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
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u182 := (R Z3810 u194 194)
  have u187 := (R Z3852 u196 196)
  have u189 := (R Z3869 u198 198)
  have good : Claims4 f s36675 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z3452,(R Z7108 u98 98),(R u66 (R u65 Z62 65) 66)⟩,⟨Z1180,Z5011,Z7566,Z1180⟩,⟨(R Z1843 u52 52),Z5535,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2430 112),(R (R Z6425 u52 52) u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z389,Z3827,(R Z7248 u98 98),Z389⟩,⟨Z1335,Z5118,(R (R (R Z7691 u52 52) u98 98) u116 116),Z1335⟩,⟨Z2014,Z5646,Z2014,Z2014⟩,⟨Z2749,(R (R Z6668 u52 52) u116 116),Z2749,Z2749⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4797,(R Z7360 u98 98),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1451 96),Z5342,(R (R Z7785 u52 52) u116 116),(R u96 Z1451 96)⟩,⟨Z2185,Z5760,Z2185,Z2185⟩,⟨Z2984,Z6828,Z2984,Z2984⟩⟩,⟨⟨Z1017,Z4920,Z7480,Z1017⟩,⟨(R u32 Z1577 32),Z5438,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2303,Z6048,Z2303,Z2303⟩,⟨Z3154,Z6950,Z3154,Z3154⟩⟩⟩,⟨⟨⟨(R u66 Z180 66),Z3564,Z7149,(R u66 Z180 66)⟩,⟨(R u32 Z1210 32),Z5030,Z7602,(R u32 Z1210 32)⟩,⟨Z1905,Z5574,Z1905,Z1905⟩,⟨(R u48 Z2464 48),Z6500,(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨(R u66 Z496 66),Z3876,Z7267,(R u66 Z496 66)⟩,⟨Z1360,Z5141,(R (R Z7718 u52 52) u116 116),Z1360⟩,⟨(R u48 Z2041 48),Z5671,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 Z2815 119),(R (R Z6725 u52 52) u116 116),(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨(R Z723 u80 80),Z4816,(R (R Z7386 u52 52) u116 116),(R Z723 u80 80)⟩,⟨Z1489,Z5366,(R (R Z7821 u52 52) u116 116),Z1489⟩,⟨Z2210,Z5797,Z2210,Z2210⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R Z6850 u52 52) u116 116),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z1070,Z4955,Z7505,Z1070⟩,⟨(R u32 Z1630 32),Z5457,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2327,Z6175,Z2327,Z2327⟩,⟨Z3202,Z6974,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z3620,Z7187,(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1247 96),Z5053,Z7638,(R u96 Z1247 96)⟩,⟨Z1945,Z5600,Z1945,Z1945⟩,⟨(R u112 (R Z2487 u80 80) 112),(R Z6552 u98 98),(R u112 (R Z2487 u80 80) 112),(R u112 (R Z2487 u80 80) 112)⟩⟩,⟨⟨(R (R (R (R Z538 u3 3) u9 9) u15 15) u139 139),Z4740,Z7307,(R (R (R (R Z538 u3 3) u9 9) u15 15) u139 139)⟩,⟨Z1395,Z5171,(R Z7741 u98 98),Z1395⟩,⟨Z2083,Z5701,Z2083,Z2083⟩,⟨(R u119 Z2837 119),Z6762,(R u119 Z2837 119),(R u119 Z2837 119)⟩⟩,⟨⟨Z894,Z4860,Z7416,Z894⟩,⟨Z1513,Z5391,Z1513,Z1513⟩,⟨Z2236,Z5837,Z2236,Z2236⟩,⟨Z3050,Z6882,Z3050,Z3050⟩⟩,⟨⟨Z1117,Z4971,(R Z7523 u98 98),Z1117⟩,⟨(R u96 Z1651 96),Z5474,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2346,Z6237,Z2346,Z2346⟩,⟨Z3250,(R (R Z7003 u52 52) u116 116),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R (R (R (R Z326 u3 3) u5 5) u15 15) u135 135),Z3716,Z7224,(R (R (R (R Z326 u3 3) u5 5) u15 15) u135 135)⟩,⟨Z1307,Z5092,Z7666,Z1307⟩,⟨Z1977,Z5620,Z1977,Z1977⟩,⟨(R u113 Z2616 113),(R (R Z6605 u52 52) u116 116),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z600,Z4759,(R Z7333 u98 98),Z600⟩,⟨Z1413,Z5318,(R Z7761 u98 98),Z1413⟩,⟨Z2144,Z5725,Z2144,Z2144⟩,⟨(R u113 Z2930 113),Z6797,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z967,Z4903,(R (R (R Z7447 u52 52) u98 98) u116 116),Z967⟩,⟨(R u32 Z1535 32),Z5416,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2261 48),Z5872,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3115,Z6919,Z3115,Z3115⟩⟩,⟨⟨Z1142,Z4991,Z7541,Z1142⟩,⟨Z1799,Z5501,Z1799,Z1799⟩,⟨(R u112 Z2378 112),Z6357,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3337,Z7034,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3458,(R (R Z7122 u52 52) u116 116),(R u66 (R u65 Z67 65) 66)⟩,⟨(R u119 Z1187 119),Z5015,(R Z7578 u98 98),(R u119 Z1187 119)⟩,⟨(R (R Z1865 u98 98) u116 116),Z5544,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R u112 (R u79 Z2434 79) 112),Z6440,(R u112 (R u79 Z2434 79) 112),(R u112 (R u79 Z2434 79) 112)⟩⟩,⟨⟨(R Z403 u80 80),Z3831,(R Z7252 u98 98),(R Z403 u80 80)⟩,⟨Z1339,Z5122,(R Z7696 u98 98),Z1339⟩,⟨Z2018,Z5653,Z2018,Z2018⟩,⟨(R (R Z2758 u53 53) u182 182),Z6688,(R (R Z2758 u53 53) u182 182),(R (R Z2758 u53 53) u182 182)⟩⟩,⟨⟨Z692,Z4802,Z7367,Z692⟩,⟨(R u96 Z1458 96),Z5346,Z7795,(R u96 Z1458 96)⟩,⟨Z2189,Z5770,Z2189,Z2189⟩,⟨(R Z2993 u114 114),Z6832,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z1036,Z4940,Z7489,Z1036⟩,⟨(R u96 Z1600 96),Z5442,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2308,Z6065,Z2308,Z2308⟩,⟨Z3158,Z6957,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z185,Z3575,(R (R Z7160 u52 52) u116 116),Z185⟩,⟨(R u32 Z1218 32),Z5036,(R (R Z7612 u52 52) u116 116),(R u32 Z1218 32)⟩,⟨(R (R Z1922 u69 69) u97 97),Z5583,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u48 Z2469 48),Z6525,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R u66 Z500 66),Z3880,Z7273,(R u66 Z500 66)⟩,⟨Z1374,Z5150,Z7724,Z1374⟩,⟨(R u48 Z2048 48),Z5675,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 Z2820 119),Z6730,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨(R u79 Z765 79),Z4830,Z7395,(R u79 Z765 79)⟩,⟨Z1499,Z5375,Z7831,Z1499⟩,⟨Z2217,Z5805,Z2217,Z2217⟩,⟨Z3030,Z6860,Z3030,Z3030⟩⟩,⟨⟨(R Z1090 u81 81),Z4959,Z7510,(R Z1090 u81 81)⟩,⟨(R u32 Z1636 32),Z5462,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2333,(R Z6196 u98 98),Z2333,Z2333⟩,⟨Z3206,Z6985,Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z287,Z3660,Z7197,Z287⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z5075,(R Z7645 u98 98),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨Z1954,Z5606,Z1954,Z1954⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R Z6565 u98 98),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩⟩,⟨⟨(R u79 Z557 79),Z4744,Z7311,(R u79 Z557 79)⟩,⟨Z1400,Z5177,(R Z7746 u98 98),Z1400⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z5710,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R (R Z2861 u52 52) u55 55),(R (R Z6773 u52 52) u116 116),(R (R Z2861 u52 52) u55 55),(R (R Z2861 u52 52) u55 55)⟩⟩,⟨⟨(R (R (R Z904 u2 2) u17 17) u146 146),Z4870,(R Z7424 u98 98),(R (R (R Z904 u2 2) u17 17) u146 146)⟩,⟨Z1517,Z5396,Z1517,Z1517⟩,⟨Z2240,Z5845,Z2240,Z2240⟩,⟨Z3075,Z6898,Z3075,Z3075⟩⟩,⟨⟨Z1124,Z4977,(R Z7528 u98 98),Z1124⟩,⟨(R u96 (R Z1658 u80 80) 96),Z5481,(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,⟨(R u48 Z2350 48),Z6296,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3264,(R (R Z7010 u52 52) u116 116),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u79 Z346 79),Z3738,Z7231,(R u79 Z346 79)⟩,⟨Z1316,Z5096,(R (R Z7673 u52 52) u116 116),Z1316⟩,⟨Z1990,Z5626,Z1990,Z1990⟩,⟨(R u113 Z2713 113),Z6617,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z616 u80 80),Z4763,Z7340,(R Z616 u80 80)⟩,⟨(R u32 Z1420 32),Z5322,(R Z7768 u98 98),(R u32 Z1420 32)⟩,⟨Z2156,Z5736,Z2156,Z2156⟩,⟨(R u113 Z2937 113),Z6803,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z4908,(R Z7452 u98 98),(R (R Z985 u67 67) u81 81)⟩,⟨(R u96 Z1549 96),Z5421,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2275 112),Z5964,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z6930,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z1146,Z4995,(R (R Z7546 u52 52) u116 116),Z1146⟩,⟨(R (R Z1814 u67 67) u97 97),Z5508,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u112 Z2388 112),Z6365,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3393,Z7046,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3515,(R Z7130 u98 98),Z158⟩,⟨Z1191,Z5020,(R Z7590 u98 98),Z1191⟩,⟨(R Z1869 u116 116),Z5553,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u48 Z2456 48),(R Z6455 u98 98),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z471,Z3860,Z7257,Z471⟩,⟨Z1343,Z5128,Z7704,Z1343⟩,⟨(R u119 Z2022 119),Z5658,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z2774,Z6713,Z2774,Z2774⟩⟩,⟨⟨Z697,Z4806,Z7372,Z697⟩,⟨Z1477,Z5353,(R (R Z7803 u52 52) u116 116),Z1477⟩,⟨Z2200,Z5778,Z2200,Z2200⟩,⟨(R Z2998 u114 114),(R Z6839 u98 98),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z1040 u116 116),Z4944,Z7494,(R Z1040 u116 116)⟩,⟨(R u96 (R u79 Z1604 79) 96),Z5446,(R u96 (R u79 Z1604 79) 96),(R u96 (R u79 Z1604 79) 96)⟩,⟨Z2313,(R (R Z6080 u52 52) u116 116),Z2313,Z2313⟩,⟨Z3182,Z6962,Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z247,Z3593,Z7171,Z247⟩,⟨(R u96 Z1232 96),Z5041,(R (R Z7620 u52 52) u116 116),(R u96 Z1232 96)⟩,⟨Z1928,Z5589,Z1928,Z1928⟩,⟨(R u112 Z2474 112),(R Z6539 u98 98),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z504,Z3884,(R (R Z7280 u52 52) u116 116),Z504⟩,⟨Z1380,Z5156,Z7731,Z1380⟩,⟨(R u112 Z2064 112),Z5686,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u119 Z2827 119),Z6743,(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨(R (R u79 Z772 79) u80 80),Z4837,Z7400,(R (R u79 Z772 79) u80 80)⟩,⟨Z1504,Z5380,(R (R Z7836 u52 52) u116 116),Z1504⟩,⟨Z2224,Z5813,Z2224,Z2224⟩,⟨Z3035,Z6868,Z3035,Z3035⟩⟩,⟨⟨Z1095,Z4963,Z7514,Z1095⟩,⟨(R u32 Z1640 32),Z5466,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2338,Z6207,Z2338,Z2338⟩,⟨Z3211,(R Z6993 u98 98),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u66 Z292 66),Z3679,Z7208,(R u66 Z292 66)⟩,⟨Z1281,Z5081,(R Z7650 u98 98),Z1281⟩,⟨Z1966,Z5610,Z1966,Z1966⟩,⟨(R u50 (R u49 Z2530 49) 50),(R (R Z6577 u52 52) u116 116),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩⟩,⟨⟨Z579,Z4748,Z7315,Z579⟩,⟨Z1404,Z5189,(R Z7751 u98 98),Z1404⟩,⟨(R (R Z2133 u73 73) u97 97),Z5715,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u119 Z2869 119),Z6779,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R u66 Z926 66),Z4878,Z7435,(R u66 Z926 66)⟩,⟨(R u32 Z1521 32),Z5402,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2247 48),Z5855,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3099 u116 116),Z6906,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z1128,Z4981,Z7532,Z1128⟩,⟨(R u50 Z1729 50),Z5488,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u48 Z2360 48),Z6320,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7019,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z365,Z3760,Z7237,Z365⟩,⟨Z1324,Z5104,Z7679,Z1324⟩,⟨(R Z2001 u55 55),Z5632,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u119 (R u113 Z2720 113) 119),(R (R Z6629 u52 52) u116 116),(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨(R (R (R (R Z639 u5 5) u9 9) u15 15) u141 141),Z4785,Z7348,(R (R (R (R Z639 u5 5) u9 9) u15 15) u141 141)⟩,⟨(R u32 Z1430 32),Z5330,Z7773,(R u32 Z1430 32)⟩,⟨Z2162,Z5742,Z2162,Z2162⟩,⟨Z2958,(R Z6808 u98 98),Z2958,Z2958⟩⟩,⟨⟨Z990,Z4912,Z7460,Z990⟩,⟨(R u96 Z1559 96),Z5430,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2285 112),Z6003,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3137,(R Z6936 u98 98),Z3137,Z3137⟩⟩,⟨⟨Z1159,Z5001,Z7551,Z1159⟩,⟨Z1819,Z5514,Z1819,Z1819⟩,⟨(R u48 Z2402 48),Z6381,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3399,Z7052,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z3533,(R Z7135 u98 98),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1201,Z5024,(R Z7595 u98 98),Z1201⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z5566,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u48 Z2460 48),Z6484,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z3864,Z7263,(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨Z1354,Z5137,(R (R Z7712 u52 52) u116 116),Z1354⟩,⟨(R u48 Z2032 48),Z5665,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2782 u114 114),Z6719,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨(R Z718 u80 80),Z4810,Z7380,(R Z718 u80 80)⟩,⟨Z1483,Z5362,Z7815,Z1483⟩,⟨Z2205,Z5787,Z2205,Z2205⟩,⟨Z3009,(R Z6843 u98 98),Z3009,Z3009⟩⟩,⟨⟨(R (R (R Z1063 u5 5) u17 17) u149 149),Z4951,Z7501,(R (R (R Z1063 u5 5) u17 17) u149 149)⟩,⟨(R u96 (R u79 Z1608 79) 96),Z5453,(R u96 (R u79 Z1608 79) 96),(R u96 (R u79 Z1608 79) 96)⟩,⟨Z2318,Z6100,Z2318,Z2318⟩,⟨Z3192,Z6970,Z3192,Z3192⟩⟩⟩,⟨⟨⟨Z267,Z3616,(R (R Z7182 u52 52) u116 116),Z267⟩,⟨(R u96 Z1241 96),Z5046,Z7634,(R u96 Z1241 96)⟩,⟨Z1933,Z5596,Z1933,Z1933⟩,⟨(R u112 Z2479 112),(R (R (R Z6547 u52 52) u98 98) u116 116),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z522,Z4735,Z7290,Z522⟩,⟨Z1388,Z5160,(R Z7736 u98 98),Z1388⟩,⟨(R u112 Z2071 112),Z5693,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u119 Z2833 119),(R Z6754 u98 98),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4851,(R (R Z7405 u52 52) u116 116),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1509,Z5384,Z7846,Z1509⟩,⟨Z2229,Z5822,Z2229,Z2229⟩,⟨Z3046,(R (R Z6873 u52 52) u116 116),Z3046,Z3046⟩⟩,⟨⟨Z1103,Z4967,Z7519,Z1103⟩,⟨(R u96 Z1645 96),Z5470,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2342,Z6221,Z2342,Z2342⟩,⟨(R Z3235 u55 55),(R Z6998 u98 98),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨Z310,Z3688,Z7218,Z310⟩,⟨(R Z1302 u81 81),Z5087,Z7655,(R Z1302 u81 81)⟩,⟨(R Z1973 u98 98),Z5616,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u119 (R u113 Z2612 113) 119),Z6592,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨Z590,Z4753,(R Z7322 u98 98),Z590⟩,⟨Z1409,Z5314,(R (R (R Z7756 u52 52) u98 98) u116 116),Z1409⟩,⟨Z2138,Z5719,Z2138,Z2138⟩,⟨(R u113 Z2921 113),Z6792,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R Z957 u3 3) u17 17) u147 147),Z4888,Z7443,(R (R (R Z957 u3 3) u17 17) u147 147)⟩,⟨(R u32 Z1531 32),Z5407,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2254 48),Z5865,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3104 u116 116),(R (R Z6911 u52 52) u116 116),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z1137,Z4985,Z7537,Z1137⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z5494,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u48 Z2364 48),Z6340,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7025 u52 52) u116 116),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z378,Z3764,(R (R Z7242 u52 52) u116 116),Z378⟩,⟨Z1329,Z5114,Z7687,Z1329⟩,⟨Z2007,Z5638,Z2007,Z2007⟩,⟨Z2734,Z6649,Z2734,Z2734⟩⟩,⟨⟨(R u79 Z647 79),Z4791,(R Z7355 u98 98),(R u79 Z647 79)⟩,⟨(R u96 Z1444 96),Z5334,Z7779,(R u96 Z1444 96)⟩,⟨Z2169,Z5751,Z2169,Z2169⟩,⟨(R u50 Z2966 50),Z6820,(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨Z1010,Z4916,(R (R Z7474 u52 52) u116 116),Z1010⟩,⟨Z1572,Z5434,Z1572,Z1572⟩,⟨Z2295,Z6035,Z2295,Z2295⟩,⟨Z3141,Z6945,Z3141,Z3141⟩⟩,⟨⟨(R Z1173 u55 55),Z5005,(R (R Z7556 u52 52) u116 116),(R Z1173 u55 55)⟩,⟨Z1827,Z5520,Z1827,Z1827⟩,⟨(R u48 Z2407 48),Z6400,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3436,(R Z7072 u98 98),Z3436,Z3436⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3454,(R (R Z7112 u52 52) u116 116),(R u66 (R u65 Z63 65) 66)⟩,⟨(R u119 Z1181 119),Z5012,(R Z7568 u98 98),(R u119 Z1181 119)⟩,⟨(R Z1844 u52 52),Z5537,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 (R u79 Z2431 79) 112),(R (R Z6427 u52 52) u116 116),(R u112 (R u79 Z2431 79) 112),(R u112 (R u79 Z2431 79) 112)⟩⟩,⟨⟨Z391,Z3828,(R Z7249 u98 98),Z391⟩,⟨Z1336,Z5119,(R Z7692 u98 98),Z1336⟩,⟨(R u119 Z2015 119),Z5649,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2750,(R (R Z6672 u52 52) u116 116),Z2750,Z2750⟩⟩,⟨⟨Z671,Z4798,(R Z7361 u98 98),Z671⟩,⟨(R u96 Z1452 96),Z5343,(R (R Z7786 u52 52) u116 116),(R u96 Z1452 96)⟩,⟨(R Z2186 u98 98),Z5767,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2985,(R Z6829 u98 98),Z2985,Z2985⟩⟩,⟨⟨Z1018,Z4937,Z7482,Z1018⟩,⟨(R u32 Z1579 32),Z5439,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2304,(R Z6061 u98 98),Z2304,Z2304⟩,⟨Z3155,Z6951,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u66 Z181 66),Z3566,(R (R Z7152 u52 52) u116 116),(R u66 Z181 66)⟩,⟨(R u32 Z1212 32),Z5032,Z7605,(R u32 Z1212 32)⟩,⟨(R Z1918 u97 97),Z5575,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u48 Z2465 48),(R (R Z6509 u52 52) u116 116),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z497,Z3877,Z7269,Z497⟩,⟨Z1362,Z5143,(R (R Z7720 u52 52) u116 116),Z1362⟩,⟨(R u48 Z2044 48),Z5672,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u119 Z2816 119),Z6726,(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨(R u79 Z761 79),Z4819,(R (R Z7387 u52 52) u116 116),(R u79 Z761 79)⟩,⟨Z1490,Z5372,(R (R Z7822 u52 52) u116 116),Z1490⟩,⟨Z2211,Z5800,Z2211,Z2211⟩,⟨Z3026,Z6851,Z3026,Z3026⟩⟩,⟨⟨Z1077,Z4956,(R (R Z7506 u52 52) u116 116),Z1077⟩,⟨(R u32 Z1632 32),Z5458,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2328,Z6180,Z2328,Z2328⟩,⟨Z3203,(R (R Z6976 u52 52) u116 116),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u66 Z284 66),Z3654,(R Z7192 u98 98),(R u66 Z284 66)⟩,⟨Z1250,Z5055,Z7641,Z1250⟩,⟨Z1948,Z5601,Z1948,Z1948⟩,⟨(R u113 Z2511 113),(R Z6557 u98 98),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u79 Z544 79),Z4741,Z7308,(R u79 Z544 79)⟩,⟨Z1397,Z5172,(R (R (R Z7742 u52 52) u98 98) u116 116),Z1397⟩,⟨Z2084,Z5704,Z2084,Z2084⟩,⟨(R u119 Z2838 119),Z6763,(R u119 Z2838 119),(R u119 Z2838 119)⟩⟩,⟨⟨(R u50 Z896 50),Z4861,(R (R Z7417 u52 52) u116 116),(R u50 Z896 50)⟩,⟨Z1514,Z5392,Z1514,Z1514⟩,⟨Z2237,Z5838,Z2237,Z2237⟩,⟨Z3051,Z6883,Z3051,Z3051⟩⟩,⟨⟨Z1119,Z4972,(R Z7524 u98 98),Z1119⟩,⟨(R u96 Z1652 96),Z5475,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2347,(R (R Z6269 u52 52) u116 116),Z2347,Z2347⟩,⟨(R u119 Z3251 119),Z7004,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩,⟨⟨⟨(R u79 Z334 79),Z3719,(R Z7228 u98 98),(R u79 Z334 79)⟩,⟨Z1310,Z5093,(R (R Z7667 u52 52) u116 116),Z1310⟩,⟨Z1978,Z5623,Z1978,Z1978⟩,⟨(R u113 Z2617 113),(R (R Z6608 u52 52) u116 116),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z605,Z4760,Z7335,Z605⟩,⟨(R u32 Z1414 32),Z5319,(R Z7762 u98 98),(R u32 Z1414 32)⟩,⟨Z2145,Z5731,Z2145,Z2145⟩,⟨(R u113 Z2933 113),Z6799,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z971,Z4905,(R Z7448 u98 98),Z971⟩,⟨(R u96 Z1546 96),Z5417,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2269 112),Z5942,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3121,(R Z6922 u98 98),Z3121,Z3121⟩⟩,⟨⟨Z1143,Z4992,Z7543,Z1143⟩,⟨Z1808,Z5502,Z1808,Z1808⟩,⟨(R u112 Z2385 112),Z6359,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3339,Z7035,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3509,Z7123,(R u66 (R u65 Z69 65) 66)⟩,⟨Z1188,Z5016,Z7579,Z1188⟩,⟨(R Z1866 u98 98),Z5547,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u112 Z2435 112),Z6444,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R Z404 u80 80),Z3832,(R Z7254 u98 98),(R Z404 u80 80)⟩,⟨Z1340,Z5125,Z7697,Z1340⟩,⟨(R u119 Z2019 119),Z5654,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2762,Z6701,Z2762,Z2762⟩⟩,⟨⟨Z693,Z4803,Z7368,Z693⟩,⟨Z1463,Z5347,Z7796,Z1463⟩,⟨Z2191,Z5772,Z2191,Z2191⟩,⟨(R Z2994 u114 114),(R (R Z6833 u52 52) u116 116),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z1037 u116 116),Z4941,Z7490,(R Z1037 u116 116)⟩,⟨(R u96 (R u79 Z1601 79) 96),Z5443,(R u96 (R u79 Z1601 79) 96),(R u96 (R u79 Z1601 79) 96)⟩,⟨Z2309,Z6073,Z2309,Z2309⟩,⟨Z3179,Z6958,Z3179,Z3179⟩⟩⟩,⟨⟨⟨Z186,Z3579,(R (R Z7161 u52 52) u116 116),Z186⟩,⟨(R u32 Z1219 32),Z5037,Z7615,(R u32 Z1219 32)⟩,⟨(R (R Z1923 u69 69) u97 97),Z5585,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u48 Z2471 48),Z6532,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z501,Z3881,Z7275,Z501⟩,⟨Z1375,Z5151,Z7725,Z1375⟩,⟨(R u48 Z2050 48),Z5678,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u119 Z2821 119),(R Z6738 u98 98),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R u79 Z767 79),Z4831,Z7396,(R u79 Z767 79)⟩,⟨Z1500,Z5376,Z7832,Z1500⟩,⟨Z2218,Z5806,Z2218,Z2218⟩,⟨Z3031,Z6861,Z3031,Z3031⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z4960,Z7511,(R (R Z1091 u69 69) u81 81)⟩,⟨(R u32 Z1637 32),Z5463,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2334,Z6197,Z2334,Z2334⟩,⟨Z3207,(R (R Z6986 u52 52) u116 116),Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z289,Z3672,Z7199,Z289⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5078,(R (R (R Z7646 u52 52) u98 98) u116 116),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z1958,Z5607,Z1958,Z1958⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z6567 u98 98),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4745,Z7312,(R (R Z562 u67 67) u73 73)⟩,⟨Z1401,Z5181,(R Z7747 u98 98),Z1401⟩,⟨Z2110,Z5711,Z2110,Z2110⟩,⟨(R Z2864 u55 55),Z6774,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z920,Z4871,(R (R Z7428 u52 52) u116 116),Z920⟩,⟨Z1518,Z5397,Z1518,Z1518⟩,⟨Z2241,Z5846,Z2241,Z2241⟩,⟨(R Z3077 u52 52),Z6900,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z1125,Z4978,(R Z7529 u98 98),Z1125⟩,⟨Z1723,Z5482,Z1723,Z1723⟩,⟨(R u48 Z2351 48),Z6304,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7011,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z3739,(R (R Z7232 u52 52) u116 116),(R (R Z349 u67 67) u69 69)⟩,⟨Z1317,Z5097,(R (R Z7675 u52 52) u116 116),Z1317⟩,⟨Z1995,Z5627,Z1995,Z1995⟩,⟨(R u113 Z2714 113),Z6619,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z617 u80 80),Z4765,(R Z7343 u98 98),(R Z617 u80 80)⟩,⟨(R u32 Z1424 32),Z5326,Z7769,(R u32 Z1424 32)⟩,⟨Z2157,Z5737,Z2157,Z2157⟩,⟨(R u113 Z2939 113),Z6804,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z4909,(R (R Z7455 u52 52) u116 116),(R (R Z986 u67 67) u81 81)⟩,⟨(R u96 Z1556 96),Z5422,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2279 112),Z5975,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3132,Z6933,Z3132,Z3132⟩⟩,⟨⟨Z1147,Z4996,Z7547,Z1147⟩,⟨(R (R Z1815 u67 67) u97 97),Z5511,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u112 Z2389 112),Z6373,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3394,(R (R Z7047 u52 52) u116 116),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3528,(R (R (R Z7131 u52 52) u98 98) u116 116),Z159⟩,⟨(R u119 Z1192 119),Z5021,(R (R (R Z7591 u52 52) u98 98) u116 116),(R u119 Z1192 119)⟩,⟨(R (R Z1870 u98 98) u116 116),Z5554,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R u48 Z2457 48),(R (R Z6469 u52 52) u116 116),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z472,Z3861,(R (R Z7259 u52 52) u116 116),Z472⟩,⟨Z1348,Z5129,(R (R Z7706 u52 52) u116 116),Z1348⟩,⟨(R u119 Z2023 119),Z5661,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2775,Z6714,Z2775,Z2775⟩⟩,⟨⟨Z702,Z4807,Z7374,Z702⟩,⟨Z1480,Z5354,(R (R Z7805 u52 52) u116 116),Z1480⟩,⟨Z2201,Z5781,Z2201,Z2201⟩,⟨Z2999,(R Z6840 u98 98),Z2999,Z2999⟩⟩,⟨⟨(R Z1041 u116 116),Z4945,(R (R Z7495 u52 52) u116 116),(R Z1041 u116 116)⟩,⟨(R u96 Z1605 96),Z5447,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2314,Z6081,Z2314,Z2314⟩,⟨Z3184,Z6963,Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z261,Z3596,(R Z7178 u98 98),Z261⟩,⟨(R u96 Z1235 96),Z5042,(R (R Z7621 u52 52) u116 116),(R u96 Z1235 96)⟩,⟨Z1929,Z5590,Z1929,Z1929⟩,⟨(R u112 Z2475 112),(R Z6541 u98 98),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R u66 Z505 66),Z3885,(R (R Z7281 u52 52) u116 116),(R u66 Z505 66)⟩,⟨Z1382,Z5157,(R Z7733 u98 98),Z1382⟩,⟨(R u112 Z2065 112),Z5687,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u119 Z2828 119),Z6745,(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨(R (R u79 Z773 79) u80 80),Z4840,(R Z7401 u98 98),(R (R u79 Z773 79) u80 80)⟩,⟨Z1505,Z5381,(R (R Z7840 u52 52) u116 116),Z1505⟩,⟨Z2225,Z5815,Z2225,Z2225⟩,⟨Z3037,(R (R Z6869 u52 52) u116 116),Z3037,Z3037⟩⟩,⟨⟨Z1098,Z4964,Z7515,Z1098⟩,⟨(R u32 Z1642 32),Z5467,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2339,(R (R Z6209 u52 52) u116 116),Z2339,Z2339⟩,⟨Z3223,(R Z6994 u98 98),Z3223,Z3223⟩⟩⟩,⟨⟨⟨Z293,Z3680,(R (R Z7209 u52 52) u116 116),Z293⟩,⟨Z1287,Z5082,(R Z7651 u98 98),Z1287⟩,⟨Z1970,Z5611,Z1970,Z1970⟩,⟨(R u50 (R u49 Z2531 49) 50),(R (R Z6580 u52 52) u116 116),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨Z581,Z4749,Z7317,Z581⟩,⟨Z1406,Z5191,(R Z7752 u98 98),Z1406⟩,⟨(R (R Z2134 u73 73) u97 97),Z5716,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R u119 Z2870 119),(R Z6783 u98 98),(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4883,(R (R Z7438 u52 52) u116 116),(R (R Z931 u81 81) u114 114)⟩,⟨(R u32 Z1522 32),Z5403,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2248 48),Z5856,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3100 u116 116),(R Z6907 u98 98),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z1130,Z4982,(R (R Z7533 u52 52) u116 116),Z1130⟩,⟨(R (R (R Z1734 u2 2) u33 33) u162 162),Z5489,(R (R (R Z1734 u2 2) u33 33) u162 162),(R (R (R Z1734 u2 2) u33 33) u162 162)⟩,⟨(R u48 Z2361 48),Z6324,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7021,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z366,Z3761,(R Z7238 u98 98),Z366⟩,⟨Z1325,Z5105,Z7680,Z1325⟩,⟨(R Z2002 u55 55),Z5633,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u113 Z2724 113),(R (R Z6632 u52 52) u116 116),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R (R (R (R Z640 u5 5) u9 9) u15 15) u141 141),Z4786,Z7352,(R (R (R (R Z640 u5 5) u9 9) u15 15) u141 141)⟩,⟨(R u32 Z1431 32),Z5331,Z7775,(R u32 Z1431 32)⟩,⟨Z2165,Z5743,Z2165,Z2165⟩,⟨Z2959,(R (R Z6812 u52 52) u116 116),Z2959,Z2959⟩⟩,⟨⟨Z992,Z4913,(R (R Z7462 u52 52) u116 116),Z992⟩,⟨(R u96 Z1560 96),Z5431,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2286 112),(R (R Z6005 u52 52) u116 116),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3138,Z6939,Z3138,Z3138⟩⟩,⟨⟨Z1160,Z5002,(R (R Z7552 u52 52) u116 116),Z1160⟩,⟨Z1820,Z5515,Z1820,Z1820⟩,⟨(R u48 Z2403 48),Z6384,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3432,(R Z7058 u98 98),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z3536,(R Z7136 u98 98),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨(R u32 Z1203 32),Z5027,Z7598,(R u32 Z1203 32)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z5567,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u48 Z2461 48),Z6492,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z3873,Z7264,(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨Z1355,Z5138,Z7715,Z1355⟩,⟨(R u48 Z2035 48),Z5666,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2783 u114 114),Z6720,(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨(R Z719 u80 80),Z4811,Z7382,(R Z719 u80 80)⟩,⟨Z1484,Z5363,Z7816,Z1484⟩,⟨Z2206,Z5788,Z2206,Z2206⟩,⟨Z3018,(R Z6845 u98 98),Z3018,Z3018⟩⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z4952,(R Z7502 u98 98),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u32 Z1627 32),Z5454,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2319,(R (R Z6148 u52 52) u116 116),Z2319,Z2319⟩,⟨Z3193,Z6971,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z3617,Z7183,(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1242 96),Z5049,Z7635,(R u96 Z1242 96)⟩,⟨Z1934,Z5597,Z1934,Z1934⟩,⟨(R u112 Z2481 112),(R (R (R Z6548 u52 52) u98 98) u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R (R (R (R Z533 u3 3) u9 9) u15 15) u139 139),Z4736,Z7291,(R (R (R (R Z533 u3 3) u9 9) u15 15) u139 139)⟩,⟨Z1389,Z5163,(R Z7738 u98 98),Z1389⟩,⟨(R u112 Z2073 112),Z5696,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u119 Z2834 119),Z6755,(R u119 Z2834 119),(R u119 Z2834 119)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4852,Z7410,(R u48 (R u32 Z796 32) 48)⟩,⟨Z1510,Z5385,Z7847,Z1510⟩,⟨Z2230,Z5826,Z2230,Z2230⟩,⟨Z3047,Z6875,Z3047,Z3047⟩⟩,⟨⟨Z1105,Z4968,Z7520,Z1105⟩,⟨(R u96 Z1647 96),Z5471,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2343,Z6224,Z2343,Z2343⟩,⟨(R Z3236 u55 55),(R Z6999 u98 98),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z321 u3 3) u5 5) u15 15) u135 135),Z3708,Z7220,(R (R (R (R Z321 u3 3) u5 5) u15 15) u135 135)⟩,⟨(R (R Z1304 u73 73) u81 81),Z5089,Z7657,(R (R Z1304 u73 73) u81 81)⟩,⟨Z1974,Z5617,Z1974,Z1974⟩,⟨(R u119 (R u113 Z2613 113) 119),Z6597,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨Z591,Z4755,(R (R Z7326 u52 52) u116 116),Z591⟩,⟨Z1410,Z5315,(R (R (R Z7757 u52 52) u98 98) u116 116),Z1410⟩,⟨Z2140,Z5720,Z2140,Z2140⟩,⟨(R u113 Z2924 113),Z6793,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z4897,(R Z7444 u98 98),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u32 Z1532 32),Z5411,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2255 48),Z5868,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3105,Z6914,Z3105,Z3105⟩⟩,⟨⟨Z1139,Z4986,Z7538,Z1139⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z5497,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2375 112),Z6348,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3331,(R (R Z7026 u52 52) u116 116),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z379,Z3782,Z7245,Z379⟩,⟨Z1330,Z5115,(R Z7688 u98 98),Z1330⟩,⟨(R u119 Z2009 119),Z5641,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u50 Z2745 50),Z6652,(R u50 Z2745 50),(R u50 Z2745 50)⟩⟩,⟨⟨(R u79 Z648 79),Z4792,(R (R (R Z7356 u52 52) u98 98) u116 116),(R u79 Z648 79)⟩,⟨(R u96 Z1445 96),Z5335,Z7780,(R u96 Z1445 96)⟩,⟨Z2172,Z5752,Z2172,Z2172⟩,⟨Z2973,Z6821,Z2973,Z2973⟩⟩,⟨⟨(R Z1014 u52 52),Z4917,(R (R Z7476 u52 52) u116 116),(R Z1014 u52 52)⟩,⟨(R u32 Z1573 32),Z5435,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2300,Z6036,Z2300,Z2300⟩,⟨Z3147,Z6946,Z3147,Z3147⟩⟩,⟨⟨Z1175,Z5006,Z7559,Z1175⟩,⟨Z1831,Z5526,Z1831,Z1831⟩,⟨(R u48 Z2409 48),Z6408,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3437,(R (R Z7076 u52 52) u116 116),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3455,Z7115,(R u66 (R u65 Z64 65) 66)⟩,⟨(R u119 Z1184 119),Z5013,Z7569,(R u119 Z1184 119)⟩,⟨Z1851,Z5542,Z1851,Z1851⟩,⟨(R u112 Z2432 112),(R (R Z6428 u52 52) u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R Z400 u80 80),Z3829,(R Z7250 u98 98),(R Z400 u80 80)⟩,⟨Z1337,Z5120,(R Z7694 u98 98),Z1337⟩,⟨Z2016,Z5651,Z2016,Z2016⟩,⟨(R u50 Z2753 50),Z6680,(R u50 Z2753 50),(R u50 Z2753 50)⟩⟩,⟨⟨Z676,Z4799,(R (R Z7364 u52 52) u116 116),Z676⟩,⟨(R u96 Z1456 96),Z5344,Z7790,(R u96 Z1456 96)⟩,⟨(R Z2187 u98 98),Z5768,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2988,Z6830,Z2988,Z2988⟩⟩,⟨⟨Z1021,Z4938,Z7486,Z1021⟩,⟨(R u32 Z1581 32),Z5440,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2306,(R Z6063 u98 98),Z2306,Z2306⟩,⟨Z3156,Z6952,Z3156,Z3156⟩⟩⟩,⟨⟨⟨(R u66 Z182 66),Z3569,Z7155,(R u66 Z182 66)⟩,⟨(R u32 Z1215 32),Z5034,(R (R Z7606 u52 52) u116 116),(R u32 Z1215 32)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5576,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u48 Z2466 48),(R (R Z6512 u52 52) u116 116),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z498,Z3878,Z7271,Z498⟩,⟨Z1364,Z5147,(R (R Z7721 u52 52) u116 116),Z1364⟩,⟨(R u48 Z2045 48),Z5673,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 Z2818 119),Z6728,(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨(R u79 Z762 79),Z4828,Z7389,(R u79 Z762 79)⟩,⟨Z1497,Z5373,Z7824,Z1497⟩,⟨Z2212,Z5801,Z2212,Z2212⟩,⟨Z3028,(R (R Z6857 u52 52) u116 116),Z3028,Z3028⟩⟩,⟨⟨Z1083,Z4957,Z7507,Z1083⟩,⟨(R u32 Z1633 32),Z5459,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2329,(R Z6193 u98 98),Z2329,Z2329⟩,⟨Z3204,Z6981,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u66 Z285 66),Z3656,Z7194,(R u66 Z285 66)⟩,⟨Z1254,Z5056,(R Z7643 u98 98),Z1254⟩,⟨Z1950,Z5602,Z1950,Z1950⟩,⟨(R u113 Z2512 113),(R Z6560 u98 98),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u79 Z545 79),Z4742,Z7309,(R u79 Z545 79)⟩,⟨Z1398,Z5173,(R Z7743 u98 98),Z1398⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z5706,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u119 Z2839 119),Z6765,(R u119 Z2839 119),(R u119 Z2839 119)⟩⟩,⟨⟨(R u50 Z898 50),Z4866,Z7418,(R u50 Z898 50)⟩,⟨Z1515,Z5393,Z1515,Z1515⟩,⟨Z2238,Z5841,Z2238,Z2238⟩,⟨Z3052,(R Z6891 u98 98),Z3052,Z3052⟩⟩,⟨⟨Z1121,Z4973,(R (R (R Z7525 u52 52) u98 98) u116 116),Z1121⟩,⟨(R u96 Z1654 96),Z5476,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2348,Z6284,Z2348,Z2348⟩,⟨(R u119 Z3252 119),Z7006,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩,⟨⟨⟨(R u79 Z335 79),Z3733,Z7229,(R u79 Z335 79)⟩,⟨Z1313,Z5094,Z7670,Z1313⟩,⟨Z1984,Z5624,Z1984,Z1984⟩,⟨(R u119 (R u113 Z2708 113) 119),Z6611,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨(R Z612 u80 80),Z4761,(R (R Z7337 u52 52) u116 116),(R Z612 u80 80)⟩,⟨(R u32 Z1418 32),Z5320,(R Z7766 u98 98),(R u32 Z1418 32)⟩,⟨Z2146,Z5732,Z2146,Z2146⟩,⟨(R u113 Z2934 113),(R (R Z6800 u52 52) u116 116),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4906,(R Z7450 u98 98),(R (R Z983 u67 67) u81 81)⟩,⟨(R u96 Z1547 96),Z5418,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2273 112),Z5956,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),Z6927,(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z1144,Z4993,Z7544,Z1144⟩,⟨(R Z1812 u97 97),Z5503,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2386 112),(R Z6361 u98 98),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3341,Z7036,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u66 Z87 66) u98 98),Z3510,(R Z7128 u98 98),(R (R u66 Z87 66) u98 98)⟩,⟨(R u119 Z1189 119),Z5017,(R (R Z7582 u52 52) u116 116),(R u119 Z1189 119)⟩,⟨(R (R Z1867 u98 98) u116 116),Z5550,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R u112 (R u79 Z2436 79) 112),Z6452,(R u112 (R u79 Z2436 79) 112),(R u112 (R u79 Z2436 79) 112)⟩⟩,⟨⟨(R Z405 u80 80),Z3858,(R Z7255 u98 98),(R Z405 u80 80)⟩,⟨Z1341,Z5126,Z7698,Z1341⟩,⟨(R u119 Z2020 119),Z5656,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2768,Z6705,Z2768,Z2768⟩⟩,⟨⟨Z694,Z4804,Z7370,Z694⟩,⟨Z1466,Z5351,(R (R Z7797 u52 52) u116 116),Z1466⟩,⟨Z2192,Z5773,Z2192,Z2192⟩,⟨(R Z2996 u114 114),Z6837,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R Z1038 u116 116),Z4942,(R Z7491 u98 98),(R Z1038 u116 116)⟩,⟨(R u96 Z1602 96),Z5444,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2310,Z6075,Z2310,Z2310⟩,⟨Z3180,Z6960,Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z187,Z3589,(R (R Z7162 u52 52) u116 116),Z187⟩,⟨(R u32 Z1221 32),Z5038,Z7617,(R u32 Z1221 32)⟩,⟨Z1924,Z5587,Z1924,Z1924⟩,⟨(R u112 Z2472 112),(R Z6533 u98 98),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R u66 Z502 66),Z3882,Z7277,(R u66 Z502 66)⟩,⟨Z1376,Z5153,Z7726,Z1376⟩,⟨(R u112 Z2058 112),Z5679,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u119 Z2822 119),Z6740,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R u79 Z768 79),Z4832,Z7397,(R u79 Z768 79)⟩,⟨Z1502,Z5377,(R (R Z7834 u52 52) u116 116),Z1502⟩,⟨Z2219,Z5809,Z2219,Z2219⟩,⟨Z3033,Z6862,Z3033,Z3033⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z4961,(R Z7512 u98 98),(R (R Z1093 u69 69) u81 81)⟩,⟨(R u32 Z1638 32),Z5464,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2335,Z6199,Z2335,Z2335⟩,⟨Z3208,Z6991,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u66 Z290 66),Z3675,Z7201,(R u66 Z290 66)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5079,(R Z7647 u98 98),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z1959,Z5608,Z1959,Z1959⟩,⟨(R u50 (R u49 Z2528 49) 50),Z6569,(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩⟩,⟨⟨Z565,Z4746,Z7313,Z565⟩,⟨Z1402,Z5182,(R (R (R Z7748 u52 52) u98 98) u116 116),Z1402⟩,⟨(R Z2130 u97 97),Z5712,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R (R Z2865 u52 52) u55 55),Z6776,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨(R u66 Z921 66),Z4875,Z7429,(R u66 Z921 66)⟩,⟨Z1519,Z5398,Z1519,Z1519⟩,⟨Z2242,Z5849,Z2242,Z2242⟩,⟨(R Z3078 u52 52),Z6902,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z1126,Z4979,(R Z7530 u98 98),Z1126⟩,⟨(R u50 Z1724 50),Z5483,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u48 Z2352 48),Z6308,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7013,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z353,Z3758,Z7233,Z353⟩,⟨Z1321,Z5101,(R (R Z7676 u52 52) u116 116),Z1321⟩,⟨(R Z1998 u55 55),Z5630,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u119 (R u113 Z2718 113) 119),Z6627,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z618,Z4767,Z7346,Z618⟩,⟨(R u32 Z1425 32),Z5327,(R (R Z7770 u52 52) u116 116),(R u32 Z1425 32)⟩,⟨Z2158,Z5738,Z2158,Z2158⟩,⟨Z2946,Z6805,Z2946,Z2946⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z4910,Z7458,(R (R Z988 u67 67) u81 81)⟩,⟨(R u96 Z1557 96),Z5423,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2280 112),(R Z5991 u98 98),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3134,Z6934,Z3134,Z3134⟩⟩,⟨⟨Z1148,Z4997,Z7549,Z1148⟩,⟨(R (R Z1817 u67 67) u97 97),Z5512,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u112 Z2390 112),(R (R Z6377 u52 52) u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3395,Z7048,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3530,(R Z7132 u98 98),Z160⟩,⟨(R u119 Z1193 119),Z5022,(R Z7592 u98 98),(R u119 Z1193 119)⟩,⟨Z1871,Z5558,Z1871,Z1871⟩,⟨(R u48 Z2458 48),(R (R Z6472 u52 52) u116 116),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z475,Z3862,Z7260,Z475⟩,⟨Z1351,Z5131,Z7710,Z1351⟩,⟨Z2025,Z5662,Z2025,Z2025⟩,⟨Z2776,Z6716,Z2776,Z2776⟩⟩,⟨⟨Z703,Z4808,Z7375,Z703⟩,⟨Z1481,Z5356,(R (R Z7806 u52 52) u116 116),Z1481⟩,⟨Z2203,Z5782,Z2203,Z2203⟩,⟨Z3005,(R Z6841 u98 98),Z3005,Z3005⟩⟩,⟨⟨Z1042,Z4946,Z7496,Z1042⟩,⟨(R u96 (R u79 Z1606 79) 96),Z5448,(R u96 (R u79 Z1606 79) 96),(R u96 (R u79 Z1606 79) 96)⟩,⟨Z2315,Z6084,Z2315,Z2315⟩,⟨Z3189,(R (R Z6965 u52 52) u116 116),Z3189,Z3189⟩⟩⟩,⟨⟨⟨Z262,Z3614,Z7180,Z262⟩,⟨(R u96 Z1236 96),Z5043,(R (R Z7622 u52 52) u116 116),(R u96 Z1236 96)⟩,⟨Z1930,Z5591,Z1930,Z1930⟩,⟨(R u112 Z2477 112),(R Z6543 u98 98),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R Z508 u73 73),Z3886,(R (R Z7282 u52 52) u116 116),(R Z508 u73 73)⟩,⟨Z1383,Z5158,(R Z7734 u98 98),Z1383⟩,⟨(R u112 Z2067 112),Z5691,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u119 Z2830 119),Z6749,(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨(R (R u79 Z774 79) u80 80),Z4848,Z7403,(R (R u79 Z774 79) u80 80)⟩,⟨Z1507,Z5382,(R (R Z7841 u52 52) u116 116),Z1507⟩,⟨Z2226,Z5816,Z2226,Z2226⟩,⟨Z3038,(R (R Z6871 u52 52) u116 116),Z3038,Z3038⟩⟩,⟨⟨Z1101,Z4965,(R (R Z7516 u52 52) u116 116),Z1101⟩,⟨(R u96 Z1643 96),Z5468,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2340,(R (R Z6212 u52 52) u116 116),Z2340,Z2340⟩,⟨(R Z3233 u55 55),(R (R (R Z6995 u52 52) u98 98) u116 116),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3684,Z7212,(R Z297 u69 69)⟩,⟨Z1293,Z5083,Z7652,Z1293⟩,⟨(R Z1971 u98 98),Z5612,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u50 (R u49 Z2532 49) 50),Z6581,(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩⟩,⟨⟨Z587,Z4750,Z7318,Z587⟩,⟨Z1407,Z5192,(R Z7753 u98 98),Z1407⟩,⟨(R (R Z2135 u73 73) u97 97),Z5717,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u119 Z2876 119),(R (R Z6787 u52 52) u116 116),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z936,Z4884,Z7439,Z936⟩,⟨(R u32 Z1523 32),Z5404,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2249 48),Z5859,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3101,Z6909,Z3101,Z3101⟩⟩,⟨⟨Z1131,Z4983,Z7534,Z1131⟩,⟨Z1765,Z5492,Z1765,Z1765⟩,⟨(R u48 Z2362 48),(R (R Z6328 u52 52) u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7022 u52 52) u116 116),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z375,Z3762,Z7240,Z375⟩,⟨Z1327,Z5106,Z7681,Z1327⟩,⟨Z2004,Z5636,Z2004,Z2004⟩,⟨(R u113 Z2725 113),Z6636,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z4789,(R Z7353 u98 98),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1432 32),Z5332,(R (R Z7776 u52 52) u116 116),(R u32 Z1432 32)⟩,⟨Z2166,Z5746,Z2166,Z2166⟩,⟨Z2962,Z6813,Z2962,Z2962⟩⟩,⟨⟨Z995,Z4914,(R (R Z7468 u52 52) u116 116),Z995⟩,⟨(R u96 Z1561 96),Z5432,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2287 112),(R (R Z6008 u52 52) u116 116),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3139,(R (R Z6940 u52 52) u116 116),Z3139,Z3139⟩⟩,⟨⟨(R Z1170 u55 55),Z5003,(R (R Z7554 u52 52) u116 116),(R Z1170 u55 55)⟩,⟨Z1822,Z5516,Z1822,Z1822⟩,⟨(R u48 Z2404 48),Z6392,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3433,(R (R Z7062 u52 52) u116 116),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 Z178 66),Z3542,(R (R Z7139 u52 52) u116 116),(R u66 Z178 66)⟩,⟨(R u32 Z1206 32),Z5028,(R (R Z7599 u52 52) u116 116),(R u32 Z1206 32)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z5570,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u48 Z2462 48),(R Z6493 u98 98),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z3874,Z7265,(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨Z1356,Z5139,Z7716,Z1356⟩,⟨(R u48 Z2038 48),Z5667,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2785 u114 114),(R Z6721 u98 98),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨(R Z720 u80 80),Z4812,(R (R Z7383 u52 52) u116 116),(R Z720 u80 80)⟩,⟨Z1485,Z5364,(R (R Z7818 u52 52) u116 116),Z1485⟩,⟨Z2207,Z5790,Z2207,Z2207⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z6846 u98 98),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z4953,Z7503,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u32 Z1628 32),Z5455,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2320,Z6149,Z2320,Z2320⟩,⟨Z3194,(R Z6972 u98 98),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z3618,Z7185,(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1244 96),Z5050,Z7636,(R u96 Z1244 96)⟩,⟨Z1937,Z5598,Z1937,Z1937⟩,⟨(R u112 Z2482 112),(R Z6549 u98 98),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R (R (R (R Z534 u3 3) u9 9) u15 15) u139 139),Z4737,(R Z7297 u98 98),(R (R (R (R Z534 u3 3) u9 9) u15 15) u139 139)⟩,⟨Z1390,Z5164,(R Z7739 u98 98),Z1390⟩,⟨(R u112 Z2074 112),Z5697,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u119 Z2835 119),Z6756,(R u119 Z2835 119),(R u119 Z2835 119)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4854,(R Z7413 u98 98),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1511,Z5389,Z7852,Z1511⟩,⟨Z2231,Z5831,Z2231,Z2231⟩,⟨Z3048,Z6876,Z3048,Z3048⟩⟩,⟨⟨Z1112,Z4969,Z7521,Z1112⟩,⟨(R u96 Z1648 96),Z5472,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2344,Z6229,Z2344,Z2344⟩,⟨(R u119 Z3248 119),(R Z7000 u98 98),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z322 u3 3) u5 5) u15 15) u135 135),Z3710,(R (R Z7221 u52 52) u116 116),(R (R (R (R Z322 u3 3) u5 5) u15 15) u135 135)⟩,⟨(R (R Z1305 u73 73) u81 81),Z5090,(R (R Z7661 u52 52) u116 116),(R (R Z1305 u73 73) u81 81)⟩,⟨(R Z1975 u98 98),Z5618,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u119 (R u113 Z2614 113) 119),Z6603,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨Z593,Z4757,Z7327,Z593⟩,⟨Z1411,Z5316,(R (R (R Z7758 u52 52) u98 98) u116 116),Z1411⟩,⟨Z2141,Z5723,Z2141,Z2141⟩,⟨(R u113 Z2927 113),Z6794,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z4900,(R Z7445 u98 98),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u32 Z1533 32),Z5413,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2259 48),Z5870,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3108,Z6916,Z3108,Z3108⟩⟩,⟨⟨Z1140,Z4989,Z7539,Z1140⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z5498,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2376 112),Z6349,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3333,Z7028,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z380,Z3783,Z7246,Z380⟩,⟨Z1331,Z5116,(R Z7689 u98 98),Z1331⟩,⟨Z2010,Z5642,Z2010,Z2010⟩,⟨(R u50 Z2746 50),(R (R Z6656 u52 52) u116 116),(R u50 Z2746 50),(R u50 Z2746 50)⟩⟩,⟨⟨Z654,Z4793,(R Z7357 u98 98),Z654⟩,⟨(R u96 Z1446 96),Z5339,(R (R Z7782 u52 52) u116 116),(R u96 Z1446 96)⟩,⟨(R Z2183 u98 98),Z5754,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2975,(R (R Z6823 u52 52) u116 116),Z2975,Z2975⟩⟩,⟨⟨(R Z1015 u52 52),Z4918,(R (R Z7477 u52 52) u116 116),(R Z1015 u52 52)⟩,⟨(R u32 Z1574 32),Z5436,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2301,Z6044,Z2301,Z2301⟩,⟨Z3152,Z6947,Z3152,Z3152⟩⟩,⟨⟨Z1177,Z5007,Z7560,Z1177⟩,⟨Z1833,Z5529,Z1833,Z1833⟩,⟨(R u112 Z2428 112),Z6416,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3439,(R (R Z7089 u52 52) u116 116),Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3456,(R Z7118 u98 98),(R u66 (R u65 Z66 65) 66)⟩,⟨Z1186,Z5014,(R (R Z7572 u52 52) u116 116),Z1186⟩,⟨Z1853,Z5543,Z1853,Z1853⟩,⟨(R u112 Z2433 112),Z6429,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R Z401 u80 80),Z3830,(R (R (R Z7251 u52 52) u98 98) u116 116),(R Z401 u80 80)⟩,⟨Z1338,Z5121,(R Z7695 u98 98),Z1338⟩,⟨(R u119 Z2017 119),Z5652,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2754,Z6685,Z2754,Z2754⟩⟩,⟨⟨Z689,Z4800,Z7365,Z689⟩,⟨(R u96 Z1457 96),Z5345,Z7794,(R u96 Z1457 96)⟩,⟨(R Z2188 u98 98),Z5769,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2991,Z6831,Z2991,Z2991⟩⟩,⟨⟨Z1023,Z4939,Z7487,Z1023⟩,⟨(R u96 Z1599 96),Z5441,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2307,(R Z6064 u98 98),Z2307,Z2307⟩,⟨Z3157,(R (R Z6953 u52 52) u116 116),Z3157,Z3157⟩⟩⟩,⟨⟨⟨Z184,Z3572,(R (R Z7158 u52 52) u116 116),Z184⟩,⟨(R u32 Z1216 32),Z5035,Z7611,(R u32 Z1216 32)⟩,⟨(R (R Z1920 u69 69) u97 97),Z5579,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u48 Z2467 48),Z6524,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R u66 Z499 66),Z3879,(R (R Z7272 u52 52) u116 116),(R u66 Z499 66)⟩,⟨Z1371,Z5149,(R (R Z7722 u52 52) u116 116),Z1371⟩,⟨(R u48 Z2047 48),Z5674,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u119 Z2819 119),Z6729,(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨(R u79 Z764 79),Z4829,Z7390,(R u79 Z764 79)⟩,⟨Z1498,Z5374,Z7830,Z1498⟩,⟨Z2214,Z5802,Z2214,Z2214⟩,⟨Z3029,Z6858,Z3029,Z3029⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z4958,Z7509,(R (R Z1089 u69 69) u81 81)⟩,⟨(R u32 Z1634 32),Z5460,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2332,(R Z6195 u98 98),Z2332,Z2332⟩,⟨Z3205,(R Z6982 u98 98),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u66 Z286 66),Z3658,(R (R Z7196 u52 52) u116 116),(R u66 Z286 66)⟩,⟨Z1255,Z5073,(R Z7644 u98 98),Z1255⟩,⟨Z1953,Z5603,Z1953,Z1953⟩,⟨(R u113 Z2515 113),(R Z6561 u98 98),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z548,Z4743,(R Z7310 u98 98),Z548⟩,⟨Z1399,Z5176,(R Z7745 u98 98),Z1399⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z5707,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z2840,Z6771,Z2840,Z2840⟩⟩,⟨⟨(R u50 Z901 50),Z4867,Z7422,(R u50 Z901 50)⟩,⟨Z1516,Z5395,Z1516,Z1516⟩,⟨Z2239,Z5842,Z2239,Z2239⟩,⟨(R Z3073 u52 52),Z6896,(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨Z1122,Z4974,(R Z7526 u98 98),Z1122⟩,⟨(R u96 Z1656 96),Z5480,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2349 48),Z6288,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3260,Z7009,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z336,Z3735,Z7230,Z336⟩,⟨Z1315,Z5095,Z7672,Z1315⟩,⟨Z1988,Z5625,Z1988,Z1988⟩,⟨(R u113 Z2712 113),Z6612,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z614 u80 80),Z4762,Z7338,(R Z614 u80 80)⟩,⟨(R u32 Z1419 32),Z5321,(R Z7767 u98 98),(R u32 Z1419 32)⟩,⟨Z2153,Z5733,Z2153,Z2153⟩,⟨(R u113 Z2936 113),Z6801,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z984 u81 81),Z4907,(R Z7451 u98 98),(R Z984 u81 81)⟩,⟨(R u96 Z1548 96),Z5420,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2274 112),Z5963,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z6929,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z1145,Z4994,Z7545,Z1145⟩,⟨(R (R Z1813 u67 67) u97 97),Z5505,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2387 112),(R Z6363 u98 98),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3392,(R Z7043 u98 98),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3512,(R Z7129 u98 98),Z141⟩,⟨(R u119 Z1190 119),Z5019,(R Z7588 u98 98),(R u119 Z1190 119)⟩,⟨(R (R Z1868 u98 98) u116 116),Z5552,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u112 (R u79 Z2437 79) 112),(R Z6453 u98 98),(R u112 (R u79 Z2437 79) 112),(R u112 (R u79 Z2437 79) 112)⟩⟩,⟨⟨Z459,Z3859,(R Z7256 u98 98),Z459⟩,⟨Z1342,Z5127,(R (R Z7699 u52 52) u116 116),Z1342⟩,⟨Z2021,Z5657,Z2021,Z2021⟩,⟨Z2770,Z6707,Z2770,Z2770⟩⟩,⟨⟨Z695,Z4805,(R (R Z7371 u52 52) u116 116),Z695⟩,⟨Z1471,Z5352,Z7800,Z1471⟩,⟨Z2197,Z5777,Z2197,Z2197⟩,⟨(R Z2997 u114 114),Z6838,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R Z1039 u116 116),Z4943,Z7492,(R Z1039 u116 116)⟩,⟨(R u96 Z1603 96),Z5445,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2312,(R (R Z6077 u52 52) u116 116),Z2312,Z2312⟩,⟨Z3181,(R Z6961 u98 98),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3591,Z7170,(R Z192 u67 67)⟩,⟨(R u96 Z1229 96),Z5040,(R (R Z7618 u52 52) u116 116),(R u96 Z1229 96)⟩,⟨Z1925,Z5588,Z1925,Z1925⟩,⟨(R u112 Z2473 112),(R Z6535 u98 98),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R u66 Z503 66),Z3883,(R (R Z7278 u52 52) u116 116),(R u66 Z503 66)⟩,⟨Z1378,Z5155,Z7730,Z1378⟩,⟨(R u112 Z2061 112),Z5685,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u119 Z2823 119),(R (R Z6742 u52 52) u116 116),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R (R u79 Z771 79) u80 80),Z4833,Z7399,(R (R u79 Z771 79) u80 80)⟩,⟨Z1503,Z5378,(R (R Z7835 u52 52) u116 116),Z1503⟩,⟨Z2223,Z5810,Z2223,Z2223⟩,⟨Z3034,(R (R Z6863 u52 52) u116 116),Z3034,Z3034⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z4962,Z7513,(R (R Z1094 u69 69) u81 81)⟩,⟨(R u32 Z1639 32),Z5465,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2336,Z6205,Z2336,Z2336⟩,⟨Z3210,(R Z6992 u98 98),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u66 Z291 66),Z3677,(R Z7205 u98 98),(R u66 Z291 66)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5080,(R Z7649 u98 98),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z1960,Z5609,Z1960,Z1960⟩,⟨(R u50 (R u49 Z2529 49) 50),Z6573,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩⟩,⟨⟨Z567,Z4747,(R (R Z7314 u52 52) u116 116),Z567⟩,⟨Z1403,Z5186,(R Z7749 u98 98),Z1403⟩,⟨(R (R Z2131 u73 73) u97 97),Z5713,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R Z2866 u52 52),Z6777,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R u66 Z923 66),Z4876,(R Z7434 u98 98),(R u66 Z923 66)⟩,⟨(R u32 Z1520 32),Z5401,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2243 48),Z5852,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3081,Z6904,Z3081,Z3081⟩⟩,⟨⟨Z1127,Z4980,Z7531,Z1127⟩,⟨(R u50 Z1726 50),Z5487,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u48 Z2359 48),(R Z6312 u98 98),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7016 u52 52) u116 116),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z354,Z3759,Z7235,Z354⟩,⟨Z1322,Z5102,(R (R Z7677 u52 52) u116 116),Z1322⟩,⟨Z1999,Z5631,Z1999,Z1999⟩,⟨(R u119 (R u113 Z2719 113) 119),Z6628,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z628,Z4784,(R (R Z7347 u52 52) u116 116),Z628⟩,⟨(R u32 Z1426 32),Z5328,Z7771,(R u32 Z1426 32)⟩,⟨Z2159,Z5741,Z2159,Z2159⟩,⟨(R u50 Z2957 50),Z6807,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z989,Z4911,Z7459,Z989⟩,⟨(R u96 Z1558 96),Z5424,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2281 112),Z6001,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3135,Z6935,Z3135,Z3135⟩⟩,⟨⟨Z1149,Z5000,Z7550,Z1149⟩,⟨Z1818,Z5513,Z1818,Z1818⟩,⟨Z2401,(R (R Z6380 u52 52) u116 116),Z2401,Z2401⟩,⟨Z3397,Z7050,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3531,(R Z7134 u98 98),Z161⟩,⟨Z1195,Z5023,(R Z7594 u98 98),Z1195⟩,⟨Z1873,Z5559,Z1873,Z1873⟩,⟨(R u48 Z2459 48),Z6476,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z478,Z3863,Z7262,Z478⟩,⟨Z1353,Z5136,Z7711,Z1353⟩,⟨Z2030,Z5663,Z2030,Z2030⟩,⟨(R Z2781 u114 114),Z6718,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z707,Z4809,(R (R Z7377 u52 52) u116 116),Z707⟩,⟨Z1482,Z5357,(R (R Z7807 u52 52) u116 116),Z1482⟩,⟨Z2204,Z5785,Z2204,Z2204⟩,⟨Z3006,(R (R (R Z6842 u52 52) u98 98) u116 116),Z3006,Z3006⟩⟩,⟨⟨Z1044,Z4948,Z7499,Z1044⟩,⟨(R u96 Z1607 96),Z5449,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2317,Z6092,Z2317,Z2317⟩,⟨Z3191,Z6966,Z3191,Z3191⟩⟩⟩,⟨⟨⟨Z263,Z3615,Z7181,Z263⟩,⟨(R u96 Z1238 96),Z5045,(R Z7633 u98 98),(R u96 Z1238 96)⟩,⟨Z1931,Z5592,Z1931,Z1931⟩,⟨(R u112 Z2478 112),(R (R (R Z6545 u52 52) u98 98) u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z512,Z4733,Z7284,Z512⟩,⟨Z1385,Z5159,(R (R (R Z7735 u52 52) u98 98) u116 116),Z1385⟩,⟨(R u112 Z2070 112),Z5692,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u119 Z2832 119),Z6750,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨(R (R u79 Z775 79) u80 80),Z4850,Z7404,(R (R u79 Z775 79) u80 80)⟩,⟨Z1508,Z5383,(R (R Z7842 u52 52) u116 116),Z1508⟩,⟨Z2228,Z5818,Z2228,Z2228⟩,⟨Z3044,(R (R Z6872 u52 52) u116 116),Z3044,Z3044⟩⟩,⟨⟨Z1102,Z4966,Z7517,Z1102⟩,⟨(R u96 Z1644 96),Z5469,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2341,Z6216,Z2341,Z2341⟩,⟨Z3234,(R Z6996 u98 98),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z300,Z3686,(R Z7217 u98 98),Z300⟩,⟨(R (R Z1301 u73 73) u81 81),Z5086,(R (R Z7654 u52 52) u116 116),(R (R Z1301 u73 73) u81 81)⟩,⟨(R Z1972 u98 98),Z5615,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R u50 Z2548 50) u52 52),Z6591,(R (R u50 Z2548 50) u52 52),(R (R u50 Z2548 50) u52 52)⟩⟩,⟨⟨Z588,Z4752,Z7319,Z588⟩,⟨Z1408,Z5313,(R (R (R Z7754 u52 52) u98 98) u116 116),Z1408⟩,⟨Z2136,Z5718,Z2136,Z2136⟩,⟨(R Z2892 u116 116),Z6790,(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z941,Z4887,Z7441,Z941⟩,⟨(R u32 Z1530 32),Z5406,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2253 48),Z5862,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3103 u116 116),Z6910,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z1134,Z4984,Z7536,Z1134⟩,⟨Z1770,Z5493,Z1770,Z1770⟩,⟨(R u48 Z2363 48),Z6332,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7024 u52 52) u116 116),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z377,Z3763,Z7241,Z377⟩,⟨Z1328,Z5108,Z7685,Z1328⟩,⟨(R u119 Z2006 119),Z5637,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u113 Z2726 113),Z6641,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R (R (R Z644 u5 5) u9 9) u15 15) u141 141),Z4790,(R Z7354 u98 98),(R (R (R (R Z644 u5 5) u9 9) u15 15) u141 141)⟩,⟨(R u96 Z1440 96),Z5333,Z7777,(R u96 Z1440 96)⟩,⟨Z2168,Z5748,Z2168,Z2168⟩,⟨Z2965,(R Z6819 u98 98),Z2965,Z2965⟩⟩,⟨⟨Z997,Z4915,Z7471,Z997⟩,⟨Z1570,Z5433,Z1570,Z1570⟩,⟨Z2292,Z6020,Z2292,Z2292⟩,⟨Z3140,Z6943,Z3140,Z3140⟩⟩,⟨⟨(R Z1172 u55 55),Z5004,(R (R Z7555 u52 52) u116 116),(R Z1172 u55 55)⟩,⟨Z1825,Z5519,Z1825,Z1825⟩,⟨(R u48 Z2406 48),Z6393,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3434,Z7063,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 Z179 66),Z3543,(R (R Z7146 u52 52) u116 116),(R u66 Z179 66)⟩,⟨(R u32 Z1209 32),Z5029,Z7600,(R u32 Z1209 32)⟩,⟨Z1899,Z5571,Z1899,Z1899⟩,⟨(R u48 Z2463 48),(R Z6495 u98 98),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z3875,(R (R Z7266 u52 52) u116 116),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨Z1359,Z5140,Z7717,Z1359⟩,⟨(R u48 Z2039 48),Z5670,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2786 u114 114),Z6723,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨(R Z721 u80 80),Z4813,(R (R Z7385 u52 52) u116 116),(R Z721 u80 80)⟩,⟨Z1486,Z5365,(R (R Z7820 u52 52) u116 116),Z1486⟩,⟨Z2209,Z5796,Z2209,Z2209⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z6847 u98 98),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z4954,Z7504,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R u32 Z1629 32),Z5456,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2326,Z6160,Z2326,Z2326⟩,⟨Z3201,Z6973,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z3619,Z7186,(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1245 96),Z5052,(R (R Z7637 u52 52) u116 116),(R u96 Z1245 96)⟩,⟨Z1943,Z5599,Z1943,Z1943⟩,⟨(R u112 Z2484 112),(R Z6551 u98 98),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z4738,Z7304,(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨Z1394,Z5167,(R Z7740 u98 98),Z1394⟩,⟨(R u112 Z2076 112),Z5700,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u119 Z2836 119),(R (R Z6758 u52 52) u116 116),(R u119 Z2836 119),(R u119 Z2836 119)⟩⟩,⟨⟨Z883,Z4859,Z7415,Z883⟩,⟨Z1512,Z5390,Z1512,Z1512⟩,⟨Z2235,Z5834,Z2235,Z2235⟩,⟨Z3049,Z6881,Z3049,Z3049⟩⟩,⟨⟨Z1114,Z4970,(R Z7522 u98 98),Z1114⟩,⟨(R u96 Z1649 96),Z5473,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2345,Z6231,Z2345,Z2345⟩,⟨Z3249,Z7001,Z3249,Z3249⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z3715,Z7222,(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R (R Z1306 u73 73) u81 81),Z5091,Z7665,(R (R Z1306 u73 73) u81 81)⟩,⟨(R Z1976 u98 98),Z5619,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u113 Z2615 113),Z6604,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z599,Z4758,Z7332,Z599⟩,⟨Z1412,Z5317,(R Z7760 u98 98),Z1412⟩,⟨Z2143,Z5724,Z2143,Z2143⟩,⟨(R u113 Z2928 113),(R Z6796 u98 98),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z4902,(R Z7446 u98 98),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u32 Z1534 32),Z5414,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2260 48),Z5871,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3109,Z6918,Z3109,Z3109⟩⟩,⟨⟨Z1141,Z4990,(R (R Z7540 u52 52) u116 116),Z1141⟩,⟨Z1796,Z5499,Z1796,Z1796⟩,⟨(R u112 Z2377 112),Z6353,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3335,Z7030,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z385,Z3826,Z7247,Z385⟩,⟨Z1333,Z5117,(R Z7690 u98 98),Z1333⟩,⟨(R u119 Z2013 119),Z5645,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2748,(R (R Z6664 u52 52) u116 116),Z2748,Z2748⟩⟩,⟨⟨(R u79 Z660 79),Z4794,(R Z7359 u98 98),(R u79 Z660 79)⟩,⟨(R u96 Z1450 96),Z5340,(R (R Z7784 u52 52) u116 116),(R u96 Z1450 96)⟩,⟨(R Z2184 u98 98),Z5759,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2978,Z6827,Z2978,Z2978⟩⟩,⟨⟨Z1016,Z4919,(R (R Z7478 u52 52) u116 116),Z1016⟩,⟨(R u32 Z1576 32),Z5437,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2302,Z6045,Z2302,Z2302⟩,⟨Z3153,(R Z6949 u98 98),Z3153,Z3153⟩⟩,⟨⟨(R u119 Z1178 119),Z5010,Z7564,(R u119 Z1178 119)⟩,⟨Z1840,Z5531,Z1840,Z1840⟩,⟨(R u112 Z2429 112),Z6424,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3451,(R (R Z7101 u52 52) u116 116),Z3451,Z3451⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36675 ok36675)
