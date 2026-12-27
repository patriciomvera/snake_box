import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s19974 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 81373255860236) (lf 1155209) (lf 1155209)) (node (lf 11879702673) (lf 137452510462026) (lf 11879702673) (lf 11879702673)) (lf 102762974726248130400632852) (lf 3375457)) (node (node (lf 114910844559503) (lf 7305604288900155785236) (lf 114910844559503) (lf 114910844559503)) (lf 135801968418983) (lf 138003542139083) (lf 8855148807692109463576)) (node (node (lf 119857371906203) (lf 91269800181786) (lf 119857371906203) (lf 119857371906203)) (lf 12685058221) (lf 16577781959) (lf 7896161312436369653788)) (node (node (lf 97318121824393) (lf 108863060230186) (lf 97318121824393) (lf 97318121824393)) (lf 114912724082829) (lf 68177976049722) (lf 9298122879135705120814))) (node (node (node (lf 10268844169) (lf 135249326424076) (lf 10268844169) (lf 10268844169)) (lf 133603213631667) (lf 103367511432038939215052822) (lf 3359103)) (node (node (lf 14295441557) (lf 7748524305053594992660) (lf 14295441557) (lf 14295441557)) (lf 12416639145) (lf 9224371956933029609626) (lf 7600878297068635340824)) (node (node (lf 990895282651824268) (lf 111061009776666) (lf 990895282651824268) (lf 990895282651824268)) (lf 12819292335) (lf 7516831790) (lf 7822239229252087496734)) (node (node (lf 12483657899) (lf 1458226) (lf 12483657899) (lf 12483657899)) (lf 5302214671) (lf 139105067180253) (lf 9298113886230101524552))) (node (node (node (lf 112711552868493) (lf 84671925010446) (lf 112711552868493) (lf 112711552868493)) (lf 103915996995749) (lf 9076798002144061571222) (lf 6420169578360718196752)) (node (node (lf 118208171548823) (lf 9076536757075279380502) (lf 118208171548823) (lf 118208171548823)) (lf 67623924949019) (lf 1826911) (lf 9371909843336049639448)) (node (node (lf 999903581552427150) (lf 1343524) (lf 999903581552427150) (lf 999903581552427150)) (lf 5235081287) (lf 16846315699) (lf 9371909846634584522782)) (node (node (lf 130304812884133) (lf 135253218738246) (lf 130304812884133) (lf 130304812884133)) (lf 5436465225) (lf 1148555360443547838) (lf 76974940848136))) (node (node (node (lf 113811198828687) (lf 137448483930126) (lf 113811198828687) (lf 113811198828687)) (lf 1499191) (lf 16711885001) (lf 9298059812248247402512)) (node (node (lf 119307280507017) (lf 108861718052886) (lf 119307280507017) (lf 119307280507017)) (lf 138001260109979) (lf 17114587295) (lf 6715398554930970476572)) (node (node (lf 3624255527) (lf 9224137740059081523238) (lf 3624255527) (lf 3624255527)) (lf 972891882211819656) (lf 136905775440087) (lf 9371909852132142661672)) (node (node (lf 96218744414351) (lf 134156257230956) (lf 96218744414351) (lf 96218744414351)) (lf 8855378520966094717072) (lf 3490079) (lf 111059801817096)))) (node (node (node (node (lf 1351821) (lf 84671790792716) (lf 1351821) (lf 1351821)) (node (lf 16174686381) (lf 135254024044626) (lf 16174686381) (lf 16174686381)) (lf 134705007206611) (lf 3514795)) (node (node (lf 936845489248239752) (lf 91269397528596) (lf 936845489248239752) (lf 936845489248239752)) (lf 135802505322647) (lf 138003676356819) (lf 6715371531134182948888)) (node (node (lf 1286173) (lf 9076563780872066908186) (lf 1286173) (lf 1286173)) (lf 16980091053) (lf 1941613) (lf 9371909845535072895004)) (node (node (lf 828755251310133384) (lf 134151828045866) (lf 828755251310133384) (lf 828755251310133384)) (lf 130306155323533) (lf 140204578660539) (lf 7896107283534492270646))) (node (node (node (lf 13490135177) (lf 81373390077966) (lf 13490135177) (lf 13490135177)) (lf 133053390700723) (lf 135804250415303) (lf 3473791)) (node (node (lf 117110136348821) (lf 9076707892761608142868) (lf 117110136348821) (lf 117110136348821)) (lf 12416622745) (lf 6241820701) (lf 9371765728147973521432)) (node (node (lf 10551960982613777367054) (lf 91270471270436) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 17114325167) (lf 132507057660081) (lf 7822320294045380313118)) (node (node (lf 24741897609229) (lf 137450899849266) (lf 24741897609229) (lf 24741897609229)) (lf 114912858267791) (lf 139104127525053) (lf 9298122896727891165262))) (node (node (node (lf 112711552966797) (lf 7748380186566983991310) (lf 112711552966797) (lf 112711552966797)) (lf 134702322573477) (lf 1777753) (lf 7600761199080276983824)) (node (node (lf 117658348617879) (lf 7748398205363540017174) (lf 117658348617879) (lf 117658348617879)) (lf 138001394393267) (lf 8523604047) (lf 6715326497336932417564)) (node (node (lf 3557105701) (lf 108862657576996) (lf 3557105701) (lf 3557105701)) (lf 1035945575865450695) (lf 139104933028021) (lf 7379481348182792060968)) (node (node (lf 8707709976289488437388) (lf 134153975529546) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 5436416017) (lf 3514795) (lf 81372987424776))) (node (node (node (lf 927837191354318991) (lf 129751902421006) (lf 927837191354318991) (lf 927837191354318991)) (lf 65424633258023) (lf 1794139) (lf 5829873772398985314328)) (node (node (lf 972878684850667668) (lf 9002956946363166375958) (lf 972878684850667668) (lf 972878684850667668)) (lf 9224227824150620029082) (lf 1827033) (lf 9297942725255005323292)) (node (node (lf 100067236446375) (lf 9224173768856100552742) (lf 100067236446375) (lf 100067236446375)) (lf 5235114059) (lf 9372063017957968232630) (lf 9298122878036193493036)) (node (node (lf 792729753094504590) (lf 137455329034356) (lf 792729753094504590) (lf 792729753094504590)) (lf 6040485971) (lf 3359031) (lf 134149546344456)))) (node (node (node (node (lf 22541666230281) (lf 93467883945996) (lf 22541666230281) (lf 22541666230281)) (node (lf 8855234388183685070992) (lf 135255768875116) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1098997070630109332) (lf 3449251)) (node (node (lf 46732801187861) (lf 93468420816916) (lf 46732801187861) (lf 46732801187861)) (lf 9076653869361651925142) (lf 138003676356763) (lf 9371702677753190219800)) (node (node (lf 86322065875085) (lf 108861986488346) (lf 86322065875085) (lf 86322065875085)) (lf 8523341879) (lf 138554573168812) (lf 7895963155152276619294)) (node (node (lf 32438747504683) (lf 111062083518506) (lf 32438747504683) (lf 32438747504683)) (lf 8707854109071898132620) (lf 1135045111048782010) (lf 7896161326730020814902))) (node (node (node (lf 900812294652559497) (lf 6567716508253387145230) (lf 900812294652559497) (lf 900812294652559497)) (lf 33538661834789) (lf 122609976631447) (lf 5829855753602429288464)) (node (node (lf 30238650343447) (lf 6125012669280108625942) (lf 30238650343447) (lf 30238650343447)) (lf 16711622809) (lf 16980353243) (lf 8855337958876459368472)) (node (node (lf 105014032031887) (lf 93469494558756) (lf 105014032031887) (lf 105014032031887)) (lf 1564857) (lf 16577896691) (lf 7822347315643144585246)) (node (node (lf 97318390292645) (lf 134152364916786) (lf 97318390292645) (lf 97318390292645)) (lf 122609439662223) (lf 1139544861982818492) (lf 9298122900026426048596))) (node (node (node (lf 43432789811215) (lf 97866064740366) (lf 43432789811215) (lf 43432789811215)) (lf 134702859460773) (lf 5973385241) (lf 6420223621556246741008)) (node (node (lf 1253401) (lf 108861718052886) (lf 1253401) (lf 1253401)) (lf 105015911276715) (lf 14967070927) (lf 9371657643955939688476)) (node (node (lf 11611218085) (lf 135250937036836) (lf 11611218085) (lf 11611218085)) (lf 126458200178887) (lf 1135043461982863540) (lf 9297978760649094119464)) (node (node (lf 25841409253391) (lf 129756465823826) (lf 25841409253391) (lf 25841409253391)) (lf 16174948559) (lf 3375385) (lf 84671522357256))) (node (node (node (lf 44531361898505) (lf 82473304375316) (lf 44531361898505) (lf 44531361898505)) (lf 101717107957927) (lf 67626341195859) (lf 7895909108658213191704)) (node (node (lf 50031738724379) (lf 6272631660065350516762) (lf 50031738724379) (lf 50031738724379)) (lf 8389107765) (lf 1777873) (lf 9371765730346996776988)) (node (node (lf 126456052433063) (lf 129753513033766) (lf 126456052433063) (lf 126456052433063)) (lf 119860593524939) (lf 136905775554777) (lf 7822320302841473335342)) (node (node (lf 1450033) (lf 129755660517446) (lf 1450033) (lf 1450033)) (lf 119861130461395) (lf 3440961) (lf 111059801817096)))) (node (node (node (node (lf 21991843299337) (lf 115458116829196) (lf 21991843299337) (lf 21991843299337)) (lf 3892740147) (lf 65426781003847) (lf 3441021)) (node (node (lf 46182978256917) (lf 108861583835156) (lf 46182978256917) (lf 46182978256917)) (lf 3825655849) (lf 138003407790235) (lf 7822203197156533583896)) (node (node (lf 846763051944411276) (lf 129752707727386) (lf 846763051944411276) (lf 846763051944411276)) (lf 12819325111) (lf 8523751471) (lf 9297942726354516951070)) (node (node (lf 102816082665643) (lf 9224480015829785559082) (lf 102816082665643) (lf 102816082665643)) (lf 44535523139655) (lf 14020088513050675347548) (lf 9372080996614564446262))) (node (node (node (lf 41783321034765) (lf 7748308128972945932302) (lf 41783321034765) (lf 41783321034765)) (lf 64324987412501) (lf 122609976533143) (lf 7600743184681767469072)) (node (node (lf 29688827412503) (lf 84672461881366) (lf 29688827412503) (lf 29688827412503)) (lf 34638576115755) (lf 14832803997) (lf 9371873814539030609944)) (node (node (lf 855771350710796430) (lf 9076599815166644076580) (lf 855771350710796430) (lf 855771350710796430)) (lf 1515697) (lf 16846348531) (lf 7896161313535881281566)) (node (node (lf 130304812884139) (lf 115462009143366) (lf 130304812884139) (lf 130304812884139)) (lf 999913480378728590) (lf 14093884496544902398014) (lf 9372081014206750490710))) (node (node (node (lf 42882966880271) (lf 1163278) (lf 42882966880271) (lf 42882966880271)) (lf 9002857885867424759956) (lf 14564384921) (lf 7600959357463881646096)) (node (node (lf 10330573028832560971784) (lf 129752439291926) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 138001528610987) (lf 17114587351) (lf 7895963154052764991516)) (node (node (lf 1368103) (lf 93469628776486) (lf 1368103) (lf 1368103)) (lf 118761216090310) (lf 2023543) (lf 9371873823335123632168)) (node (node (lf 97318524510375) (lf 1933420) (lf 97318524510375) (lf 97318524510375)) (lf 14027432081) (lf 3473693) (lf 97865662087176))) (node (node (node (lf 97316511015053) (lf 82473304375316) (lf 97316511015053) (lf 97316511015053)) (lf 135802102669479) (lf 67626072629275) (lf 7379409281792660979736)) (node (node (lf 49481915809819) (lf 9076536759274302636058) (lf 49481915809819) (lf 49481915809819)) (lf 12685107381) (lf 958573) (lf 8855337961075482624028)) (node (node (lf 10920724719606218145828) (lf 137450094542886) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 14631420107) (lf 136905708208312) (lf 9371873826633658515502)) (node (node (lf 7583703081) (lf 115462277578826) (lf 7583703081) (lf 7583703081)) (lf 1744981) (lf 3391829) (lf 78074720927756))))) (node (node (node (node (node (lf 1220745) (lf 6272568601973985820684) (lf 1220745) (lf 1220745)) (node (lf 16174686383) (lf 9076897073632771997770) (lf 16174686383) (lf 16174686383)) (lf 12544308438262711230484) (lf 3408225)) (node (node (lf 792713258540826760) (lf 84672327663636) (lf 792713258540826760) (lf 792713258540826760)) (lf 135801968418967) (lf 121510733373595) (lf 9297870665461944008728)) (node (node (lf 981886983952629915) (lf 9076545766473557393434) (lf 981886983952629915) (lf 981886983952629915)) (lf 12685058205) (lf 16577781927) (lf 9371900838335818137628)) (node (node (lf 101716168335497) (lf 111062083518506) (lf 101716168335497) (lf 101716168335497)) (lf 130306960629963) (lf 69277487677498) (lf 9371909855430677545006))) (node (node (node (lf 11342585993) (lf 137448349712396) (lf 11342585993) (lf 11342585993)) (lf 102266796671155) (lf 119311441748167) (lf 3383707)) (node (node (lf 117110136316053) (lf 108861583835156) (lf 117110136316053) (lf 117110136316053)) (lf 12416639129) (lf 9224362949183415074970) (lf 7822239225953552613400)) (node (node (lf 1302559) (lf 115459056353306) (lf 1302559) (lf 1302559)) (lf 12819292319) (lf 8456355886) (lf 9297978755151535980574)) (node (node (lf 12483674283) (lf 129754318340146) (lf 12483674283) (lf 12483674283)) (lf 5302181903) (lf 139105067180221) (lf 8855401035659521736776))) (node (node (node (lf 11611119757) (lf 6272631653468280750094) (lf 11611119757) (lf 11611119757)) (lf 103915996995733) (lf 9076770979996205891734) (lf 6641530507245635469328)) (node (node (lf 118209782161559) (lf 91269531746326) (lf 118209782161559) (lf 118209782161559)) (lf 67623924883483) (lf 6376054863) (lf 9372026936926361485336)) (node (node (lf 1351717) (lf 134151425392676) (lf 1351717) (lf 1351717)) (lf 5771952199) (lf 16309182643) (lf 9298239963929923944478)) (node (node (lf 130303739076749) (lf 137452242026566) (lf 130303739076749) (lf 130303739076749)) (lf 7583965263) (lf 140204511576254) (lf 78074452492296))) (node (node (node (lf 95668115996815) (lf 108861181181966) (lf 95668115996815) (lf 95668115996815)) (lf 31339772796967) (lf 14564270233) (lf 7822347307946563190800)) (node (node (lf 119309428007063) (lf 111060741341206) (lf 119309428007063) (lf 119309428007063)) (lf 138001260044443) (lf 729169) (lf 7600842270470639566876)) (node (node (lf 100617059377319) (lf 97867675353126) (lf 100617059377319) (lf 100617059377319)) (lf 118761216090248) (lf 136905775440055) (lf 9372026945722454507560)) (node (node (lf 105015105904783) (lf 135255768875116) (lf 105015105904783) (lf 105015105904783)) (lf 1728595) (lf 3522847) (lf 115457848393736)))) (node (node (node (node (lf 1351829) (lf 84671790792716) (lf 1351829) (lf 1351829)) (node (lf 11879653521) (lf 137453047332946) (lf 11879653521) (lf 11879653521)) (lf 121510330785941) (lf 3539301)) (node (node (lf 1220629) (lf 91269397528596) (lf 1220629) (lf 1220629)) (lf 135801968320663) (lf 122610245066907) (lf 6862945483724127797272)) (node (node (lf 15944730714125) (lf 97866870046746) (lf 15944730714125) (lf 15944730714125)) (lf 16980091037) (lf 7584194637) (lf 9371927859933582409756)) (node (node (lf 828759099802173576) (lf 135251339690026) (lf 828759099802173576) (lf 828759099802173576)) (lf 130306960629901) (lf 1144052860663513306) (lf 7822347328837284118582))) (node (node (node (lf 13490266249) (lf 7305577264003856629774) (lf 13490266249) (lf 13490266249)) (lf 1482805) (lf 119311441649815) (lf 3506559)) (node (node (lf 14295670933) (lf 115458653700116) (lf 14295670933) (lf 14295670933)) (lf 16711622837) (lf 8389369885) (lf 7600959361861928157208)) (node (node (lf 87421577519247) (lf 6567806592340562624548) (lf 87421577519247) (lf 87421577519247)) (lf 17114325151) (lf 16175169744) (lf 7896107270340352737310)) (node (node (lf 33538124898317) (lf 108863597101106) (lf 33538124898317) (lf 33538124898317)) (lf 122609439695047) (lf 1139548161054703804) (lf 9371909873022863589454))) (node (node (node (lf 918828892453732493) (lf 91268994875406) (lf 918828892453732493) (lf 918828892453732493)) (lf 134702322573461) (lf 5973401685) (lf 9371648630159615164432)) (node (node (lf 963870386419859607) (lf 93468555034646) (lf 963870386419859607) (lf 963870386419859607)) (lf 103916399583387) (lf 6375989279) (lf 7600770212876601507868)) (node (node (lf 3557138469) (lf 111061680865316) (lf 3557138469) (lf 3557138469)) (lf 117661570236615) (lf 136905641074869) (lf 7822203205952626606120)) (node (node (lf 1433647) (lf 135253487173706) (lf 1433647) (lf 1433647)) (lf 7583965201) (lf 3547567) (lf 5682272789415183171592))) (node (node (node (lf 113261375897743) (lf 135249460641806) (lf 113261375897743) (lf 113261375897743)) (lf 65424633258007) (lf 51133398278219) (lf 6420169582758764707864)) (node (node (lf 972878684850667656) (lf 129752439291926) (lf 972878684850667656) (lf 972878684850667656)) (lf 9224227824150619963546) (lf 1827025) (lf 9371729701549977747484)) (node (node (lf 1035927981531660455) (lf 111061815083046) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 6040420427) (lf 9150697582724241866934) (lf 7822239238048180518958)) (node (node (lf 855780697969082510) (lf 137455463252086) (lf 855780697969082510) (lf 855780697969082510)) (lf 6040502355) (lf 3424567) (lf 135249057988616)))) (node (node (node (node (lf 40133852274697) (lf 97865930522636) (lf 40133852274697) (lf 40133852274697)) (node (lf 1466419) (lf 135256305746036) (lf 1466419) (lf 1466419)) (lf 1098999269653364884) (lf 3375485)) (node (node (lf 28589181566997) (lf 97866467393556) (lf 28589181566997) (lf 28589181566997)) (lf 9076626847213796245654) (lf 138003407855819) (lf 7895981166252251250712)) (node (node (lf 103914386186389) (lf 111061009776666) (lf 103914386186389) (lf 103914386186389)) (lf 4228243487) (lf 131957301805228) (lf 9297915704756752678942)) (node (node (lf 3087368235) (lf 115460130095146) (lf 3087368235) (lf 3087368235)) (lf 1062970472097464460) (lf 1144052310303523002) (lf 9298113876334496874550))) (node (node (node (lf 1155085) (lf 82472901722126) (lf 1155085) (lf 1155085)) (lf 33538661834773) (lf 135804116164807) (lf 6420151563962208682000)) (node (node (lf 47830836387863) (lf 6272586621870053474326) (lf 47830836387863) (lf 47830836387863)) (lf 9150418326558640242840) (lf 14832853149) (lf 9298059816646293913624)) (node (node (lf 122606218076303) (lf 9076563786369625047076) (lf 122606218076303) (lf 122606218076303)) (lf 1564849) (lf 16846332147) (lf 7896134291938117009438)) (node (node (lf 130304007577771) (lf 135251876560946) (lf 130304007577771) (lf 130304007577771)) (lf 999913480378728646) (lf 2089087) (lf 9371909876321398472788))) (node (node (node (lf 43433863553039) (lf 108861181181966) (lf 43433863553039) (lf 43433863553039)) (lf 134702859460757) (lf 14564384981) (lf 6862945479326081286160)) (node (node (lf 13745439023113) (lf 111060741341206) (lf 13745439023113) (lf 13745439023113)) (lf 105015911276699) (lf 17114587355) (lf 7379454319987958022172)) (node (node (lf 12148088997) (lf 137449960325156) (lf 12148088997) (lf 12148088997)) (lf 1646665) (lf 1117027414004367540) (lf 7379535391378320605224)) (node (node (lf 3154468903) (lf 134154512400466) (lf 3154468903) (lf 3154468903)) (lf 14027448465) (lf 3408153) (lf 9224119709167897591816))) (node (node (node (lf 10035389090457605750792) (lf 7305586274501646270484) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 101717107957911) (lf 67626072694859) (lf 9371648634557661675544)) (node (node (lf 50031738740763) (lf 6567779565245240213530) (lf 50031738740763) (lf 50031738740763)) (lf 4094009373) (lf 122060556402896) (lf 7600959364060951412764)) (node (node (lf 1384489) (lf 134151559610406) (lf 1384489) (lf 1384489)) (lf 119860593524939) (lf 136905775554745) (lf 8855337970971087274030)) (node (node (lf 7583703087) (lf 134153707094086) (lf 7583703087) (lf 7583703087)) (lf 133055269994707) (lf 3473729) (lf 115457848393736)))) (node (node (node (node (lf 39584029343753) (lf 1146892) (lf 39584029343753) (lf 39584029343753)) (lf 3892756531) (lf 47834326425623) (lf 3473789)) (node (node (lf 10537345173) (lf 111060607123476) (lf 10537345173) (lf 10537345173)) (lf 3825655833) (lf 9224371956933029675210) (lf 7895990173451506008088)) (node (node (lf 990878240020267148) (lf 134150754304026) (lf 990878240020267148) (lf 990878240020267148)) (lf 12819325103) (lf 7583948847) (lf 9371729702649489375262)) (node (node (lf 102266259734699) (lf 108863597101106) (lf 102266259734699) (lf 102266259734699)) (lf 44535523106831) (lf 14020088513050138345532) (lf 7822347338732888768584))) (node (node (node (lf 41784394776589) (lf 84671925010446) (lf 41784394776589) (lf 41784394776589)) (lf 101716973740197) (lf 135804116066455) (lf 7895891089861657165840)) (node (node (lf 47281013456919) (lf 9224065673668950442006) (lf 47281013456919) (lf 47281013456919)) (lf 67624193450027) (lf 16980353229) (lf 7896161310237346398232)) (node (node (lf 999886538786652302) (lf 108862657576996) (lf 999886538786652302) (lf 999886538786652302)) (lf 104466222612656) (lf 16577880275) (lf 8855392005370522796062)) (node (node (lf 130303739125901) (lf 1622086) (lf 130303739125901) (lf 130303739125901)) (lf 999913480378695822) (lf 140204578889951) (lf 9372081028500401651824))) (node (node (node (lf 42884040622095) (lf 129751902421006) (lf 42884040622095) (lf 42884040622095)) (lf 9002839869819446395028) (lf 14564368585) (lf 7822320286348798918672)) (node (node (lf 84122774184073) (lf 134150485868566) (lf 84122774184073) (lf 84122774184073)) (lf 138001528610971) (lf 14967038111) (lf 9297915703657241051164)) (node (node (lf 30239724216359) (lf 7748398214159633039398) (lf 30239724216359) (lf 30239724216359)) (lf 972891882211819656) (lf 69826975031351) (lf 7896161319033439420456)) (node (node (lf 97318524510351) (lf 1998964) (lf 97318524510351) (lf 97318524510351)) (lf 16174948553) (lf 3490077) (lf 7453286321284087955464))) (node (node (node (lf 114908697059469) (lf 9076473705580984451092) (lf 114908697059469) (lf 114908697059469)) (lf 105015642841255) (lf 121510733439179) (lf 7600770210677578252312)) (node (node (lf 120409073885339) (lf 6272640667264605274138) (lf 120409073885339) (lf 120409073885339)) (lf 12685107373) (lf 892965) (lf 9298059818845317169180)) (node (node (lf 97318121824421) (lf 97867943788586) (lf 97318121824421) (lf 97318121824421)) (lf 1679437) (lf 136905573990584) (lf 7896161322331974303790)) (node (node (lf 7583703057) (lf 129755928952906) (lf 7583703057) (lf 7583703057)) (lf 48933972369429) (lf 3424597) (lf 7305550241306580729868))))) (node (node (node (node (node (lf 1351817) (lf 82472767504396) (lf 1351817) (lf 1351817)) (node (lf 11879686313) (lf 129756465823826) (lf 11879686313) (lf 11879686313)) (lf 134704738771155) (lf 3440993)) (node (node (lf 936845489248256140) (lf 90169885884436) (lf 936845489248256140) (lf 936845489248256140)) (lf 105015642742935) (lf 138003542139035) (lf 9371657641756916432920)) (node (node (lf 119859250954395) (lf 9224119719063502241818) (lf 119859250954395) (lf 119859250954395)) (lf 16980091061) (lf 15503777959) (lf 8855401011470265925660)) (node (node (lf 828759099802173604) (lf 115460130095146) (lf 828759099802173604) (lf 828759099802173604)) (lf 121509793849485) (lf 139105067229371) (lf 9372026949020989390894))) (node (node (node (lf 13490069641) (lf 6051198666989325418510) (lf 13490069641) (lf 13490069641)) (lf 133053122248883) (lf 135804250415315) (lf 3408255)) (node (node (lf 12147990677) (lf 7748542319452104507412) (lf 12147990677) (lf 12147990677)) (lf 16711622839) (lf 9224371956382669815962) (lf 7896026202248525037592)) (node (node (lf 17044242358287) (lf 135250265948186) (lf 17044242358287) (lf 17044242358287)) (lf 17114325175) (lf 1974385) (lf 9371765731446508404766)) (node (node (lf 1417261) (lf 134152364916786) (lf 1417261) (lf 1417261)) (lf 114912858300615) (lf 139104664527069) (lf 9298122893429356281928))) (node (node (node (lf 13758603405) (lf 90169483231246) (lf 13758603405) (lf 13758603405)) (lf 134702859460787) (lf 9076798002144061472918) (lf 6715317483540607893520)) (node (node (lf 118209782210711) (lf 9224119716864478986262) (lf 118209782210711) (lf 118209782210711)) (lf 103916399648939) (lf 8523604055) (lf 9372080980121890029592)) (node (node (lf 29140078370853) (lf 135250937036836) (lf 29140078370853) (lf 29140078370853)) (lf 5772001351) (lf 2007157) (lf 9372026940224896368670)) (node (node (lf 130304812884109) (lf 115462277578826) (lf 130304812884109) (lf 130304812884109)) (lf 5436465169) (lf 140204243140798) (lf 5534689829625983565832))) (node (node (node (lf 113260302041231) (lf 111060204470286) (lf 113260302041231) (lf 113260302041231)) (lf 34638307680295) (lf 16711884953) (lf 9371900831738748370960)) (node (node (lf 828746454143238280) (lf 9076707893861119770646) (lf 828746454143238280) (lf 828746454143238280)) (lf 7010609527555859234970) (lf 1585318752055656528) (lf 7822203199355556839452)) (node (node (lf 127005875314855) (lf 97867675353126) (lf 127005875314855) (lf 127005875314855)) (lf 1663051) (lf 140204310323383) (lf 9372080988917983051816)) (node (node (lf 105015105872015) (lf 137454792163436) (lf 105015105872015) (lf 105015105872015)) (lf 50033618231379) (lf 3522857) (lf 1114120)))) (node (node (node (node (lf 90169886736520) (lf 90169349013516) (lf 90169886736520) (lf 90169886736520)) (node (lf 16174686377) (lf 9076897078030818508882) (lf 16174686377) (lf 16174686377)) (lf 134704470319253) (lf 3457393)) (node (node (lf 46731190542357) (lf 9224119715764967358484) (lf 46731190542357) (lf 46731190542357)) (lf 7010591510958326464662) (lf 138003676356811) (lf 7895963151853741735960)) (node (node (lf 10478164998020038606868) (lf 97866870046746) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 1564735) (lf 139104127393965) (lf 9372080982320913285148)) (node (node (lf 828759099802157192) (lf 137450362978346) (lf 828759099802157192) (lf 828759099802157192)) (lf 990906280989769868) (lf 1144052860663513274) (lf 9298086854736732602422))) (node (node (node (lf 92919001391241) (lf 5682272792713718054926) (lf 92919001391241) (lf 92919001391241)) (lf 31339638579237) (lf 135804250415255) (lf 3539327)) (node (node (lf 954862087519273109) (lf 9002956945263654748180) (lf 954862087519273109) (lf 954862087519273109)) (lf 12416524441) (lf 14832853205) (lf 7822320290746845429784)) (node (node (lf 105014032031895) (lf 93469494558756) (lf 105014032031895) (lf 105014032031895)) (lf 1441185969646010416) (lf 16175169712) (lf 8855337962174994251806)) (node (node (lf 59926403964941) (lf 111062620389426) (lf 59926403964941) (lf 59926403964941)) (lf 113813078204559) (lf 1139548161054572732) (lf 9372081009808703979598))) (node (node (node (lf 1171471) (lf 93468018163726) (lf 1171471) (lf 1171471)) (lf 134702591025317) (lf 5973401625) (lf 7379409277394614468624)) (node (node (lf 117659959230615) (lf 97866601611286) (lf 117659959230615) (lf 117659959230615)) (lf 138001394393259) (lf 8523603999) (lf 7822131141761518780444)) (node (node (lf 28590255439909) (lf 115459727441956) (lf 28590255439909) (lf 28590255439909)) (lf 126457663258823) (lf 139104664330421) (lf 9297942731852075089960)) (node (node (lf 26941189349415) (lf 137452510462026) (lf 26941189349415) (lf 26941189349415)) (lf 14027448525) (lf 3440913) (lf 82472499068936))) (node (node (node (lf 1187857) (lf 6051207677487115059220) (lf 1187857) (lf 1187857)) (lf 65424633159703) (lf 67626206978131) (lf 6715317487938654404632)) (node (node (lf 972878684850651272) (lf 135249997512726) (lf 972878684850651272) (lf 972878684850651272)) (lf 9224218816401005428890) (lf 1810649) (lf 7822239228152575868956)) (node (node (lf 126455515512999) (lf 115459861659686) (lf 126455515512999) (lf 126455515512999)) (lf 6040436811) (lf 9372063017957162926262) (lf 9297978763947629002798)) (node (node (lf 855780697969049742) (lf 111063962566726) (lf 855780697969049742) (lf 855780697969049742)) (lf 120410953392339) (lf 3522871) (lf 137448081276936)))) (node (node (node (node (lf 40134926016521) (lf 108861046964236) (lf 40134926016521) (lf 40134926016521)) (node (lf 32439284441139) (lf 137455463252086) (lf 32439284441139) (lf 32439284441139)) (lf 1098999269854716052) (lf 3391869)) (node (node (lf 46181367611413) (lf 7748434233061047418900) (lf 46181367611413) (lf 46181367611413)) (lf 9076653869361651826838) (lf 120410684874907) (lf 6715398552731947221016)) (node (node (lf 121506572230805) (lf 115459056353306) (lf 121506572230805) (lf 121506572230805)) (lf 8523341871) (lf 138554371571884) (lf 7379481342685233922078)) (node (node (lf 3892674603) (lf 129753781469226) (lf 3892674603) (lf 3892674603)) (lf 1062970472298815628) (lf 2072701) (lf 9371900852629469298742))) (node (node (node (lf 24740957921293) (lf 7305586271203111387150) (lf 24740957921293) (lf 24740957921293)) (lf 29140480991253) (lf 118211661586583) (lf 6715299469142098378768)) (node (node (lf 47832447000599) (lf 6567734527049943171094) (lf 47832447000599) (lf 47832447000599)) (lf 1531963) (lf 14832804045) (lf 7896134288639582126104)) (node (node (lf 105014031999119) (lf 97867541135396) (lf 105014031999119) (lf 105014031999119)) (lf 1548473) (lf 16443662547) (lf 9298086841542593069086)) (node (node (lf 103915460059301) (lf 9224480020227832070194) (lf 103915460059301) (lf 103915460059301)) (lf 8191291231262545068174) (lf 8523833463) (lf 9372026969911710318676))) (node (node (node (lf 43433863667727) (lf 111060204470286) (lf 43433863667727) (lf 43433863667727)) (lf 134702322458773) (lf 14564384969) (lf 7379481334988652527632)) (node (node (lf 10330573028832560988180) (lf 115458787917846) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 138001528610995) (lf 14967070879) (lf 7600815248872875294748)) (node (node (lf 12148121765) (lf 9224480012531250675748) (lf 12148121765) (lf 12148121765)) (lf 114912455614601) (lf 1135041812513849524) (lf 7822347321140702724136)) (node (node (lf 3154468879) (lf 135254024044626) (lf 3154468879) (lf 3154468879)) (lf 14027432137) (lf 3424537) (lf 93467615510536))) (node (node (node (lf 10035389090457605734408) (lf 7453160227091591118868) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 135802102669491) (lf 50033349713947) (lf 6198817661073102192664)) (node (node (lf 49480036745243) (lf 90170288537626) (lf 49480036745243) (lf 49480036745243)) (lf 8389107757) (lf 1990887) (lf 7822320292945868685340)) (node (node (lf 22542605918217) (lf 135251071254566) (lf 22542605918217) (lf 22542605918217)) (lf 13826097355) (lf 136905708437720) (lf 7822347324439237607470)) (node (node (lf 3288702993) (lf 135253218738246) (lf 3288702993) (lf 3288702993)) (lf 133055538430163) (lf 3522881) (lf 134149546344456)))) (node (node (node (node (lf 39585103085577) (lf 129751768203276) (lf 39585103085577) (lf 39585103085577)) (lf 102816619602099) (lf 65426781003799) (lf 3506557)) (node (node (lf 99516339658901) (lf 115458653700116) (lf 99516339658901) (lf 99516339658901)) (lf 3825541145) (lf 8191345281055680184474) (lf 8855220865286147522584)) (node (node (lf 990895282651873428) (lf 135250265948186) (lf 990895282651873428) (lf 990895282651873428)) (lf 12819325087) (lf 8523472943) (lf 7379517371482252951582)) (node (node (lf 102266259734699) (lf 111062620389426) (lf 102266259734699) (lf 102266259734699)) (lf 5302214727) (lf 14020088509751603462204) (lf 8855365006862502707272))) (node (node (node (lf 10537279629) (lf 7305604285601620901902) (lf 10537279629) (lf 10537279629)) (lf 101716973740181) (lf 9076798002144061571270) (lf 9297843639466133225488)) (node (node (lf 47282624069655) (lf 90170020102166) (lf 47282624069655) (lf 47282624069655)) (lf 32439015923739) (lf 14832738461) (lf 9371900836136794882072)) (node (node (lf 999903581552459926) (lf 111061680865316) (lf 999903581552459926) (lf 999903581552459926)) (lf 1630279) (lf 16577880243) (lf 9298113863140357341214)) (node (node (lf 130304007577765) (lf 129755660517446) (lf 130304007577765) (lf 130304007577765)) (lf 999912930287337614) (lf 140204578889919) (lf 5534653800828964536328))) (node (node (node (lf 42884040736783) (lf 134149948997646) (lf 42884040736783) (lf 42884040736783)) (lf 9002857884217955877012) (lf 16711885013) (lf 7896107262643771342864)) (node (node (lf 119307280507029) (lf 135249997512726) (lf 119307280507029) (lf 119307280507029)) (lf 102816351084699) (lf 17114587343) (lf 9371702679952213475356)) (node (node (lf 3087335463) (lf 93469628776486) (lf 3087335463) (lf 3087335463)) (lf 114362699792520) (lf 69277219209270) (lf 9371900844932887904296)) (node (node (lf 97318524477583) (lf 2015350) (lf 97318524477583) (lf 97318524477583)) (lf 14027399313) (lf 3359007) (lf 97865662087176))) (node (node (node (lf 97316511015049) (lf 6051225691885624573972) (lf 97316511015049) (lf 97316511015049)) (lf 105015642841239) (lf 138003542139091) (lf 7822131139562495524888)) (node (node (lf 120409073901723) (lf 6567788572444494970906) (lf 120409073901723) (lf 120409073901723)) (lf 12685107357) (lf 958501) (lf 7896134290838605381660)) (node (node (lf 101716168335525) (lf 97867943788586) (lf 101716168335525) (lf 101716168335525)) (lf 59928551710733) (lf 2056315) (lf 9298113871936450363438)) (node (node (lf 11879702701) (lf 134153975529546) (lf 11879702701) (lf 11879702701)) (lf 51132995624981) (lf 3359063) (lf 7453124193896525578252))))) (node (node (node (node (node (lf 1220749) (lf 82472767504396) (lf 1220749) (lf 1220749)) (node (lf 11879686289) (lf 134154512400466) (lf 11879686289) (lf 11879686289)) (lf 119311307530389) (lf 3490145)) (node (node (lf 936845489248256136) (lf 7748371182666264117268) (lf 936845489248256136) (lf 936845489248256136)) (lf 135802505322663) (lf 122610245066955) (lf 6420223625954293252120)) (node (node (lf 119859250970779) (lf 93468823470106) (lf 119859250970779) (lf 119859250970779)) (lf 12684992669) (lf 135255433986214) (lf 9298122869240100470812)) (node (node (lf 792726454291169416) (lf 1392682) (lf 792726454291169416) (lf 792726454291169416)) (lf 130305886871693) (lf 139105067032763) (lf 9372080992216517935150))) (node (node (node (lf 11342651529) (lf 6272559595874242691086) (lf 11342651529) (lf 11342651529)) (lf 133053390684339) (lf 119311441748119) (lf 3441023)) (node (node (lf 14295474325) (lf 111060607123476) (lf 14295474325) (lf 14295474325)) (lf 12416622761) (lf 8389369941) (lf 9297978751853001097240)) (node (node (lf 10551960982613777399830) (lf 91270471270436) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 12819226783) (lf 1657386792527724592) (lf 7600959365160463040542)) (node (node (lf 26941055131661) (lf 135251876560946) (lf 26941055131661) (lf 26941055131661)) (lf 114912858300559) (lf 139104664527037) (lf 7896161339924160348238))) (node (node (node (lf 13758734477) (lf 91268994875406) (lf 13758734477) (lf 13758734477)) (lf 99517816152213) (lf 9076798001593970114710) (lf 7379400270195359711248)) (node (node (lf 100066162573463) (lf 93468555034646) (lf 100066162573463) (lf 100066162573463)) (lf 103916399648923) (lf 6376054815) (lf 6420178592157042720796)) (node (node (lf 3020234789) (lf 137449960325156) (lf 3020234789) (lf 3020234789)) (lf 127008023109831) (lf 139104664576181) (lf 9372080983420424912926)) (node (node (lf 6936768500368374268044) (lf 1654858) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 7583965257) (lf 3482023) (lf 81372987424776))) (node (node (node (lf 113261375783055) (lf 115458251046926) (lf 113261375783055) (lf 113261375783055)) (lf 30239992635415) (lf 9150562459341049888920) (lf 9298122862643030704144)) (node (node (lf 972861642219094152) (lf 115458787917846) (lf 972861642219094152) (lf 972861642219094152)) (lf 9224227824150620029098) (lf 1827037) (lf 7895990175650529263644)) (node (node (lf 127005875364007) (lf 9076599816266155704358) (lf 127005875364007) (lf 127005875364007)) (lf 50033081294923) (lf 140204310192311) (lf 7896161321232462676012)) (node (node (lf 855780697969082534) (lf 135256305746036) (lf 855780697969082534) (lf 855780697969082534)) (lf 5772050515) (lf 3391789) (lf 129751499767816)))) (node (node (node (node (lf 1122313) (lf 91268860657676) (lf 1122313) (lf 1122313)) (node (lf 16174686353) (lf 134156257230956) (lf 16174686353) (lf 16174686353)) (lf 990910679573217428) (lf 3482023)) (node (node (lf 46732801155093) (lf 93468420816916) (lf 46732801155093) (lf 46732801155093)) (lf 9076653869361651925158) (lf 122610245001371) (lf 9297915701458217795608)) (node (node (lf 10478164998020038557708) (lf 9076599809669085937690) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 4228309023) (lf 138554573168844) (lf 6715371534432717832222)) (node (node (lf 1400875) (lf 108863060230186) (lf 1400875) (lf 1400875)) (lf 1062963875027697804) (lf 1144052860663316666) (lf 9371873831031705026614))) (node (node (node (lf 110511187435657) (lf 6272568603073497448462) (lf 110511187435657) (lf 110511187435657)) (lf 31339638579221) (lf 122609976631495) (lf 5756068777307456864272)) (node (node (lf 1237015) (lf 135249863294996) (lf 1237015) (lf 1237015)) (lf 16711622825) (lf 14832853197) (lf 7896107267041817853976)) (node (node (lf 122606218076311) (lf 7305676355290286866468) (lf 122606218076311) (lf 122606218076311)) (lf 1564861) (lf 16174940336) (lf 9298059819944828796958)) (node (node (lf 90673421238059478307602444) (lf 115460666966066) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 122609439694991) (lf 1139548160517701820) (lf 8855401042256591503444))) (node (node (node (lf 25840603766799) (lf 93468018163726) (lf 25840603766799) (lf 25840603766799)) (lf 134702591025301) (lf 5973385289) (lf 7822131135164449013776)) (node (node (lf 117659959279767) (lf 97866601611286) (lf 117659959279767) (lf 117659959279767)) (lf 138001394393243) (lf 14967070935) (lf 7895918118056491204636)) (node (node (lf 99517413531813) (lf 129753378816036) (lf 99517413531813) (lf 99517413531813)) (lf 126458200129735) (lf 1135043461982863572) (lf 7896026211044618059816)) (node (node (lf 34637770743847) (lf 1720402) (lf 34637770743847) (lf 34637770743847)) (lf 14027448521) (lf 3457297) (lf 84671522357256))) (node (node (node (lf 9346855575561) (lf 6272568606372032331796) (lf 9346855575561) (lf 9346855575561)) (lf 93696104730989123407757334) (lf 52232909905995) (lf 7600761203478323494936)) (node (node (lf 1269787) (lf 137449020801046) (lf 1269787) (lf 1269787)) (lf 9224227823600260169882) (lf 1810641) (lf 7896026204447548293148)) (node (node (lf 126456052383911) (lf 1359910) (lf 126456052383911) (lf 126456052383911)) (lf 120410416455883) (lf 9372058511608756486326) (lf 7600959373956556062766)) (node (node (lf 855780147877691534) (lf 115462009143366) (lf 855780147877691534) (lf 855780147877691534)) (lf 1089990970954121427) (lf 3408193) (lf 108860778528776)))) (node (node (node (node (lf 40134926082057) (lf 111060070252556) (lf 40134926082057) (lf 40134926082057)) (lf 3624304691) (lf 1761367) (lf 3416479)) (node (node (lf 46182978224149) (lf 97866467393556) (lf 46182978224149) (lf 46182978224149)) (lf 9076653868811560468630) (lf 138003407855771) (lf 7600842268271616311320)) (node (node (lf 121508719730843) (lf 1261594) (lf 121508719730843) (lf 121508719730843)) (lf 8523341855) (lf 1135039063399170220) (lf 7822203200455068467230)) (node (node (lf 3892690987) (lf 135251339690026) (lf 3892690987) (lf 3892690987)) (lf 1695823) (lf 68727732084845) (lf 9372026953419035902006))) (node (node (node (lf 42334217805837) (lf 7453160223793056235534) (lf 42334217805837) (lf 42334217805837)) (lf 64324987412517) (lf 135804116164759) (lf 7379382255796850196496)) (node (node (lf 47832447049751) (lf 84672461881366) (lf 47832447049751) (lf 47832447049751)) (lf 67624059232307) (lf 16980353237) (lf 8855364980474223640600)) (node (node (lf 122606218043535) (lf 97867541135396) (lf 122606218043535) (lf 122606218043535)) (lf 1548465) (lf 16443662515) (lf 9371873817837565493278)) (node (node (lf 130303739125925) (lf 111063962566726) (lf 130303739125925) (lf 130303739125925)) (lf 936862535504150670) (lf 8523833407) (lf 9372081013107238862932))) (node (node (node (lf 25290780835855) (lf 115458251046926) (lf 25290780835855) (lf 25290780835855)) (lf 6936804533563976614036) (lf 16711885015) (lf 7822203192758487072784)) (node (node (lf 10330573028832560988168) (lf 1228822) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 105015911211163) (lf 14967038159) (lf 7822176177757792567324)) (node (node (lf 98967590600869) (lf 6567806593440074252326) (lf 98967590600869) (lf 98967590600869)) (lf 119310502125705) (lf 1135043461982617780) (lf 9298086847040151207976)) (node (node (lf 3154436111) (lf 137453047332946) (lf 3154436111) (lf 3154436111)) (lf 16174948557) (lf 3391773) (lf 93467615510536))) (node (node (node (lf 79724190736521) (lf 7748308132271480815636) (lf 79724190736521) (lf 79724190736521)) (lf 101717107859607) (lf 67626072694811) (lf 6420178589958019465240)) (node (node (lf 49481915793435) (lf 90170288537626) (lf 49481915793435) (lf 49481915793435)) (lf 8389107741) (lf 1982694) (lf 7896107269240841109532)) (node (node (lf 31338833174537) (lf 137450094542886) (lf 31338833174537) (lf 31338833174537)) (lf 14631403723) (lf 136905708437688) (lf 9298086850338686091310)) (node (node (lf 7583703085) (lf 137452242026566) (lf 7583703085) (lf 7583703085)) (lf 133055538446547) (lf 3547567) (lf 135249057988616)))) (node (node (node (node (lf 39585103151113) (lf 134149814779916) (lf 39585103151113) (lf 39585103151113)) (lf 133602945179827) (lf 65426780905495) (lf 3539325)) (node (node (lf 12147957909) (lf 1212436) (lf 12147957909) (lf 12147957909)) (lf 12416639157) (lf 9224371956933029675162) (lf 7379517368183718068248)) (node (node (lf 990895282651873420) (lf 137449289236506) (lf 990895282651873420) (lf 990895282651873420)) (lf 17114325179) (lf 8456634414) (lf 7600878300367170224158)) (node (node (lf 11678351531) (lf 115460666966066) (lf 11678351531) (lf 11678351531)) (lf 43435743043599) (lf 139105067245805) (lf 7896161336625625464904))) (node (node (node (lf 13758505101) (lf 7453178238191565750286) (lf 13758505101) (lf 13758505101)) (lf 134702591025331) (lf 8191327264458147414166) (lf 5829873768000938803216)) (node (node (lf 47282624118807) (lf 90170020102166) (lf 47282624118807) (lf 47282624118807)) (lf 67623924949035) (lf 16980353181) (lf 9298122867041077215256)) (node (node (lf 999903581552459918) (lf 115459727441956) (lf 999903581552459918) (lf 999903581552459918)) (lf 47834058006599) (lf 16846315731) (lf 9298122870339612098590)) (node (node (lf 130304007577741) (lf 134153707094086) (lf 130304007577741) (lf 130304007577741)) (lf 1712209) (lf 140204511772894) (lf 76974940848136))) (node (node (node (lf 113811198713999) (lf 135249460641806) (lf 113811198713999) (lf 113811198713999)) (lf 9002857885867424645268) (lf 14564368537) (lf 8855337954478412857360)) (node (node (lf 101715094462601) (lf 137449020801046) (lf 101715094462601) (lf 101715094462601)) (lf 138001260109995) (lf 14966972575) (lf 7895981168451274506268)) (node (node (lf 3624206375) (lf 9076563787469136674854) (lf 3624206375) (lf 3624206375)) (lf 118760746303624) (lf 140204444672231) (lf 9298122875837170237480)) (node (node (lf 105015105904807) (lf 2048122) (lf 105015105904807) (lf 105015105904807)) (lf 16174948497) (lf 3440927) (lf 108860778528776))) (node (node (node (lf 114908697059465) (lf 84672327663636) (lf 114908697059465) (lf 114908697059465)) (lf 100617327796375) (lf 121510733439131) (lf 7895918115857467949080)) (node (node (lf 102265185861787) (lf 91269800181786) (lf 102265185861787) (lf 102265185861787)) (lf 16980091067) (lf 195720855257124) (lf 9298086840443081441308)) (node (node (lf 92919941079177) (lf 9076599818465178959914) (lf 92919941079177) (lf 92919941079177)) (lf 130306155323595) (lf 69827243499579) (lf 9371900848231422787630)) (node (node (lf 11879702697) (lf 135253487173706) (lf 11879702697) (lf 11879702697)) (lf 64327135158293) (lf 3424599) (lf 78074720927756))))))
set_option maxRecDepth 524288 in
private def p19974 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcbc177425b84ba0cd412d452b8a5e14ac1018b758366067a5b9c469072e0de25b8c267146129be266831714dd2dbe36780b10ce119b636480b30cd92db624b810096d70fb424e4b6985c606822ecc5c70bb12c5e0e58b1696cf099c10b4b65814203325b1c47507d12d8624a837696bf11cc1b54b5d8a8608a25adc02500c92d660eb815c96af06ec0cf4b55804a02225a9c61509c92d4607f803d00c52d3e17181a2969b0b740d1462980820e32306c60d0c512d2e1c3837496930a942bc4b4785fa047a5a2c4ad0941091e2a0824696830c9c09f4b3d8a7e125c1fa4b1f80d601943b7c2010111142e4e78b1f12de142c48b876f0c212b8e0e58ae28edf105c20c89bb0a0a0d441cb8a3e8a172c7c4b78afd0a1626ec1ce8b4506d1142e59e88590ab214143b781cb0a160e5c1a8834d08aa00141b184eb07ba0ef4220476f8016227c282817102da0984150817f02f62bb43f28b410ede235a58fcafd163e245c23a8b4506d52c7e5948b3d10b22bf453189a104d2086c15a8b4506d611a45518b1e968b0df45a1c00910352c7e0e98b1f02c12d0620e8af6967f072c1cb850a967b0e840ea850a9677031c59cc45901d92cde30a85ee848f091c1134b35892e2c1a599c26b04352cc609e806a965f0c040fe833a965b06b40c94b2b8a6615342c84b2989f2276a593c269042d2bce2a0824115e52c96063845908792c8e130815e9643048c05f4b1f84da2c7613488ce96370f441a64b198492089258ac41d162900ee0d6803a962f2a7c0b84b1584d62bda285c3690a161482589c39d154116c62c8858d064a2a2a14bc5930b160bfc2d84293852e0cc41494b11857a28e2205c40b07e92c3e2348417160d2c3623e848909e52c2e2c885b1065e1712584c96d03a2215a583c53f07ed2c16199833905212c0e0ea819296030e5c091806a8edf2a8c3b78a9895ff0ad45514afd89f6250257dc1d103252be60b9816e95ef034c05e4af58256018a579c2c9044d2bc60b8816d02622bbe150829095db0b3c16d833a95d712fc185812095d305ec0b64ae786460502572c24b14a12b8e13081708bdb105c1cb835083e707cc2f64ae18396064a548c06f0075299e13f8a7694c70924528c54105c2089a4fdc37d06d11dbe2348a228c2311d41f5460b873e0d12304ca670edd180e1538a508bc318242f045ff8c2217fa2fdc6110bf517ae30885ea89ff182c27f44e58c061392300c60109c9010e0218a908bef0f545314049860e01222fac4fb13f50cb619685f70be90ef60958064876f0fe423483e883df0ef427583b683d307a419981ee95bf14d427b4add83c201aa56dc53b09ed2b661d18a3a95af14fc27b4ad583760682569c18d0046018a568c1e115312b3e0f08170959b078427b822102e12b2e037805a959309a40b04ac788ee0fa2562c261056a08a2561c49506f12b0605080c8957f0e8c1a24abd85ba08a255dc1d102c12ae61368160956f11e41b64ab588ee0faa558cab115670ad410d4ab183462abe0e58160955b06a40ca4aab84fe033a554c41b06892a9e2da8582954b04ac0674aa38256041a550c41f06892a7e130821a953b0b0c0cb4a9b8b6a148a54cc12b00d52a5e15a8196808f011c0e34a95835a0652549c12500b92a46053830702412a3e276830302412a3610380849517134c2e2435f84fa08a418e80c686bb0d74278835e95130f5425784f2950f153425b85ac950b14f41fb459b85ee166a1c8c4e709d60e42302c4e50c0a04a2087c2f3006a043a541c535081a0fd22e7c4e50b9e035253dc1e10345176e2558a7b0bb61672086c4ab05ee167408685db8c3a18242ed4a818a6213da53fc363069529f61d683788bc714d450e45cb8b96178a2f9c5f30a4d188e16181948be3087417445d58c2217522f6c5f1065917362ea86110b9917a62e585ec81d7188c2f440c3818603aa53dc2f7021d18162ee86008b9f175430886048b8f171c2e745dd8c4617722e9c0d90ba6043a30bc47307d5175e12a8007038d174e2eb86170ba518362e3860c8bcb172c2f246158c2e18520a7c14f030929e616e822294ef1504170822894eb04ac0804a7384ce0582538c47307d1295e1028a568bf313942fc840294df13942dc86210c0129b60ff8163031529ae17e8a6986320cea533c05300a219da532c53309ed298e25a838c8edf19ec02786968bdf17bc1964727816e1a8238ac3f107e614fc250456d8ada014c02887148adb1c9c027876e8ad315a427a856c8c0f0afc10d45e78c2e179a024c4bd0092047a2fcc6030c2e17e22e4c5c90c0e1392310c6230c4129861b7849c94bf11842bc4a5d858225ea52dc2d504f615041144a59840a0c040a781c694af053c0c64a558a7213da529c50509ed294618082050675293e22d83d506c5293626a849c94970e7c4dc4139863a04e2307c2f70c1d292616f81a28c1f12ac196810f0bde185c2eb45f3865a183430785f2948f14f427b45fd8c4617f2522c1d1032d290e09280f8948310d40674a3f88ea0db251ec17302bd28ee20c8344947309a410d4a378a8213da51ac41907d528ce0e981929463075c0b04a2f86fa0daa516c10b013128ae11b82189453042c07b4a27873a0db2512c35114470e5c1b64a2184c2058250fc43506a1287621a83f694370e741a24a1983a6065a50bc1d302c1) (ReplayFast.packedGroup 6 0x4946714cef89be04f208cc11905fa33b618381a099d708e464f4ce9883e339e13580be99cb0e8c0eb8a9299c7107c05f4ce183aa065a66fc49906f1337620283ee99b710641f34cd9931a247c15e89a899af05c4150816c99ab0af40ca4cd384f205c2668c0d1012d333e0f08c66999b05b40b882a10319332e145816e999308e404b40f181e20fa2663c2df0341331627384ef0765330e193813c9983106c1a14cbf88a6103a1c5c38b09e532f62688b449977105c63b4cb986a60e5c5d04cb7886a0d3a1c0c38109e60e941ba4cb586f20dd426784af093d32ce229841499630dd4268849e995f13bc1dd4cad86020be40d04cab86422cba651c4f108890e1607d8ca287030e041c24ca9875610bc53f4ca782e22bbc0b64ca586320c6c5e64ca385fa0472650c58705fe16b264fc2bd04312e5e1bc8c3f172d2f4613b8bd102dd20c619d8279106120fe27384e9082920f627784f1082920c60c1816e905f20fc1ce883c905b20c441782bd1059326e1f98c9b07ed32761938140810f08040434c9b895a105264cc3290b8507160e281bf0675325e13f8224992b0a041124c9385862862648c2b518e5323e0fe81ec991b12b425a8376991709ac10b4c89846e2d9a643c42707e52dce1a28b7307d5321616f8c7296ef124c5bb8b9906f1320e23a836a88270b741134411882613b42084c8185c6164a62ac2b518a931fe20d8ab4870b0e142794c7d8582086263dcbc506f105e614c81789873150c61c45db85ee176a5d8c1df17612e366228b8c97672ecc5e641898a860fda0c3c1890672061a5c3c4cf170d31e616e81068b3712ac2cd40c5864603122a5c45d0a9531de282835098eb14141a74b7985622de25bfc3df16fd2df61588b7c8b830c7c2e04b8389762e0a639c543044d010e25c804298e311a420b83f6963314dc58c4c6f836e055c002819f14da0892636c16f02e205f40bd8bf298d70c24634c4b70b5d09461288156894b0b1461844a3894a139c2514c678a060a2c0b84c658a7a0a0c1124c638a6e154a630c4b10b59161617f85850b59317e1068c3690c7218c1ce886498370ce419b8c1a98bb056c06b826f01d6174262dc4ab0b39100e2fd84028be707ec1e585f298b31064308419d836e067262bc50309ed2f4e2c8858f0a722f4a62ac1cb0345314e0db81a098a314ec21983f6989f16d42ae4a85870e0dda2ecc5d900e90da61d083688acf14f411485671509313629e822898970a7c14a49438a7e124c1bc8bd30b2521b660984f2839307f40e445cd8b9a21b2442c94307fe2212624c2c7044d2ffe6218bfe81470aa40518c4788be03b22bdc1e102d9031606284db0279152e155854b0af53116103808898870d3c1e7835098830c240fe81c6987f0ddc1e68378987b0dfc5b04c3b8a66167c2c84c398b5a0bfc1208226986f0f4429740f1813203c410c4c3585ba0682619c2490a6e1552618c1e303b60cea617c54f05561552616c227053e08a253fc4e909d629fa5ccc3cd0a7e0bb429f8b0717320fd2615c407084e0fc2614c5330b3e16442c6832915152be61308af90299309e15a8218984b10741f54c2388360faa610c3ad00c9307e11a8218983b14dc1124c1b843a095a60cc2a302dd305e153829f02dd2dae25684cf16d530560958aa310fb03fc412c4b302411736412812510f9111e11282f9045101ce2e680728887111c274844294db0a8453641398a86305c1148139063a04fc2188c14982f150c1918bbb027e305626a83f69827116c229834e9823139c27783b8981f07040de833a981b0c9426c85670b892a1e1828a8697b30eb41ba4b1b97b22c6c2974c0b8a0a2e841a8845506c530261018ba317b22e82603c50314a9301614281709807106c1f34c0189a20eea5ffc363069d2ff625885ae97f70f4c0444bf982fa0aa40ab4bf78b5e15525fac1a1034606d40d88bf383be0cea5f8c1b70a252fa625d8be897df139c1ca45c189a616242e04bed86520c7c0d14baf86422eba5f5c32917a52fa65c185af05fe06825f3c37506f20d341a88bc5899e2f125f2c1b70a292f8e26d8b4097c312f40904bdf897204825eec45308892f6e037801c97b30f6c2974bd7887603321c9c1b503410e3e1c984ef071d2f5622b857a97a713742e24bd1855a031a5e7c18302d12f362828170803f034c00f4bcb88e60db25e4c493160d2f1e0d182fb033d2f1622a8a88978706e416681a0978312bc1c64bbf83762b5402582fd01f6001c08e4bb38a0a068c0b6819f06320a845d94bbd83462ecc0cf4bbb8646031426d814097730c8c26f81ef0772050428283cf018a0d3a5dbc3a106d92ed61cb806d00cd2ece10282fb06752ec60b48baf8632068a5d6c1e100c52dee2808b7a9757150c1f94ba98a22144c1828ba7897616b25d2cba307a214bc1d981ef041e137c0314ba387a2080c2974ba18a0a0d325cfc515173b14445cdc3d70a5d2e662298b9789ae13ca5cac541044d2e4e18e84d501fa04f25c8c54104492e3e133815e971b02245c5c201033d2e2622b8578970f114c1f68440970b0c0417d8335065e089c14845e5886e14ec1f941798bca0cb4132817897070c2428685ae9703119415880ec96ff083c0444b7d88ca03a25bdc43b06a12de6232857a96ef124c1bb42ef833e0c6c0d042ed895e12d41fa425d85da)) (q (ReplayFast.packedGroup 6 0x223a03ac01500e9392e19b833904b1392615480e49c8f125c53b80a914a13916145843716ca1792721c4d114fd36862828c771886368271ac0c9019e117c71a4e418256032271fcdc9086e0a0c07e818899db0b740d18b2f1869326608082fd05cd10ee26a84db031100ae145843b005512fe1658cec8057140463a817102de00ac5ff84e908c2387c64c85688617036c06441838302060c19d411d897e0c2c08e4cbd87e632f41fb4e3d88a610f2626c34b1b520de2141c283189931160208c449c7704cc58f4b8b8a0212b42078433188636841a84a8d810a2a345c54e3982562a9471bc0c91c6b0a8c0764b6f88662cd2377cb6f0ddd38ce1ce8ab69c6314dc5294e2f800e0e3201bc03701ed288650c81d3056a28841144e11835a3842716c469148530962398c249c57072c0cb4e298a86294a713c3971541389609280f49c47072c0ae4e218352064a70fc5390ad538760aa82569c37140427b4e198a820b7c1144e1785be2d72591cb23018d1d261d08a3e8d0f05d40af46518e92194400986868e9b1d343ab80550e2538562cf85509c2705d40ae47899c261e24059871c9c2702d4058872a9c230ad40ca4e0f851610f2706c501148d382e0e8815c8c5b05f411d862c8883135c220416589ea05941124e0984520ccc18d835f1b72036c0c64e079bfa05c4193833a9c0b09246314dbf8a860c746df4e0389a60622700c1891b9a114c26b844497ab150c6ff8d910a9609245ea8baa9bff15e45c4845d07e537f60b781ff02e137ee0c081dd02d916ae2d58bfd1bc216ba545c5c5151613640c44df988b2117c1f9462d8c5a05ba6fbc31b1809325629e8c94823f12fc18585ad0012294408f4df5841602226f9c453096e13ca6f8c32106360cc4197825f04ae14dc114413b8646033409d4def860a16b26f6c0cd02792e561e6838d071e12ec28842c985922e526f5c3d7071937a61ec838c9bcf081c0e34de586320a526f1c4930b2502a610e8dcd015204125efc30317bd37862048db49baf0a8c6eb40c38546030a534c29f14d1331e0e9815c95d307745744cab853e331c6558a489bbf167c61d858d09a612b424e4ddd857a33540a5c14b0431376e29b82269bb313d40b74dd788b2030a489c9131bab375423a8477139937564eb84791389244e48f891508e6244a5dcc1ef1772137c5a08bcc9ba709ec13f813c959b2b3453d4dd190da0eea6e7c2d103be068a6e6c54307e936ae6468daa9b9709240ab4dc9886e370614180ce894737042514dc784e22f446e3862c98972d746258c7299db33b407f4dc784e6371615480c69b87110c22084550699370624f84af06e936fe191822899df018c67780669b7b150c1124dbb87be14ba316c4f5044917a62f4862c9b7309fc0b4409d813a04726dbc1b103b2067a6dac53507e936ce29985550a9e118415585789b6310ac6d7c0ed018d36b627a837707ea0fdc25a8dab88a62e5a6d4c4ad08a6369e26784f29b4b0f6c2874da3853e0a942a842b188ca0ac42bc4da189a213ca6cfc1d712b1363e0fe8d8e97d72fac66f4d9d8a022a026cdcc3f097a0e526cccbfd0aa9365e28089509b2b01140528be09b27106c5b948318a0620c21f7c53f07dd35862818d60885314042144d918a7632526c7c1071b1b0c9c0f64d8b80ba11a46c4c2b50246041a6c3c469020d2bbe567857b14f6334c18c8aee9b0b07445394d838a0a18426c0c023199935fe2998a529afb13a424e4d7b85f60b926bcc59f0b15334e28181e119a635e262ac26718aa34ca6b2c26708360fac6b28d329af315ec0f08d61177935de1d683509aeb167c28a4d7388ea33ca6b8c1b71adf167c2884d298a6634a26b6c0d1019535ae1ce8a3a9a6f14cc69b4d69836e2da26b3c26d1575359607980be9ac716d40e985229ac30a1c0f281709abf0e745544a158a0628526aec1bb1a85356e1fc8595843216542c04c578a62315a6acc26b083a34926abc39d147d2fae5f58b4e9aab167c2874d5383720b2c0d04d5189b216fa6a7c26d189d353620b83ea9a9714dc27b4b9f89ea167c61d858d173e35261998a8a9a8f067c0ed8b9e9a8b0b0451c4d298b3e34a26a1c3870a2935060dd8ad5150a0e1c2c385149a7f0cac2e24d298aaa15446468d289a7b169c2ab4d3b83aa2a7268dc59f1a3630ea69cc357069534de2cf85549a6b09a451845478a8e1442699c267043534c61d283ab1a5a13ca50bc267142d34be15f8a449a5b0e0c24183769a5711cc5db4d2988ba103a693c2c31489349609280be86f711a41bd4d238582086a2e5c5cb0c590dae23c836a9a43154c635cc6b0aa1347e19d8c3105ae066a605c3d518153476136815e9a37162c68cc31f0b89345e25d83949a2b07845d94d138aaa153c688c2ab171116562ca822b0aa9343e2808a5486f70dec1bb4d0d83ae0172685c239042d0e2e1308bcc87130e241c54d0983aa2a4a1f7c4f3161a10241f74d0787620ea42794a2589322a12308c4750c22105c5124d0582120262640c49906ed20c60ec883097d72fac24c8c809063077c4184d0387c6142a680caaf033d33fe15e8a18885310a41ab834e99fb0eb45f34cfb86f22f141ba4c5598aa05825e2c36f17422f1463b4cf984d6313a63dcbd9075a2e8463d8c7699ef0ffc1f44cf5863a04f2679c39f06d933c615f819699c7) (q (ReplayFast.packedGroup 6 0x43c6bc42e587ae2e7a03acd3705f214cc2cf854f0a2201d420b8d7507ae0aac284857d078e12bc1c282e51756087417082df05aa0cec1068203041e174c54180cb0bf601a417988e7082e02c430d80b7016a15e433b8c5705e90bce20b8a83175611a4299859f0a9e34dc15585090afa171c336861b09e615e4260848d0a020bcc30f86a30c6a1a8435383c508961d3a30fc08d0e41186e2248461062917ee25784d114c1174e2328b7d019e135427945c797562a0c03480cb107221dc46481d50d2a1dac04686e085cb35d469b85330b3e153c28883c705f20aac1728256862b0c5405b80b50cf619e433483c90d050c563368401098e02cc34f86a1062a1a9a200c71f0e3a1c8c1e4c4c3062b0f043a742e5895e0f5c0048253871a126417240759aea167c28883d70a66153c69b82ab0a12094c1e38469095e01d47388b0d09e6124426984d5099e12342c682f9070a29942bc8c570a5e396c280856303e2080c10782e500d215f416f80cf01d21aec1798315011a1c24373851d0df90c5634d86a50d1a0bd60ad884885e7228451388a480eb34dc299859f0a9e094c1e384f70a66167c2a7857108ae118423284491aea12bc28883d70a1215142be85c10b1a0e1429781f1041a080c10786bb1c2e01d43d287690d7e1d7c3338707053a005c01a82f3011a174a03ac5990c32186c30f85fb0b8e100403a86710dbe1b6437382f5053a0cb418a870880eb023435786930c761a3401a83c900e91aee3d887b30ece1d6c3bd86bb0e020bd414e8315166e166a1e3c2ab0a6635e427b810f8abe15e42748d1a813b0aac3d287690d7e297c1b0809d005e003c383810f0ccd094e69b824b04a60f1c69b824b04a635d42cf851107ae14cc2a78ded095e13cc2b884f70b8216345cfcb9f05c9385e25484a70e0d0b9629783330a560b925cfc4af093238ba2e0c5c1173d37b62cf85330a9e35e46c8cc3b063e1714293c55f09ed0f1e6ba859f0a220f5c299854f09d20f1c44a8d78878f139c6ba859f0a220f5c299849109a612342c6838d0a5e0ccc1018b5705c907de0fb83c70a4d12062688481074a13ca1a4c50108660d22655cd910502140c74c4c85899e111427684a0968f385c6558c848be30b745a685f103412a2e13f812b1b8e031c5458b4705a60cec73781dd0416018a5a3c09f04452a2e08982c701fd0a1e14382790675159e11f82450675153624b8b3d14a20b8453b854d0b1e0c942b38a8a950713546f640ad8496376c5a9840d150602b40038e9309662d1a751c49306e13a8629d83f69c9b0b6419d409381a6024a725c50502d9330e003800904ad222e0328cc300cd1aa60ba888a8d0b1aa405b868490f721cc725887a8e4302cc05a87209c97106443b48958b7615e419c852e8ccb1474332475382ea1f5a345c1570016392a329c1a915f5004e3a9868b0026194a443ce4d1311035604680d4846f221c4568237112936562c38bfc862f0c5c2dc4303860636524cac99509f624b21c8ca89091a0e4221fc4eb09e210fa2a5c45d0a962d241124e9f89a213540354d798a6635e274ec53b1ce53a6e6de8e999d2a2d7274bc4871c7d381658c8b491c093a566fe8171182e395a749c3ed01f602b20fac4351c6a2eaa087c1f5021d306e60d8a689d230a0453b4e8f89ea154a746c3cf07ba01921b0c53909ee14041b04441869e11041a64e8b89be018464e4e8981b6031a743ca7515460bf40904e85819a2e042b5405f87a6017a632c24b18c93a0e1258c1c847b08f46de4c0583ca3012740ce57064e03fa73fc2bf032905ae281817d04f205aa73ec3d90a2539ee063842d01d939e614a817b067539de199827b031534261d18d088c5b09c4316405980de0162736c5411cd939d60918417019d33b611e8cec9ce71404219886d87ee0a6e1f9835118861344256886c81ab0a6c05a80d494d30be45344e7189a20f34279443988720eac1a54e6f83ba05a2736c2df1cd3089c7348228884b14ec1fa83f308f610942794e6b89be2b0a043c10702020bf45f0405f80be021a734c29f034606845d78b2e843f087410f85b09ccf14140b74e65869e0c2c06480dd06c52d065a080ce9cc7018c728806a9cc330141428327018d19d608086750209010e59e849716d20b8c021810483b306840cf82d70596076419d4e5f881a2cf2525ca4b10ad397624983f49c7f06246d58dcc9b9338fc09c8dc88be3089c6168b2e8827150453b8cab0825156e262855a8bb30be418c85f0821f043c01a85d89cb70834297426f8532056c13745cf895202342e744cb861e132c0944c5b89a20ee212ec2e904ba0c6c0cf4c418a1e31042894c4584d2057a06cc2ff067501ce03980d896a714d420683f294ff0bdc62d474f89562d4c2cd435b86b60ec453f471189aa04fa387c3c500a21a2626586048ceb0c740a045ef896a0f5427945e787b231122adc55b0b7102c62f380b10d1a02dc34440b1816202cc3a745e78e2219d405a870e8807100c30c41af8bde179c0d74e59805203b24adc42f0bc613540644849909207544ad4e5785f20c6c19d4e5599be12641718bd29ca736dc19d82d717e939461e98df49c9f36b461f8435075a0eac1f88c8d1ba1172e1d181d700b5133609580c685730ae426682bd057e049c2e585b8827704ec09f4885910a24fa726c98507fe) (ReplayFast.packedGroup 6 0x954023404186020aac19d830d0a8a043402087b10f5e1e443808a7f03f20a6417b8b36821b043414c81270b721c0c3bf87b70f6a0bdc13785eb03e5049e31286270c2a17ac13786e50b361df2086c7950ed614743c5404186020aac19d830d0a8a02bc5be808b04aa071c0198041021a1bb42ed8792821b02dc14c864f0d9a1cf439d81fb0c1d035e09380d70b72189431586150bc215bc3af87510e261d343ab80b70995035e3b087650eb21d8c36e844b01ab0f0c3a740719a6e14cc2cf854f006a0c04155850f0ae2014405a833b0b7a35e42c682db099e13042758c57029e01242578e71063a395c534830d0ab214242a2857d00e2035c09380d50b721d8434887650eb21d8c226810c81ab189431386150baa15bc3af82f50d1e03543a841278eba1d2c28e875481af15642be82f301ae003c00b801106c2179c32e86590cc2197c09384e281af0a74187831501ae174431085b90e4a317438d4315889a114439c430f853a0c3c18a83170c4e175406b844d08a21e9a18ac29d0f561de43c7844d18b90c3e14e830f062a015409485df0baa17ac06b826f089a11443c843158dd61dfc3c284510786173a187c3170a3a189c2ea80d7089a11443bd42f385e619ac337851d0ce50bce18f82f30d32147435e42f389520bcc18a830f08961b0428e869a863f1ae434b85190d6d0c561e186c30a3a1a72187c25314de1b12179c2f30cfd01c669b85330b3e153c01a83010556143c2b88051016a0cec2de8d790912163416d84cf063e140427584af18ae18a403842f38d061a0433d8127878603ea086c3c304a501c601a8d37060214cc2cf854f05560cec2c6831d14d235e42578e711cae0b6415a8069024e11940aa8185016201c40188789002e0432093cd370a66167c2a782ab0b1a395c01a830106760c7416d80491af211a453482d90bae027603480cb056a0694179804f032a209a028c37f070613cc24685bb1af1013e034809d062a11942e0804f011a049c028409d80d202741c2830f105e042c3fe8a270ff50e161c286b50e4e19ea1c2c61f011a1e9a027c4650b8202343658649009e1b8a028c6c700a21902187c465011a1702093c4650b820154029808d0c7d04363eb8ce10f8502d6299859f0a9e02d4293858c81f7112c12940b58a6613dc09380b5006a07f40de81bf0a66167c2a785710ab2143c69b8301055614242a2857d0abe14042b08d7900e20e1424280fb1ce203bc170838d04ae0efc045810d0f621e943dc8e17089e29ba086c10d0dfa1c1428d86e6824f02d401a81bf0a66167c2a785710a1e14242be8a650abe14042b08d7900e20e1424280fd01f639c41c687330d9e1d04395873f0e720efc264844f0e9d02d6299859f0a9e143c20b83850a4e34dc01a83010a66167c2a782ab037a0b8412b808b167a03bc10281fd0ae2156428785090a8a15f46bc80b5090a124407d84f31ce22a241df81270ac613da093c4e50896049c262830f08020c442ad86250c2a15bc38c851d0e69131622584c7016e1312093c44b024e100426384c584a61e343b6851d0f31100620086c8824f049c18783110ab6131422586250c4e18542ff84210ade1cbc19f87348adf129c2cc430f8e8e043436841278896131c1878253024e0bd42ee84a90c01139627284c70ade02dc18781270bbe17842f5862b0ab61d74137877e8adf1bb4086879289cb1b34086873c84a7129c1294385806a06cc0df83330a66167c2a78d7b1756291c1c2855f1af10ff627684f107190c7e1558533067629a418f8d790ade15e42768d7c87f716442c684d3093a13bc257850f078b0824297407180e20f546d24385895e1274275838c85e70c040e181c505aa095a129c4e50c2a166206ac44b01a907c61948b2e821f167c299820915da0cec2c685bd0a5e13c42bc40b58b3e14cc2c68d79095e135407e849c80eb12bc6d3407188c20d6201acd75021e35e425784691a6e167c299858d05f201d428883d70a9e0aac28485450afa299417985791ce213cc2ac8c570a5e396c28085630ac2130424884d5091a07c4101820f00d2094c1258c33070a174c0678035016a0c5423285c107f60ff404682f50b32184c30c861d0c4217542e480710c7e0c5c325407180e20f1406b829d0da9170627185c10e62013c3ba45c180a2014c38b44e38cc6199432b44658c1218e431880550c650c5641b8a27106902d623283fb07fa027404683150d7e1ad405a863a862b1a1418a80b714de18d41e286a0862b18c4341867b016b0f143a7409d8dde19b405b80b50cd100d6034857d078e119401a86ef08362204712882a806b0f5c2be84a9062a138c225844f08a20274349863b006a176a232c6bb0e4219f405b86a2862b02c41ac838d00620c5401987c90bb61aa42e6873e878f21cc513887485eb1bfc386851d0dd10bce299859f0a9e118423284e91aea043c6bc84af0b1a01d41f185111a6e094c1258c3305c20b5424e8567070e083410782e580620032129c5330b3e153c0878d791a6e163417c82ab198635d4257859f0a220f5c129410f9aea167c28883d70a66153c08784af09a613cc2b885c109ed043e6ba859f0a220f5c299810f1b2101d6299807509ed043e274889480eb167c299854f00ea16442c6855f0b8101d603a8d3704960be4299859f0a9e14446ba82ab05ca)))) (q (q (ReplayFast.packedGroup 6 0x7b2212c53b084a121c1fa456f85fe31a21a1c3a7068515b62a182d488ab116c22a8baa8ac738dc067455b9a0a0412155c4f50a9e15e419a82ab17ed153e27a8e8f0ab6153a2b0cdbf0279157e2a18e688ab70c142d7455987ee0fc429a883e86b30f541ac4527860213cc17683728a3b13cc64684248163222c058834c8a37373c19d45198b22011c2c54297852e011c58544e583a62ae2271c88b01121dbc1998b3089030dd4240837689c312a41a484e106e901d61c1837f00ea2e5a270c3a50601136615f8ce089a710cc0234201953201941008b5489972f642578a7c899310ac27944c78a7e13cc586843107ed131650e843509ea0d42260c2c309810b5628283f305aa0fda261c4951b5912263f2848912dd130623b8582895706b466a4301890e0c02254c38306fe13ca24eccd9093a0b0c15f890a893b2974483448982ea2502232c17b02fa0cea228c06f0b95113627d8a0488930b4419d443f84d22ac2210c02908c60d8a200c1db03c62cbc72b81a087f710ec67a4025804a2e321efc33b186201f467743cb89ae01921e4c2c516ea0cea1e3c56705910c0e1708a51190212641818104878729145628aba877f0604737424384863122054cdcd16ba31cc08280a917bd0e6e5758104871b0e7c51d438b88322dca1c4c499020d0e162348a288237046c2598de085e70bcc11240d986360362016c02d018d0726184850d0391027e154809f01d90d860c1816c83e307c4112435b87462a82164c2c9172209c419d4349987e0ddc1c184f286870ebc279432b855a306218fc3970a450c5e20e8ce6862b0df464143138716181a06bc26701ad0a1e1438c6c86232fb42e1430f86f22b745c98a7a811b0c3c0468846861f07546cf430d84ba0682180c47b09e50bde2a8855508ba2d2217acc9505020bce74a8228853336c406741278532049a177c28b019d0b562568c131b410a761998e80853313ac1ad426f9bbe004212ac27d1c11094e1508e7884130eb462641fb89d638ea0fcc3311ced07ce3168bd483e30a9c52b41bf8a7e39720a7c3110ab504fe162839282530bfc6ca412788b617ba087c4b1194104362708d3e81f714cc68d40eb9812392a06bc26b12e9035621f8da8802f0d0c05e801702bd02de1be8b5e816b07a410082ef03d902ce1ef8e7c816311541ee84f2813b074c447408d83a62132042c20f1b7501ce27e8a1280e30cdc0f3405583fe079a027c4fd140500d611a8216802300d40088209186e013a028c32906361632027c035002234dc18085330b3e153c15582090676043c27b852f09de13ac27885790b7a15842c68d7905aa0b6470e830104aa0fcc0e38b4b0939012626a831d01fa04fa023c4d91a3101062c884d30b19004e10f85b106320a3a008c59f0a1e34dc01a83010a66153c15585090a8a15f40208579056234446d984f109d2112402381f1009e0274028838719be012402a801100e200c405a8d1b1a7e17142c4806906662fb419281c7019602c412a80730026194441681d510de200c08588b280e71f2c3de810b0f8901c63018bed14b1004602481730062004403880170fc901c60b9803100e200543f240118092004403886ad0d661abc35880b70d550156103808506760cac03540118092035469f80110cb61e7c3cd87a10ee21ca42558054802312a404680110cbe1e8c3ce87730e5a015618980b30e1d004600886550cb219341e1831300aa197426180b30c0900460fc829d002215b41e5807281ab191c37c86f30dee1bec05b86f4813b34dc299859f0a9e0aac02380410af213a468c809c816f0f2c26180fa813b167c28780351a6e14cc619854f00823444155804703e215e427484f109da0c042c8809d070e068c6a481c6816b1b5436986d70db21b6c26183c104a502765d5849d14ee0c940e2838c80e318ec31786390c6e0f2431e404f8b3e010469b85330a9e344415585790a1e00d4027859106de01445d583fb0b6229da028cd37006a0c04299859f0a9e0aac66183fc809f011c299859f0a9e34dc15580410af213a468c40478a6634dc2cf854f055600d428780411a2215e427684e90b1a35e46d98051008e0ac40278333037a06cc10282071af600c4125800c809f14cc69b859f0a9e0aac01a850f008234442bc84ed09d216346bc8051008e0c0419d82d9009d01466bc859f0a66163469b80350a9e0aac24c8aed037e0ff2027c155038d011e1c383f3093901062cf850f1a6e00d418085330a9e0aac2b88051016a0cec2de858d1af20ad416d82d914d2395c18e8469095e39c40248041093a2a241c484f30bca0d240e384f707b209542b08b7d009e02741e38a4310fd010669b85330b3e153c155803518ae143c2b88051016a053c180833b0b7a163416d80491af212bc738831d1cae29a416c830d0ab214242a2857d0982133c03880d70082043405b80d5015e011a06ac44b05ea12a406a80eb0e8e1e1c3dd805507861a22075c5b90c4e18ac2ff85e10b9210841cd83c302521d0a06ac78d0f5a1ddc2dc85e904dd02de225856f0c2618842ee80eb0bfa16e409380d5016e04a4129842104de0e6c3bc40d58da21d1406a8736824f1e3c37880d50f2d043618082ab06760c342a2810d015e049c2b786130c4217742dc87ab0e821e0c02a8128824f1e043dc851d0f510436180804796fa) (ReplayFast.packedGroup 6 0xc0e2fa831513b107de4e781c980aa271c32b801107f22d8a046c4fd139101565bb808d129a023402a849919be32045cc89ce80ab023402a814f96ee248a046c08d128101160228a74811b02340e48a250ca104b60d68a32811b0234181863d025a0ca4640849919be15f41d3839706820d1420d814f072a12f453a88be829f0e5c28481d31466148c2908161029e18340fb412d811a04b4194463d811a0c0c194812d1902337c1e68499067a0eec26f8107056a2862096c12d12610c0e181808d0652337c1d6893a860702341818329108a337c1cb849909bb07440cb8d890cc50c0e04683030652337c09683ad125d0ca632f808d11ed0c0e046865f06060ca40968843125628c4134865912650ca632f808d060623c4479843f0cb223e2181ce6d060623c2046c08d0392337c6408499025a0ca418184dd0c8218f440d4641800625ec3ea81750c82040425e83430c8e2e3c463464781ba2c8a26ec08d03920c0c194812d093232043238087024604ac31e881309ba2012323c97b010e1906091812b118e1376133841b017d0ca60e4808d19be0eb440a808d0392337c1d6812d0c7a2602046c4dd19be0e5c0968329011a20443ff83450836105c3318abb02460984067880689bb0ca432f880a8653072409686468393197c48b412d893232041718b4f16d2072472a83290b1d02360ac812d09ba190466f84990cca0eac324808d0cce19a453988328cd3361431e88048ccf231c5b8884c8ccb214c5b888d08c831374096865f10762dc445b44dd825a190466f84990cca137431e88128ccb126466f866507561374324897a8ccb266c209898089bb1504170866509ba164a332ca7705c22b9c083464985c62d3c64e81068c83197c485883b101239b448381a9160504b632f891719be320424c812d072e192432081470ff11906640849919be0e5c320864982b22134324808d0006017409180868cc7074402e412d893232041718b4f16d2041c0e4812d1ca919865e1833b18622dd232fc0551281196629c86588cbb140467e465b86ae2a2232cc4f71b2e2522319c3f900222212246c0030fe5082627d88d880ab0154104848c8b1713ec4d1448d891a015640d86330b16196402a40cb8246032a32cce6d0cb2268427e8d6515622dcc13084170ca2276c46b8b650021196644f89a109fa08d451689db07f20044328465789fa276a327c235164d162e40d84818c7a261a1efc4fb14210e4627e89d2818313f44c4405580aa0304104cd410ca1030602a89bb02b203041048bd9075a12241c883d91c46019a1c8ccfd0a0213d453e84cb075a2f645c683951842019c08683911a8e06642c643918392161c0d042099376015473680c10412343c428843f10d5082668782970fba10fc3fb40c1937601542c5815901de12045ec83ad099629f410484a909e60e441ec834b1842019c44580c1039600c412dc17302b9082667e8e6d0a02132c1d68bd90b1613c41ab839504120d2c5e180110856116422b888b05260f7c001825b00460aca240c9bb0b16193c24086558952194627d89d88c9f26ec02a8e6d09e22a3442c835716b205cc01880e11342193662a88d68c9710ac070813a80ab0154246c159130e00042448cc680db13f442e405593760154326864b14fa12345ec84cb075a1d4c077815d0396019c03683d909c613cc215834b06a600743ea464d80aa1934325c64b198d193602a86488c9705d431e87c08c931f5c14b884e80ab26ec319815901de19245ec83ad099629f4234848d00aa13cc1ab8d4d0695192640d8647930e190632988588c7f2994269463d835228ca31dc43f138118e62cf825e8c6f13a409d414795f6051c705463589f626f2319cb77139d01561d6835507b20d2c610888b00ce030409a805500610f7e1ef8c3105b2068a2c5c3ab091a0de20dfcbc9037e10bc21184a887df13d4249858b06f230fc1a383ab07dd162e2118cdc89a713f44df429782ea2d620dfc1bf179214fc2498c51085e0a5c25b859109a6162a318c469143918be2068010852315ec56782a1175e0a42315c57b15de2b3c0f08277050a2ef22f5c53f0bd518261b6860907d518a615f860715c6065a313c345161e0db2312cbad03c215ec1058d808c43169c175440b88fa102a30fc1d319e10d7e1af82ea8c3b28cc0a38cc68c370ccc0c646198292085a14dc435053518561158c908bf717ec1a74613818e2f8c066460f8c5a303c6e543c794b60f1a17ac53d05e918261cb8cba8c0b159c6ed46018802068a1e4c4a505a20f222ffc0d1019917f62a18249163231cc17b83190252161c2d38c6f05d5094e29a8d1307ea0044129429b8a6a0a6c2f145fb8b860d322f7cd07069517b62a185eb886a0a6c50e45e9907e2d122f3c1b71a01094e25884a083f3092429b8b1905ee07e413f825305fe089a2f0c4050849177e23e8de08bbb0b7414145db86ee30fc68b45d786da17b41f545d5834201241bc45d387da32fa2e8c1bf17560fc424a825c8b9f218c1d183a113d9173615f82188b97326408345c985f20b9a2e3c0d31119170e2118d068b83021403144c989ba16fa1dac4d709920ed209dc13b019116f629d83f51b563a8207dcd7909ba03ea2ddcb6b095a293406745b986aa13ca073cdf901cd166e1e285148b330c245fe83768b130f441ba4583866e)) (q (ReplayFast.packedGroup 6 0x9840918a408cb306dc0048b9517e113e646d84f911b1192e4d284f9134519261d08d0c8c83150c09789dd176e19942348a1d11ad01ce03989448c672bf4328894e8c5f0f0c4ee460d8cae25022f8c60d117d17ae27d84fd141d0b26138827b05920cec182821e8ba7150c24b8b3505c229dc60685928b8b150c16e8abd175e312a2e1c4630275014e4fd837d165a014c01d45bb96522762097c96f025e16b62828ad68b3313e443445859b6e14140db84f71636144428984bb0b0a0e4c2d64575928e18a449644298852251a262c53514a51236274864a890b2e0c2cc429d86620a72240ce4f0989095600582548323139c0c8402587ba0092164ca5b0591049e22d812688a7133c72143ed895a174a06ac3ed01a90bd628182f48867140c66540178286005a009c29f00250ee63208936825f10cc1b2843512de141463b8c43025e316c1dc8bb91cca1562219c2b312de2684229843313be105c46b8cf913b9114e282836518ee310c1dc84e917fe316c0018558828b0514493442989fa27a2205cabd0be20c845a643b788f22eda159ce2912dd099e13382ed0322145a133cb85038a071c0fe8360832312c46f98dcc8187098420b80c3015a235c0c3c7e515ee227a097c4351886316c1dc84e9025e15643248bfe82eb13644bc414589fa25ca079c47f1bc100de01b81948157005c31983e8802f01544e3801703921212040c4370bca03341fc8cd0802f120400b848509fa02041e1853f1ce6284c31783de810313f421485090c69005e040853f002e12040558235164e26ec73989dc815714fc44888a3087e39cc4574081890206441db401780aa271c24080f30102377448b80ab090a125c59a8b3d1cbe000c20b866711ae099c64480170fe902ae24080811bba245c0c880f302b202ac2428497167a12fc32f8001091102ae0e48a1711cd020607985bb028a064404089cf092e199c59e4081828a16ec0798481042606440ac81750a7e125c59a8b3d0816397c0018453030e134c739842f0b8602ac05080a7052615d42798b6d020a0acc09882b5059e0cec0408e2b00cd05d64738175091916ee2408ddd122d05160a28481032233fc48b83b70a7e125c50e89ba876f27bc4558235164e0eda0a2c4810b76051448b889f167a0fe459a8417046a2c9c04c866311c22dbc4764145857a065464f8235028a2e3c43c45bb8902064447385eb115501f603e8062897f199c32c44858322273a240c5bb130e12044d0853f144112060c885bb130e26bc1aac541144109be1aa834a832305640c885c504de000c24484fd0ca2276c00883f916c6245c7118b4e84df06442e2826f01e612fc1fc8b63122e0b8c60188d7090204ac5518e35090a174a25fc4fd0ca200444ed448187f212fc5b1891684df19b40ac89bb04de000c240426f81e60644336805502b209bc240c48902be13f413489db1b3a2772137c3e30c3213f432889db1b3a09ba0c8c4810cda261c40d81590002001c244889f046a0642100c2011b8519b62dd89a10a8228844c3466b946a27722ddce6d134109be29980110b3e010413782d90cc2037c6d180cd0b761462334c3f907d112fe0218b4f05c62a8c25f8485197d12fe0958e41097e037c6184667814e29d2331c10904ce2c845b6465f825629d432c803d1c46018a32cca7509723a1a329c0dd1c8108060958200832305340ae81910431193e2488133020112d625a840e82eb05d45c746478832106c46e46318fce340c3f5461991ae17ac44f43b79a1e2822079c859076e03cc00087e502ea382a1dbc0f30ca6206a079c0f3122e261c171804309fa273c4ed865118760edc00845c580aa271a194c87d020d01461718b4f1b1e2da2020c59f0a660b8c5a780410b1a01442e240479876011c6bc40518a66167c02840f381e621620e4c39d0c4d051e62383310e2103ce0a381c900aa03cc32c861881e703cc0a38631039103ce14b8055028e03cc194463d9c6a0fca318c2971a6a14fc3f78e1b0fed03ce1d08a3116b203cc3ee82611c321d4a194c329052e1f6a30cc2970fc1183627e88da885327c431789f2878709a430c8c44828f0f0c0a381c90cb210a22f5c23516cd10a669a84290afa2dc45db88e108d231422becb7111d910a669a853f085210dc33183f6885314fc5db863113e90f0e02a81c9028e000c306853f0afa0f0c21489ec87870f0c31e8b668afb15f44f685010bd50f0e43a864f11c9051e0e480550786051c32c899c828f191c1e181c900aa051c32cc39f0c4d051e0a3899087870f0c4d08647968e07221e1c64700aa072432c853f0cbe022c21483c30cce25f44678d671365199e29f8a1d0cc711a45db43c381de04e433183c288533144219842917160fca331ca4104c228c232fc1c90cbe000c44b465f81de04e432f86491c1a0f0e29f86630cca0f0c4cb466584da28c2331c3c31195197e29f83c31121196619489ac8c9310d41854647839214fc4d583c3131d102e29f840a8c8313f44d8424b8a82092c741859f05ed03ce0e8836d0cc603cc0cb463d846a229a306c3a303ae3394518834500ba238c0fbc2611ce907260fb81c910cd07de0e481f7000218345ac41c990b2072402a87490be918360ba87f28afb34d44ff43298a8228c41e182611c322642181c53304dd07de02a81f7089a0c0c18ac4fb1039) (q (ReplayFast.packedGroup 6 0x25bc0798543013e14142b68e9b1bf62c6c073842f04e209ec2778266824b027c1d68bd914fa132c2438ac3072a01fc44540f39342235c1498c55024902c607980b084df027c1d68ac304dd0a4e04f81251a2a25ba092c293119e0a4c092897d09ca26ca092c12512ca0a4e14988d6868f14fc59a8497167a32cc2d0851885372cd424b8b3d020a029c25c8cb2852704944c38a1712dd09be1ba8a7d16960dfc243830109c6108c69c41e9813e0eb4249837881e703cc29a809f098612545b080e70bf6293c6da40b18162027c1d68a7d09960dd41f7848711160f641808423080a0d2c1ab846109c62d2c2a740b18a6a027c1d68d77085e02c423d840906e612ec68941bf974e1442092c125119e04942d681bf0a0a18a447741bf919604964d085ad130e277433889de81cf21b42178423013e16e42fd40af858611e451440a184d602f204fc0a10ce6027c2a185ed1d3a02bc21a85c301cd02be057826f116e20ec3398125037e027c057826f11fe19941d241bf815e09bc41d812504de02bc45b809f1d3a02bc2a189010cca1922092c0af013e0284282856d1d360a6c20b82610016001445c888315ee1f42057ce9d0ce6027c2f68543014203bc057843501cf28740648bab001617f423d865e815f3a7442c80a1013e002c33980af0abe38fc15a800908d2290c43c80d79452201a057c1bf013e02bc2a180d7119634ec51088c481af19cc05781e9037e027c050800b0bda150c1c080e701ae34ec4ae8a3104da265a06bc12501ae075451086770b8e1f4a06bc9610cca2662057ce29013f216433980a1015e06fc06b84350b86027a06bc4151d3a035c46e866712e9035e20a80d70cc6230a06bc481015e3a7420a8293068e19542da86731d3a028406b866511fe12f42618ac3187a34b40db8d311aa60eac6e881a10846174225ec6731d3a06fc47f897116c2130c5618be915be13243cc859712e5120620a8e9d037e12f220ac0af037e02842828adf0b0a16ea1a3c673015e3a740df80a101de0d1c21a809f890200140058ca908f61a0c09d84f50a0a2e046fc83f309f2027c2708c6b082913e60cf81a10636160c12e4347868e06fc25e84f9134e233432ac66512c515f61a584870cb513e627c857d12e913e6160867f1472230a25ec97713d6199446f43478ce602bc05085050b5a2ecc67d8adf03960e5c2c28a9309f102be74e84bd068e02bc0df86730caa170c48686730b8619f469a89248cfb241426c88fa8cab09bc45d88b5116634bc45845c3892a120225ec347037e3a74077849d097a25ec4b18c93135112f625e85c313d634bc4ba45c3962234ec4bb44bd92b228e44c54347815e19cc28283470d0609bc45c43478a0a02bc33980a101de12f41a388ce897b03bc28280af0ce602841a3867911950d1e21a8c43143e32dc00283630756170a057ce9d015e09bc1a384bd0caa240c4848a17121d19560df8347097a19544bf8967192626d232acb710cf2257a25ec1bf068e02bc13784bd0caa199447e465596e2241433888fa897b0d1c0df84bd0cca255c69d8968897b09ac33f8b33057a28c44b04381800a0282137c26f0ce50d1e057829b068e262c4d3867912390d1e05781bf05360d1a1b8c5130a1e0704630429b853619ca1a3c49d166619f20dfc67307022b5c2498bc9037e0d1c1b843818ce60fbc53240e78a86039a18fcb35092e011a189c2bf032e072c189412f950e143a050c8590ce60c7c050812f092a31444a8412f825e19cc18f838101421954340868d11821a2425e89328d1b0c7c0978dc9117d1a2669388f88d031a042af8e9d1c7e0ad471688f88d03150c7068a211265195605086730702015418f8e9d12a90286339812f098a19cc18f83810cca028445f45ed8a8604e46df8e6b092a28740a04381863e0e0449445bf9aa2380c2df44c5892a38fa18fc12f063e38344ee43a58a86157c2058e9d1c7e0ad4716891c863f0e0418f8673025e0e944ef88d712de17b425e81d70986261c54e8916897b04bc2a18673081602821d2c3810cca25ba1c0ce29025d0c7e3398bc915ae108c21783470caa3a8a050c68309ea0282097c12f13410a6e261831e814302846d6426f892a2d84261829b17cd0286243847b086a04ec1f98df901420c041c0800d074a09ba18fc49516c233ec14dcc3f075612f2097c8591d3a0a6c18f812f098a34d44a844c59252141434184c50be10c7e5b8812f1d3a25144938b7712a616d426c8505125a2ecc5f381cb063d04be097894a85370a6c33988d7086a1a0c27a8dad07e6194432b8487080a138214dcb7112de0a6c340850511ae1a0e21a8c43196e287c1d58481092a170c180429b8d0204bc4b5812f0a0a0a6a340ce9d025e1a044b589750d0619fc27e88ff12e61a162618ade8d072ddc4ef44bd8cea12f46e884f308460fc2340c50509ee14d432b467f85822cca33ec97b093a338233dc23518f919e615e8ce08ce704bc4e3429b91a60a6c046467184d6181a337c4ef107a12846e6466d844a111c12f833105d517a60c485e9175504be09788588b57150c58c824918e60c6414a83350b56368a320cb2910d104be74e8641025d197e6fc84148c932884484412f825e197c336864911b919b6097866796e2269a331cd351199197e32f812f1462192458e465f8cca04ba324ca310c92) (ReplayFast.packedGroup 6 0x5b6731816c87033a7c2b0806a86e711a41ab42ed9c8a0bb201bc475006e320a1abc4371d41035606a844509b60402180c53b05e70db4638834485db140c29d828b086e3a1216aca8b04fe04ac5528dc716750ace0d68e7e84df0b0413742a3825603b42b182a3075e10f2151c12b1c7207ec70780c6852719b4114428f8b6a130213ec2dd15a909d6087851484df11dc514425388ee28d2092c275024907d62de85e1060102b60568b531d06000c6eb41e98abe38fc15a838483371dbc1de4191868612a41ba418788e6175a09bc03f00821404093c5d708e6046e073896e81e709ac20e8c4e808327741e1804080d311cc553404192de03cc68a803f0082039c034891681e725bc28289870c52039e32b8d7f13bd037e1658121020102c65db83a103aa362c67040af8596066a04fc9a1013e271a055c44d1299027e00280af015602c4001803f1282277c30c8473013d02c6055862f128102be0558005002e2502055c96f007e02ac0028917016225040578657180e14c44ef8473057e356c53840af800a037c49680af0c65037e32880af130d030e2398608816300fc00280b11282000432b881b1afe06a473f89de816302ac00289171282001428280b1130e0a4409586248163261c020c6510cae21640208d2b13bd02be6a988311765019601483bd06a201940998dc28157271c4d08005007e360c308850112de18cc055801713ba35144ef40ab88ea00a44a28269000602ac69189de813f288c5bd4069876e216201fc029139d00be1be8368805300fc21a809f005e00a41d68d7717b20d2c27a812707e500a601489c6805f00a44e3803f086a027c1d68a7d0afa2f62014c0af007e10d41b280df03122eac014802f08a62d12017c029007e10d406f8bab0186027a014c02f007e10d406f8189175612b448b803f086a027c72080e1005217ba017c03f01be10d45d5818906ca150c0588159015e027c0778cbd168a046c1a5813708a629040648001000a09f401785f700d2079c1018c410c65037e0c380b102b2037c0798365015e039c4d4890b08f2324c4bd864b077200240058c531026224c15a8a28830f02c40ac80df01e6245c74e89dd0162037c1b280e70c1a09a42dd85e7030d03ce04f803f1d3a10d40958e41154a0a8c147833306420c64035806316a20ea404440df813e00fc74e84350162056406f800501e5061e588898681e70d94079860c81bf04ac7208aa501be0084147832100c503ce01f8435015e14d42f183f3197a2d141a584eb0842256a061c12b158207d2058c0b106ca030c4b740e7815e00fc21a809f0a6a178c5a983f308a62d140958e34818700fc21a809f0a0a31dc63a8bff076213b460984631c821c52058c0050c1a00fc21a853505aa25ba057c1e9138e00fc05784350a7e0fcc0f480b10186002c64d883d08b614ac1a586590b75030e30680b1807e027c21a853f07e62c1c23e846905aa10142638d0706960f6c1ea8d5512de005c4a08009103628bc4ec40af83d2271c05780b1007e10d429f8b0708d218344d0800b056502be01f8435160e11a459a80af000a030c0918987122e0af407c40af816200fc21a853f05aa2cd474e8917028a005c05740c3807e10d429f83f3001638d2058c03f086a2c1c0588e9d166a17f44d0803f086a2cd404f80b100122c1c23e853f07e610142638d0706960f6c1ea8d5505aa3a744b789870186245c15e8a951035030e4f18b11123102c604f803f086a2c1c29f847d07e6101468384c706960f541ed8d550c6502be4968b11128900fe74e89dd01ce027c07980af030e00fc0c880b111a60eb456140b181e6039c0578253030e030c005803f0322150c13680b10312125451089828163105c05887e115ee226a058c42f084603cc2a1809f075a02c42938495107a373201fc03f0236234c4e684171a9d064612980f3018600240c3800b01ce05640c8826f082e0a4c46b426f813e06245d585e908f62f6441e826f07290a4e1ab889e8323150c12485ab163231cc17b83190c41061e05781e9138d02be46b80f30186002c05782530a86061c20b818908d211fc229836d03220e5c64d8455069506465d58189013e09242028c731a0e13cc5c98e8d069502be07980c30526002c1b280e702b2150c1798423085e02bc1b9866f09e606441768be50b750d5e1368af706ad0dce2a1824918de16aa1abcc4f0fd902be07980c306ca0a4c004800b05e6105c0c380ae85e706242fe85e8815f237c46388b7100a02bc43841878186094c005818701cd0a4e07980c30a86174c0058293031211a42fe82b399361154511834a8527030c005825301ce105c46b818784da061a129c0050185046e04f8e6d0a8606245d584ad081632f4250834b08762d6c22940c381e6030c01f811a824b08fc112403f813e150c1d6837506f209bc2af840b090e0fec445806b007e0f64092876e8237039c14980e702b2027c07980c31cda150c2e2811b03122eac65e8b45069610ec5ad411b81e6030c0738e6d082e046c4a38d4f1179046e21780f30186039c0ac80010b8a245c0018e6d0b7e18cc32b89df1036271c44f811b04a611e42da810b170e1c2a073c2b301e5030e06180e7052705642448d1d11ad030e4b780e70c1a03cc2a1850505e615b421180c281cf039c4c380f304cf150c51040e78c66))))) (q (q (q (ReplayFast.packedGroup 6 0x4060f08add175a0f4c2c240dd93ba2ccc46b406980d2140c4c380db8c52277a05cc171194e0c8c0b6409b855e0a940b4407d9b2617c2034c0b9005a04ac034850301b60372034c069025600b404d807d08460c2a04dc0690202026c2118aa502ce2a6474f8cc5093504060168069025630145e8820503ba0cec08980ff02020ad40c64205999a018c03c816c831b108c54f8aa480d304ac016800300d203762818c6708662f440ee818c80d325040168003013611a4241812b000e0ebc1c28277050a01a419d81dd1532018c0b6836f1bce160c31940698256001c00183af022603fc17c82ff07d6105c7208ac101ba0ac427e84fb0322155c4f0402d805a07c468a806883e3078427284b7159a13d453d819f178e0b446778207067609c45e781f102d101a64e7802d00d2071e0f081a3178e0ba4198833317620c745694069805a334c03440f39abe23aa034c0f3040a00b41b281c714f60ad403489f51abe23b2102c02d19a600b40798365038e0a4450a89f7162623ba079c02d19a600b407981c714f60ad44e589ad1666238a0e3c1e115a204ac662806307a60ecc27484d109ae037c03b8e3881e700b41028cd3017312844dd403f81a602e2016c02d007e00b44a080f30186039a079cc7b138d03860ac8137138d00b64dd80e101e600b40e340f3805a038448b80f3131a38cc4c140f381c200b40798941122e355c17a8ddd133903ce070802d01e6071e48b89f91c66282a079c0e1005a03cc49089cb04a62802079cd57122d00b60168986817f107c5508b01017d00b601689ce80fb04ac551810105fa0b9c18c83bc805b038401680f3138e357c1ec88de805b038401689c71abe235a016c1c7025603841db807d005a0ef413b81670afa018c21184b880fb077403e402d82562f441478385154a05bc01683ca876f04ac07085590ace026a147c2610afa11a41478607076326746b589a6851f289c4e641f7872e019a070c98703ee03844a082f5122e37744d041a98352188a0fbc9cf13ba261c07089df051e245a070c9bb139e03840fb82ef9b26235a0fbc2f5038f09fc09583b705a903ce1d882ee81c325042b081c701c207dc4cd89b91386234407989c083ef25040fb8b4b072e162c46a8aa113a9162e5548a3b11b907de27d89950b160f7c46c867113c9071e07081f708d2071c4dd458382ce170428941c78cd6273a070c0e1137506066f381c7030200c22b6c3bf067503864a080e10ac2273c250c4a113b9158628182a39502195a0cdc48f032103864a0812b0b06123c241819b07620ef413b82850ada19440c880e10ac2390471e8b891a7a195a0cdc9410256160c247846905de0e1413b8285033615b41d3836f066e02240318ba3188202ac62084fb146a28420cdc2ef033613c415144a193be268425088d687370bfc1cd458580c639440448b0502d1160e04383768afb041c53581008adb0b9c19443af89d60ebc58f45678846126c2748e388ac32a3c2e480fe8ab3139c276843d0ac50836153818d0c06097c1068d6e8a9f13d4205452785ba39a427a8cfc88c7118c72c45199be2088a280c3050c7113960f08b4c822b301c08a44e189d604f2229ca65077103ae28280eb041a2c6a177c50302560a2c1778bd11cf50fbe01484e107de04421bdc10b00de28a41bd803881230b0423b8091158d03de1d68a7d08a6128a048c0f7012231f2264c12b099110ae282832b085609dc06640df81be041a0ddc3971595066e0cd8a9880ff38cc48b403d866206ea011c03d02562eb4264802300fe13d42bd44e18222125454243ef9aa62b0c24a8b61187a2f840808e6b077501fe568812b07de13445d6807f0765136e00084370bca04ac0038e3489932b745d683d3171900f60958add175a0f4c01e83b3091629d2260c48b076512fe3058c7106d912f624a85bc84e714d456f8dad08f6121c20e8190822312545618b61187e0eec2738e6b09ae04041ca81110ab106ee19c827307a902d654281bb070e2d5c05a8bbe89770ddc1bc8c3f17de0eea25cc0211c8110be2518378840b07845e3819f14f608145d7827705d20cec0958207175908160f08bc7033e29ec669842f02d20ba41028331063a0edc0c644b79b9e2b340f0827f09ea067c6dc8603044912b629b840a8943106c67c448184d6338a23ec4ed09d2126a23cc0e1085a3902230c32f066e07b45e3445b89a232bc24f443597020332217cad1075e0e12211c4cf093613b421e43d9873a2f2a1a3c93f128e251414788f4822b0c7c1a34045808a04541ec4027886e0a2c219802705d9108629a841d880a321a20ac4171435101e0e98ac8808f14fc58383f5008e146425b8cb2813704ac5518a7503ee0bf4173800d0632026c06343fb88d22a8c53a81f707de0bf417384f51bed0fc66e68bdd0311035655085f0814f0fd41fb80a7080e03521f7c4bf07e9009e01380cc87b736ac1fb43d9892a04ac0438b6083ef04ac5518a7505fa00f4173831b00c5045624a84bf14ea30ac1f88115172d011624a804516c1018666f8061075103e60fb80f887ab159c60e43bd82560ede06380cf01c200841e5843c87630a2c63384330a060ec46fe80271cc20eda06dc0db0516319c21981811cc23a241dbc12b03d50ec61458433004e031a1d4cc810932021a1d2c53d14410e160958b251549) (ReplayFast.packedGroup 6 0x355c4eb418d81c2005427e8abf082e06345a981c9139106364e78d57138d061e070818710c22ddc60388570716217a0c3c01501c213f40c68abf082e061c0d4cb530851061e4f489d718ae061a0c6cb770307301c0a5c9dd0716273a00ac015113d04de1cf8ab6824f0e8c290852300b616dc2f94015802a02ae33d8916802b00544ef4035846a085c10c8261056a05bc0d08173034a053200ac859002a00d407080ab029613d44558abf082e18f458384d50e2204ec1988df901d902ae0708015006a0cf411a812709fa086415a818d0b9e060c0558390824f08d410b8261026d005648b803501c2049c2818015115e120443c4015867a08d427e8219056a06342e780150681060e31389c681570c0c0554015846a06840d181a5039605340c1805b002a1f320c6c5030346077c4a180ab1852281a0c1c3a31525052e27e8ad714ca22b2093c035024e08d456b8a65046d049e27e8ad714aa299410b88e904d6283201ac0e1024e245c0a580350a0601a415a83e31ae6023418185f4806b052c15a81831ae600d456c8137051622a201ac035034a06820c1c14b056a06841c581a5006a04dc14588ae8297086410d823504c204dc2818ad9115d04de0b88613065603b427484591681049e09382b5001a2b54328412781c2245c6b9813714aa049a09bc503024f0f8c19e8219046a049c43a887b16e5049e20d8abe81c303844a0403988d201bc565805706ce048c01c8109020504760a58194823711a42ad40e78a6a0f6c6da40e19376268442c80e109b2039a07cc2c108ee2ad407c821a81c303844c3850517ce0e5c5d981cb02b2046c1518a9b13b9040660883b481e7301c18f40f1893232046cd8104814f0ffc07840738a062b6a020c9410ac2008e0398041004607240164073817200b2011c9a1005a01cc4a0804106ca00a40e38023052213d453d80a714f60ad4016802906ca008c60f88af166621e2053c0070006029c07e810080e700b403980b9805226ea039c041005a277c4ee839d1c662a841b6891707f6235a020c6330082271a030c12b01fd01060168b77128213f44d0802d1282277402081c7005a010432b802d0a6a127427b8dad08f6121c5998191083a235a020c029008a130c56184f7072e14d42698aa111b500b601680610a0a28dc01680610a0a2954039802d00c225046bf8041077101ce01680610a0a25046bf8cfd01190186016806100e6250407980b9072103ce055807381e60184319802d19a602e403940f380c218cc016811d024e02e605c80f2824f134c4a440f383c229ec16c86610136292431584f5024e03ca08ec0610c6607840168a49071604744d040b983c2292431584f514f60b645e38cd30b3e02e208ec1e114f60b6433082b5023a2a7c5e7411d83c22d3c48b894114f60b64330809b16ae292431584f5001a0474093c24f1c29047627e8d5713f903ce0f08a7b05b2198404d8a490c5613d45e3859f1b46154410681688173060c001816918360bda030c0f3128200b408e806101720e4208ec0ab01e701840798941005a047405c84d2823b03cc31a894081e701844a0802d01e6195c05cc2f514b615041e380110b3e02e419b854b0aa2087c1df820d1cdd03ce4a085eb00c2250408e812709f603cc2fa4127805a0f1c0ee8a671b72245c10581f7147e17d208ec06105ea25041c583de8227161c2ed40b985ea092a030c061139d01f61ce89fa80c301844dd4035846a2be401a4061805a301c030863300fa35ac039407d805a00441fc8cdb13b901864e38061139d012e08e8085009501864dd80610a0601a61c589dc80c32504016863f00c2114c016406180c225040168a6509fa37744c44061928201840168651144a044a030c02d1282301c27e80610006299403e891b093202e40958aa303ba2f445764061801a044c6fd849907520184034813119ae0d8429c8aed07361642089c4fd14ca246a034c3a900c204ac578402d805a273a027c1e119de39446fa84e115b900b6034802d024e07c402780070a0a31ec48b8941022618444c181a9102d044e28286111399013e0938069005a044c4a0891705ea244c0c689bb03e20bd402781371305013e17a804f1d0609fc0b6cc2302d906364e189cd1ad627aa027c2f51c660b0c0278477154d044e09381f105ea01a40168007031a044c48b8477040a262c51a8980840b11dc1618aad154e2082089c113125906364e18187871627aa09bcd6b1315049e01680691282071c003849d024e04dc483897b08ee2a9c4c58a2b0a062a044c44137893a04dc6ee8aad102504de5568808824f247c4d48ddd1319044e1a38069939e01a4016811318f62a2c17a8137024e14140c389c6824f14140ac8127139904de49e88bd128a30944a34113939e044c4a0802d00d22a2c17a81371382270c4688c25136d04de01680691516022c09b84fd11ae106c6118aa919820f9c23684710782113c2fc416d91a635ac46e4137939a237c20d8c23155233041f3846b08de0e6422784fd0bf1044e016806915160bbc4dd4069939e01a468a80690a0a044c09b89a9030e267209bc069022600b400385050aea05b409b8187130504de0ac82bf026e2ab440b416d8a0a15d40ac81371399044e63d806980d2268205cc0b9025605b2034c02d00d2001c00184c919a601a453d82b501b9)) (q (ReplayFast.packedGroup 6 0x6940c540b78012271c0c48179039e00144f4881f02861fa405b8176839f0ffc53889de8313273c08dc5430312102c08d41b18a8a16ea0d7c2411891062648b8189017106ae1018e568313062408d41a9867606c40c5ca3d1b950626005889f1686062420a8098831307a44e341798016227a04cc10b175606241fc846901321854514411b84ce261a053c18b04a1028e04e8029190a17a204ecdcd107e04e2040c5cf0689006e00287e51342006c051800b010200a44478989110e08e45b38217164e231c130898b199203445eb4081801605e468789dd04d2227c68589da803726840d480a3003602044c3800b013a08dc053409d80162ddc66f849913b60e5c04e880103a220a204ec23904320ad40d784dd10ad02060058081111e26244c0881104720274483810b16ce2c9c463898b0132087c443409d96ee221c4c28c03039e231a040c00b0102226404e8cff10fd02765bb8cdf0932227404e83971552065c57f88708103020411980a799fe246a040cb770932276c11c8b6704320ad4551811b11a9006e00580810036260c44789891302204442682391a16182c5b38019118d006e0058159014e006c11c8ceb1a162d9c10c82b5045e06bc14d81aa845f248440488b7122220ec00c860a8037226c4008899003620a20d7c239023506ae584885710322b2c52589c4823733dc1ff811a814f207c42e89c9003626fa040c00b014e260c447898904722d9c10b8b27118e09844c58081110e26145b181af120d029e0d5800b014e08bc11bc233113d08be4e481c9137d029e11782331136200444e80a710fd08ce6758916845f207c4e489d3014e246a0d5c00b113e06ac4ed823916ce235a0d5c00b0256276c11c8d0b0432098415a8aa5018e305422c81aa844b14ec21b863c835306a44d041cf9312223c11c81af8256085c10c8b2704c20ad44c58aa5018e305421681ab866a03b20d4c98702f3187c4ef40a39342028c0bc89871a1e101c4ee417982f225ec0bc8545028626a440981d3165a05da0bcc179130d069e1d08aca82f305e40d4881a82f31424005814302f2208c40082bf035d05e6284854503a628cc663816109fe06ac0d38178825b164c08681028147028c4c389d9025a206a0d4c61f025a279201dcb2d06fa27ec0e58bb50075028e05189a082ef074c5198cc7032e06ac0d384ff02ee0aec19640a3844a261c005801103522ddc6468d29197e08ac051821704322d9c13082b5057a03345958499116d06a629984f7001605640e68507039e06a450b81c911a5073e21b8b3519fe245a0e6c5330b3e004410d8d751aaa05542a8845d081e13bc1e241af832e08640ca81cd039e08bc11981ae844b261c28485450016050c44f89df044a13fa116c9d719b627aa112c2bf0c0e065c10c826504c60734119832c843f124c1ab421b87fa12d20e8c1d1159508360b9822b02ad07be29681ef07c108160db85ba83f32ea42978b9b09de37bc5f2415b9862068c0ad819e83ef0bc4201859c83bf0e744c141c78c8e0faa0d4ca1711a106361128de5044d061e160859482b706c416b833a81ef00a407b414f82fe07e20a5c029088104e601483f0824b0cc412a40e180523802065c5310249010602080148047008c00a405986ca027a016c02d0029015e20c8616803b133c24d401b83a20e7c5654019882e09840378019067e007400d815b01a2032c02b401984c201bc565805902b6048c6b68018815714f420540159282005442c403589d60e5200ac0ab002a00d409c80e10296105c55f414b84fe2d740c480fd1555038607088d68273038400a80350272061c20b8aab11ad038600a8035195603840558015006a061c20b818908d2107c5db89ca81c3005401a84c501c202ac55f841f1a122472070c01505ea02ac00a8035029606340a7898b01c2272a0c6c035002a13140a7c015006a061c20b818908d2052c4c58015006a053c2af4187957e02aa0a7c2b514862472070c543157a0384679414b86b602aa070c46903122eec63c4069805218d201ac85901c202ac0348034824f153c0464069939e158403480aa823b13540a040e185ea0052055c0ab137502366a5808c815700542828d4b0cad029e15e8036802b00544a0405d8472029a00ac8591342017400a80e1138e053c32b405d802a038402e80e1002a195c540803480bb140c01ac9c7139e0e344ee4015806a038400a805d130e047415f81d51c420004093405d930e01744e74035802a00d400183ef16ee227c05589de806b038400a8003113e052c01a412796ee208a00ac8590cae03840938015029f14d409bc39f097d005632b81270a6a00544e384c309ed03ee24c8cdf180e03ea093c9cf01c2195c62b8ad913b904261cf8bca812704240494015934200540c68840802b0054070814f122e049c6ee8187130604dc4c641878392260a0a7c127031a061c1f1811d057e053c48f418d9bba061e00a8986824f245c0708015024e37744c241279bba030462b8ad9131501761d181d519c22b6455485230572017200ac91701c2061c00a8859026e271a00ac187002a038442c84fd024e2afc20b8b5313b5049e160821b04c231f4118822d09f6049c0e581710297140c0a54187831a21840c6818701c206a40e48864835321546ab8856831b061c00a80e1031a2afc20b81a9139a) (q (ReplayFast.packedGroup 6 0x34c41d58105052219d4215817b15d9040614783cd0a0a0ff45e0836302962ffc53a810083b700a40e6c00b0059070e014802d0016070c07585128387070c0148d0f03a6277444f87e5139e2c5446b41c3805200b40e081d30a0a076c733817d053505160058013004603cc0e181cc802300446ba800b0435008e60380228027004c72382e1048e00b45728413028a05740f1c017125904b628a851107ae2f02009ca7705c21504528829f025a14042c6832503c600b400982e114a229dc14f81e3025a00b42a0821106760c1415d8a4684230a7c19b825f0b3e0aec540412d8012006416281e314c610445798a5114ee0a7c2a082e1059a062c52d82c914a616c42bb8005181e119422185a115d639241ae812d08ce13dc24884f302ce14a40598210859b0064533896e858b3a444b741e38a820b842a6849703c6164215dc0130aca163215ccdaf08890ade466899f1abe2672157c02d12dd0ab62458133020d069e0ea81a6823b041408e80fe80e30c6c03882e683b306dc13481d885470bd40a742a190aa35ac42f414f9632053c13d860e85230a44733429b9c0e0a62148c0151c960c840f581bd0d1509660ab8c1705ea0962147cc0b174109a60be8c1702ad099e19d8da307a907ce29a801504ba2c6412481f304f6376c2a88c6305d6169c2b7425d8a6a2c641248c49050209ec08d814f0c1d07a613f8b18833b07c46db81b7033a002c0be81a102ae0ad4534822b180e08bc7338587008e273c0f482191356364c4e341e986ca08641d889aa833b36dc0f48db7033a0e4c5f941ff863607fc0f6425b83c2067a12bc00903e109560d18b750891065606380cf16720aa40ca424f94da398a0edc27703b5092e125802d05da008a125c2d5002908ee14f8dc4846f2a645fd8af484670e540bc413f9b6e04fc316851a846336dc0db819f034208bc06c817d02ae09340fc422f836e2e745f2422d995a095a07bc52701ed009626583ad14fa149c65a849f069613540128c20844f089c1e481b91862068a113c19f094a068210fc3c90346100411341f1802a334c0f88022841b36dc106405580320152106cbf503d30b3472641e38a7e078c41e83f483c714fc1fa8b07107e37ca0c0c2c1145102160168543002a38fc23d8487032237e422a800106de06040428c5f006106062878513061206020edc285181d074e01481d1800a00b20e7c017026906a615b82310431066e00c8949002e27da0c5c01912dd062666f82e3169e3a2c1c4417986ee30041ba417799620dda05ac96f0286010203bc4790335017e5ab8d5d070e2a145a584b1177e02d403b805e82c31094202851c82bb187409ac019128103d62238229019e2a9409a82ea814f03b45c0842d0ad5025e0c8847b069102561368aaf017d014600c860c803718cc00cc0090036058400c81b7034206240bb819f014e056418d8097001602540ae805103da07fc0ab822b0315029e0bb801902c205640db819f03420c6c053817902e609440ab824d01ea0cea0bcc01902c206dc711819e814f002c0bb801b003205840ac8097012a05740db819f03420c6c05381ed03fe055c11581890032062c0b04051836e00140d08a7d17b2014407e837f171a30820aec1b70342067c6b88d290406093472b40f58a0e080c2a384f6814f14c404a81b7000a067c02881db1a5a354c68f824d0ae6154c0ab840f197e0a8427483110ad102560db800503422ddc342825d066e029a00cc17902c200640ae8188803300646ce8176803326ec00c8161003606a45bb81891036273c48b864d02162ac45b98261082e033c066812301a203d41f280948357275448e826f13d5056e0aa8d20803305840c4815d137606ac40d801b02c205dc0c489df139e09bc326891702b6001442c80190fc906ae40d801b02c2062425e89df122e0b0462a8a2906e6235a0adc53102b6067c0d081e303b60b2c19d824d0ae615445fe85da82b714c40da81cf02b501460cf830d03b6029a00dc009031201440bb8d9d012e006c0aec43f13b9014600480511375029e19a80a680a3271c04b80510312057400d40518356025c00d8159103601f41ce8d5707b22aa41b6891913ca236423482e3154601420e7c24d0ae634820d5c1ab140a05dc29a81c7873a0bca0d5c07d103505de005889f02ee276a0d4c2e319be12645a785db0976078c5e94195855a055a0c9c99b00b21f620bbc18902ee08e410c82b518a616ea0aec1b70342067c15a81cb02ba083410c418b836e309c0d04189812e26820bbc00902c3025c00d40b786fa26f204bc097016e058416f8c5282c3261c1aa80968227044c2a840b7812e39b44c381770b75025e05b8537012e09246378b191bb6098416882c50236032c0d4411b8492376c58c853705ee15bc2d784ed1c0902de04b85bb036e067c0d081cb016e08ec0d58ba8816f096c0ab4097812e261a00cca3100322afa04bc17702f2277c04b81890b76074c6638a33032e05cc0d281571752149428f85b50afe33dc4f340979c1a05e40c4811b012e288429e89e913860ffc1164097831202dc0c583a503a6064c6638161034a05cc13081570456025c1ff89bf0716279a04bc3e7012e105c2ff418b874a062c2348379072e06546b189c0832b191c5b9418b99ee071c4df40b7930e02dc0bbc2491bb60ad458c8261032a) (ReplayFast.packedGroup 6 0x2040cf815903420b440f682030a22169444f805f056a0ce46ce8513012202bc02384e9093e0de41cb81cb122e2a4c46b404789520eac1bc846910b2011c48b40af8c2612342318439095102461688029005e015400c81590bb20a54079800d18c612342074081803600bc02a802900c2056423081b3010209540d183310122088402882670b4a2e0c0bb4091805e0564230801b0102095419881b307aa020e028802e8103006c0d9802f003205640cc81ed175e1462030c02f02b2118400d805f186a0b745a681b31b1a0ca2027cdf103d901360178055077610ba023ca4301ad006e00d802e808709ec114403584ee0a1419d402f809e00bc29a810112de00d410680471b6e03ec62b8dff02b6067c06c8e570aa100d6023802f005225bc08080050012041c6db8035066a03040268155009e14d456f809b008607840b3808300c2020426384f31a4210c421a40818a6a37842ef84091b31018601480b90102235c20f89dc808700bc080804d02aa013c04d853512de00a40238335018205f401a81690346098413b82a51b463484094804307ee105c22280c509ae2b7442c808111c23494488404f808e16ea026c96f0202011c0be8157049a16ea023c02f12de04040838db7036e08bc0cf81a101b20bfc0be80c102ae09340878047012100be027896f020236dc0178061036e08bc026819f034203640be826917f2055c0b3824d01220674008861311ad024608081b712de36dc0fc404f92de04fc080402f820225bc08a804f180e08340be802f03c2068c0b482b504ee03744d0402f820225bc6038009005e273c2dd881b13ba216c1b48a65071a141405b404f822a0404004804f022600be40d802f10b1013e4b781e1022a04440858101000a00246db89cf1342013c6678237015e277462c8916809f25bc0f08101000a002446b8b1513ba140c0608d610af6024402740af92de07840808db7000a002401a8237137614140574115806a271a089c85b13a234ac4f241118202043600287e48217227c083c00b0201020e1c7808306ba07ba080c1f112dd034629b821f06620ce411f83d5054a19a42a9405d901e28a44444035806a01744b7409b8a6a10142a9845707e502261bb8275034101760f8808904620184008805c811307c412b813f139e026c42c862b0986022204dc1f1009a040402e408983e200146db810c806b25bc08583e3005a36dc12b80890462026c068803504b605440da8bb10675026e1f1802d011208c4083809b027e05f442c862b04b607840b4815509ea121417b85ba820f026c1f1802d011208c462b8cd30c81026e1f1802d011208c412b810b009a017425d80d10016120c198833502fa048404d8c570a0610cc12c816b0332047204dc9dd071626ea044c3e3005a04fc10680890c562994083818900ba2174030859881130f8c016820d02fa301c12b80051b6e13d45f5805d00c2026c320833103c202240b4409b87c600b427a8beb00ba018442c820d049a078453d809b0225043612d81e102a206d45d881690676022613b830f19de0e9c044410b87c600b463d810b01de017442c410b87c600b40858c7b00ba20ea085c00900162ecc67d850501a20cd408582691d160664194410b8a0a041e19a827718d9039610980b4814f029c07241018052044207dcbf503e103ce29b8549056215e45c486370319038e127819481a3394c1658bf4818336dc2818286815f245c4e38611139d02460da80ae80df25bc0ae80c080c306dc12d885880bb0134004800500ba00a45bb82310976121c23d823309e2002c2dd89bb18ae2b7c29a82ab07460d144ee83ed083e235c09d81470c7901760048005027e01742828cfb17660e5c0e5800b00c208346bf820504d1018603087ed0fb21f3c3f187bf04de1f1a030cacb1026206441188090122200202ec04d0012017411880358976116c1ba84a3095e00d202ec18300120014106800b0232301c0268db7010604fc48887df133626e440a89c1113201bc6ac805d021623444df8277049a0dec32282150c85008e5438c611b9900460e7801112dd004e21686528023004407d80608023004c011800900c203cc0a28010814305042738120811f07ac0b440618c1a00644b78c070c1a002c306801900262684080896f011e070c19e80a100c2216406880e308d2126467989c681c7183400c896f0026070c4d08101067a023c050810481a3183400c896f0026070c4d08101067a023c050800915d603442c7810d020d0346575849901a22092030c009154604ac24c806100160ca457580d1838204b2050c0091ad22bb416d82cf001609dc0be811502d207ac0028aa5099a04ac0718559087a0484327408f8142004c4d0860d00320404047826103a62acc06841d388d2126451389c681a3235c306801900262684080896f180e2774083812319d10286306801900262684080833d12de301c221800b0229023e30680190202235c4b7808f01a22de405089dd0a06387a050c41f0141070e0de81c2811f183400c810111ae2cd44b7800b180e227c20889dd083e09ac3c886a5011e322a0e1c17b0d150196014806503f60d341a883dd040104064dd810112dd052e00489408203070c014802d02020cdc0e085a317390406014802d1a1e00240ed81d3051e14140ec8d7f00262f84080849919fa)))) (q (q (ReplayFast.packedGroup 6 0x32ac2a1804500a200a464b827f00ee03d4210803d048a2d7415c8dbf05d5028e0108045014501c601085430046005404f8043195600a419d809100e231cc054806b00c60384103848b01660eca054c43b172604e2038c021004600540578543013e32ac10e80a9055a11fc0388067040e083c6f4851280e300840228029174a0ecc03883cd025e2eaa05ac021008a00a403883cd17562a1c28b40af8a86027c6558b5d077e39bc1058e6300ce2e4c070409f8086325c13f82d5025608ec223856c804700842a18043008a18b40d7825d181e119419d809f02ae36e401182030a21010e1698042813f0114010825d0a8606bc005862d1956303c2328157004604b404e4099898a008204bc0211c7e022404b84f108f6121c6558045029e001461c84e306de166c1b840978042027c71f407399c22162013c00b02a2038a010c0b9008a26840138087013221644ef8073012e09cc03980211b5a18a204bc045012d02660138041000a009c02080091342021c02281d507461f9456584d91045009e4d0809900a2009c4a080191096257400c804502e9027e2108020813302d4028815d130d01c62758ca2808b2ddc01489bb0392271a010c60d08d2121c0448021084e01145bb8051031626842a18aab1ba603d2010cb77008a008403889410016084c028849d0432227c4ee8239154e27a204bc051130e271c0e384f501b5009e013896e80e30394013c019128218bc010c0970032250400b8021122e014467f8986804301cc01384370bca084c02884db02562a947208ac1044a0a24010806300e2079c19b8c14812f01cc013896e80bb002c02e4073810202e40288073013214ec2818a55012e18a40ef83011305026603988d70172271c58989dc812f071c4e64073810202e403988d7012e277405c88d70426014420f826b1666157415a849d0b6614fc6f140979586389c4ee409183ba079419d4089890e025a040c081010f01444c3408182ba25ba03bc43b086218f203ac93d002e2732034c2bd00c32c5c0cb405f924e0574496405b805232140704055887604f2028c05500a2150c0e380b880ab01544d080830a6a016c44f840d0bca00bc028843f00bd016e045804c80ab235c05c805100aa14ec0e34055805e0144014805b16ce01544d38b1313350156024854300a200a402f8055113e02b40e384d280bf00a40e389c080ab00bc0248543002e0144014826d1572072c02f806913862d5c627840b00aa105c04c891680bf00bc55c81cb04da150c0288137017e216202dc22b005e01240a48b8f02be34741308dbd134d015601481c7102901460178019138e00c402880ad0c1901464d089c70106039c24a8917138e020c07384690062103429a802f00aa061c4ef404d809a26ec01889c7005e0124028801707b2277a028c9a10062271c4e7804d13760e74180804909fa00bc21f81c70a6a279a026c01b005e0064018809f001a227c0248b5715aa072c15a8c1f005e384c3ec4049826a00ba018c02f003200c44a040479a5a0d0c0c8848f06f100c602389a1004b006c018802f113e00940248159015e020a024c047003600c404189a10196089a023c01b0062011c02485bd090e025c27e84f102c2276a024c89f003600c4023802f02b2017c4e7802f00aa00644ef881b18aa09bc46b8917025634b4006807701bd011e44f802f003613f40ac805f00aa011c02489e7104227ac073868508d2060448e4049887e00ba023c02f113e006c018815900be08d40178055008e208462a81ab11ba354c6138c14808f2c9c0174025805e056402f8055005219740128049134100c602389a1006201346ce8082809b227c0178049846a2c9c4ee4031808e00c4024899b0c7600ba024c0470062020c024802f02b201342838ade809b26bc1c589a6809300c400d802f0a120154024802f0786217a024c0491a6a27aa024c3a303ae28c41328263035214842f9805a806300bc0288047005e0564230801b00be006429880310342068c0d981ed06622ebc6f88327030a0ca402485bd090e026c0b084a906ea0f4c04083cf0189012600d802f00aa0224026817909d20182018c01b008e00bc0ac846100aa01d427784f1187e0dfc024837507a60f3c1e88513034a06cc043808905ae0cec2b98531005e00640ac840f0aa608ac15382a9006212240a64087803600bc0ac846100be015400c83ef05d20cc45d78185018a020621b80ce80eb07d400d8179070614c427b8047005e056402a806109d215c4188804d07760b5c1bc80fd00ea021c19c81ed033e14346178da30101021e017801902b208b41468e8f010332fc2b440758ae200bc00c842d0ad2306c747845f0191018600d8383005e0064254840f00c21434617822d0aa9018601781590036017c02a84f90122123c0434047805e0564230801b00be01540308047010614dc73482d1010202240bc8a8d009a13a403a80c1033e024405b81ff01960d646e080c5805e006407482e4818314dc0d9850d04cd02de0238083005e0564057c5071a95024626f85d4811313bc1bf81768103006c6a58081005e05642308e970a0e14dc73480cb02c209541bf81990a250206295837f0b11011e017815908c2006c02a8081033e068416881ed0406011c0df8088808f006c017815900be00640068859005200bc02a80610036) (ReplayFast.packedGroup 6 0xb1c1118a6d02f6004400a8e63026600cc288811f0b52126c082403396fe30dc0334031802a18b4005801102aa054c1208031067600cc13f821d00722ba40ee85051752083c5d2806680730ca4050811c806705a41018ba8806309ec6ec80428047000400680231376277c084802e804700c44d487ed1046085c13080228063000400680c3005f17344cf40258626000200cc00d133e2aa446640178316004e0068007005a24a2003c15d0001000e0c78001930e00bc00c8001003600cc00181cf128e0b0469980f91179000e00680130002261c01780171baa13ec27e8033000e19ec00d83e907d6112c001401389f613f44c38001003600c40458007158e000c2258ab4800f261c017801713bd000e00d8033000211dc1608ac718fa160425381f68003006c01c84fd13b6001c4c3800100060132003c0411376261c01780330072005c01280010fca194448b89df009a001c40d83d908a2271c42c8c55008e004c46b40419b3a009201cc049130d00960128987005e00644a28001130e00bc00c843f12690096012803380022682012c9dd130e0f0c0174001801a273c01c898700020094736804101ee00ca01cc987000200940208e6d01ee00c45a6805b19da029414e4025938e009401c8473130e00bc00c860d01a218ca01cc9871cda277a012c0390fca261c0198003004900e64c3804f122e153c01c8987005e00640468940807300344c3802f0032250427d84fd0a9e0b74736811304fa352c5a6881f00da072c01c8bb6809f03bc019c987005e39b400c894110b2245c4ef8477176e0a5c4e380410fc90096017801902b2016c61a8b4d03fa013a000c025003600044c389bb1cda0144019886110aa357c41985dd00fd00ce4dd801b004a261c01984ad122e35cc4e34051804a006c0198987000226ec15084ad122e2b646b989ca804b261c01789bb003200044a08033004a12b400d8e6d13be216448b83a303ae2a6c63f89dd18ca235a00dc00d139d00060008987003600cc29b821f06620ce41ea8261130e00bc00c8687128100ce04189868037006c4c340019376084c01987e5001a261c0018041000214f4017801900ba24fc40c889d00a230b410f844c80bb261c055800d130e00bc29e8003113e010473680191226245c6118cf700ba28a415a8283185a22f410f820880bb00044c3802f0032203418a80d1103d016e017815914f22ebc61a8c8f1699015667e8cfb03762162025c27f0482088a022c27b05a6088a01ec2491bb614dc58c800905ea0a8c17b81290bb500ce0198005007a00341574033808a00cc3f787f71ad61fc2022c00d007a1fcc006896d001a074201ec00d02ba01144c9800d008a00cc4d7800d00961f8c0068e6d000220644ea89b913ae00f41be89d10006227404a88d500a206840dc8e33182a245a028c00d1cda0ad416e8917122628a201ec00d1cda275c01e82dd06d6245a01ec00d003224fc1ce8aa1072223546ed803d0c01012e00689f8808b00640198045009601444ce89b7127a01d41298127124101460228d6b006601140258019032624ec0cd84730c6a13f406889be8097057400c81e302ba260c0ae898f0832057430b898c808b00cc0258045139627041ec89ea808b00647368044809705744c54045802e24e2020c003006100ce01987e5000600c44c3403382ba25bc006810d005900a600681cc8047399c0b98bcd03962b2c65c8bda80430ad400880f0802b00340168b19049214dc1518a630502312408d400d8172020400a80210082002400689df16ee206c4ec807d138d008600689d9002a26840438081002a010400482b31035005600a80090042003404389d910363844639824913b5008600681b0802b18cc006c0b9004200342a181c7138d003600a8021006602046558023029e011402881f30a86026471f8063001a0224042842101360e041228090802b00540108023008a01440198081000232ac0a785430132018c02580af04f6071200ac033010200846558023029e011402881f300020054043802900b602bc13d805500d6072c0ee8a970c0900a60198081004232ac011814f008a01440f98001002a150c03c8043005100ce01180ad0041008e010802319560202011c023000a1832011c05d0066021c0ae805f12de00842a18023001a090c03882710479016e0108543008a016c65e405f8066021c0ae896f00be028c005860c80c70cc419a82eb1859017e0108543008a014413f8c9700be111c5ae8df905520bac09280ec80bf00842a1804500a209fc223835f16b9017602e89e709fa052a02ec0330102271c05c839d000202e4004807704960352019c0510066206c031806f029500ce04c8021006601ec71f846900ba025c306405d8132021c0ae804500a225e447f806f0586017402f407b8132021c022885913be34ec48b40638132002403b4015802a008416a806280970e1c6a1804b0a2501de000800700c600846558543008a01440518293013a09c413d847b038a350c01080451bde043c6394063802a00842a1804500a209fc03b829280530b1c054802903ba024413883d4805300a4031806b00f6130407040798042150c04f8043195600a46398c2d055a18140e2807903ba019c1d98ba5016902be00a80210a8601140288dbd088e2d7411f809105d6186c0b440778042)) (q (ReplayFast.packedGroup 5 0x142c48e80090036208200ec001005614140078019123e27940048823003706b41be8a9110b22ba40328b3f046d001600f801b003200144dd8059004a00ac0104005800a10cc0bf87e4800b0064002801d0fd6015c3f640158026005c0018015003f006c4d04015802a004c00b8003003e235c58a89dc803f000428188d701a6018415a82bd122e008c0b78173003e0d4c01383eb15ee02ec23482150246024c0814027882e106c1a789ba804700640698261017a00fc20d81231376361c30440218fda007631880008037007400d82f5003200844dd86471435008671885ba803b0034000801913a2002440c80530076216200dc1e90b7500664e38019007a16ea00cc9a1138e002400089d910360acc2558a9513be008448b4011812204ac128830705f603fa001c013002e000c00080111376006c4e3838b003227742818c0701b500664d082f513b900560868012802300143f280010a0a006c00882a30052271c0048cfd146e03ac42c8ce116060ad40d285110a262ea408f8bc5020a006400a881e80230004282801d133a008c00886291399008e000801d133a14140348920803b00042828cfd10b2002400c88130cf21364404801110450066000850519fa21640ea80548007004c0018016802b227c1ff8917158e277a001c0150006301c00d891708ea360c33589ba8007003400a8003139e277c48b800d00020d944898a9d039600640a9816502e209fc01a8c2311ad006617a83651c9636e40b689ba8007005400580090006003424e83651226006448a889d1452206200cc003093a206c0008037122d00560008011001200140058015003a008c6528319063a0c6c4dd81691cc6054442c83a1032a006426c89de8047000c0008011002a007415a80090b920b9c0e08157004e01ca00ec00b002a0044002800906ca00c4019822b0046216400e800d000208ac4ef8039005d0076095801c8067000400a8011000a002401981c102ae009c42c804100861fb40d388228087042401a4041801a00044cf84d913ad0076001800d0b9603fc23e84b3003a158a013c005008204ac013404180020034020899f13ae235415f8b330c52140c4ea404193be00e646b8473184600d606189ba80670004006800900160054018801106ca11941948157024606940de8c0f0066305401a826104f200e472589bb056e181c4eb89eb062e237a01ccae1000100d60008ae102d100ce0018039006a023a018c001065e0ca409880b110b100560048365006201141b28009006218b40058c0f02ae1194163804b002a047457581170a2a37ac2884015801a0d9400480310c5a303c0ab800508ca) (q (ReplayFast.packedGroup 2 0x10cc145853100c205f405382bd018e033448b812b082e182c42c4011800200344ec84190a16185c4ef4009800a007c00c8d83004a007400d8001000a0064004881d0022069c42c40118032360c48c80090a0a00140078ae9025608dc5e8829902c615f4008846919ee278200dc00d000200ac282800f0032) (ReplayFast.packedGroup 1 0x3896f0002003401640018286004c005800d139e227c0008013002e000c00c8015003e00140078009137616ec00889dd0a06))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19974 : (runProg 6 (evenMask 217) (s19974,get4 s19974 0) p19974).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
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
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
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
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h34 h50 h52 h66 h98 h116 h117 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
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
  have u16 := (R (R (R (R Z6545 u34 34) u52 52) u98 98) u116 116)
  have u80 := (R (R (R (R Z6546 u34 34) u52 52) u98 98) u116 116)
  have u64 := (R (R (R (R Z6547 u34 34) u52 52) u98 98) u116 116)
  have u128 := (R (R (R (R Z6548 u34 34) u52 52) u98 98) u116 116)
  have u55 := (R (R (R (R (R Z7755 u34 34) u52 52) u98 98) u116 116) u119 119)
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
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u183 := (R Z3820 u196 196)
  have u187 := (R Z3852 u196 196)
  have u189 := (R Z3869 u198 198)
  have good : Claims4 f s19974 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R (R Z6907 u34 34) u98 98),(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨(R u96 Z1235 96),(R (R Z7807 u52 52) u116 116),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2159,Z3758⟩,⟨⟨Z389,Z7193,Z389,Z389⟩,Z1401,Z2329,Z4933⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R (R Z7417 u52 52) u116 116),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,(R u96 Z1556 96),(R u113 Z2615 113),Z5172⟩,⟨⟨Z1021,(R (R Z7643 u34 34) u98 98),Z1021,Z1021⟩,Z1954,(R (R (R Z3130 u53 53) u57 57) u189 189),Z5575⟩⟩,⟨⟨⟨(R u66 Z178 66),(R (R Z6999 u34 34) u98 98),(R u66 Z178 66),(R u66 Z178 66)⟩,Z1293,Z2214,Z3880⟩,⟨⟨(R u66 Z500 66),Z7258,(R u66 Z500 66),(R u66 Z500 66)⟩,(R u96 Z1444 96),Z2345,Z4994⟩,⟨⟨(R Z723 u80 80),(R (R Z7462 u52 52) u116 116),(R Z723 u80 80),(R Z723 u80 80)⟩,(R u96 Z1603 96),(R (R u55 (R (R Z2810 u51 51) u53 53) 55) u183 183),Z5251⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R (R Z7691 u34 34) u52 52) u98 98) u116 116),(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,(R u55 Z1993 55),Z3192,Z5772⟩⟩,⟨⟨⟨Z289,(R (R Z7076 u52 52) u116 116),Z289,Z289⟩,Z1338,Z2238,Z4754⟩,⟨⟨Z545,Z7318,Z545,Z545⟩,Z1485,Z2401,Z5046⟩,⟨⟨(R Z775 u80 80),(R (R (R (R Z7525 u34 34) u52 52) u98 98) u116 116),(R Z775 u80 80),(R Z775 u80 80)⟩,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R u113 Z2937 113),Z5302⟩,⟨⟨Z1139,(R (R Z7739 u34 34) u98 98),Z1139,Z1139⟩,(R u48 Z2035 48),(R Z3260 u128 128),(R (R Z6725 u52 52) u116 116)⟩⟩,⟨⟨⟨Z346,(R (R Z7136 u34 34) u98 98),Z346,Z346⟩,Z1360,(R u112 Z2285 112),Z4866⟩,⟨⟨Z600,(R (R Z7364 u52 52) u116 116),Z600,Z600⟩,Z1511,(R u112 Z2437 112),Z5103⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),Z7577,(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,(R Z1869 u116 116),Z3033,Z5407⟩,⟨⟨Z1186,(R (R Z7760 u34 34) u98 98),Z1186,Z1186⟩,Z2079,Z3465,(R (R Z6840 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R (R Z6936 u34 34) u98 98),(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨(R u96 Z1242 96),(R (R Z7821 u52 52) u116 116),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2168,Z3763⟩,⟨⟨(R Z405 u80 80),(R (R Z7217 u34 34) u98 98),(R Z405 u80 80),(R Z405 u80 80)⟩,Z1405,Z2333,Z4940⟩,⟨⟨Z671,Z7432,Z671,Z671⟩,(R u96 Z1560 96),Z2734,Z5182⟩,⟨⟨(R Z1039 u116 116),(R (R Z7649 u34 34) u98 98),(R Z1039 u116 116),(R Z1039 u116 116)⟩,Z1966,Z3147,Z5666⟩⟩,⟨⟨⟨(R u66 Z182 66),(R (R Z7043 u34 34) u98 98),(R u66 Z182 66),(R u66 Z182 66)⟩,(R (R Z1306 u73 73) u81 81),Z2223,Z3884⟩,⟨⟨Z504,Z7270,Z504,Z504⟩,(R u96 Z1451 96),(R u48 Z2361 48),Z5001⟩,⟨⟨(R Z749 u16 16),(R (R Z7495 u52 52) u116 116),(R Z749 u16 16),(R Z749 u16 16)⟩,(R u96 Z1607 96),Z2882,Z5270⟩,⟨⟨Z1101,(R (R Z7696 u34 34) u98 98),Z1101,Z1101⟩,Z2010,Z3204,Z5826⟩⟩,⟨⟨⟨Z293,Z7100,Z293,Z293⟩,Z1342,Z2242,Z4760⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z7336,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,Z1499,(R u48 Z2409 48),Z5061⟩,⟨⟨(R u50 Z898 50),(R (R Z7533 u52 52) u116 116),(R u50 Z898 50),(R u50 Z898 50)⟩,(R Z1812 u97 97),Z2985,Z5330⟩,⟨⟨Z1147,(R (R Z7745 u34 34) u98 98),Z1147,Z1147⟩,(R u48 Z2048 48),Z3337,(R (R Z6758 u52 52) u116 116)⟩⟩,⟨⟨⟨(R Z350 u69 69),(R (R Z7158 u52 52) u116 116),(R Z350 u69 69),(R Z350 u69 69)⟩,Z1375,Z2295,Z4904⟩,⟨⟨(R Z614 u80 80),Z7380,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1515,(R u112 Z2473 112),Z5113⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z7587,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z3048,Z5497⟩,⟨⟨(R Z1197 u119 119),(R (R Z7767 u34 34) u98 98),(R Z1197 u119 119),(R Z1197 u119 119)⟩,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z3572,(R (R Z6845 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨Z158,(R (R Z6972 u34 34) u98 98),Z158,Z158⟩,⟨Z1250,(R (R Z7835 u52 52) u116 116),Z1250,Z1250⟩,(R Z2186 u98 98),Z3861⟩,⟨⟨Z478,(R (R Z7232 u52 52) u116 116),Z478,Z478⟩,Z1409,Z2337,Z4951⟩,⟨⟨Z702,(R (R Z7444 u34 34) u98 98),Z702,Z702⟩,(R u32 Z1579 32),(R (R Z2782 u114 114) u117 117),Z5202⟩,⟨⟨Z1044,(R (R Z7661 u52 52) u116 116),Z1044,Z1044⟩,Z1974,(R Z3156 u117 117),Z5687⟩⟩,⟨⟨⟨(R Z192 u67 67),Z7057,(R Z192 u67 67),(R Z192 u67 67)⟩,Z1312,Z2228,Z4734⟩,⟨⟨Z518,Z7294,Z518,Z518⟩,(R u96 Z1458 96),(R u112 Z2377 112),Z5017⟩,⟨⟨Z764,(R (R Z7506 u52 52) u116 116),Z764,Z764⟩,(R u96 Z1644 96),(R u113 Z2921 113),Z5285⟩,⟨⟨Z1122,(R (R Z7720 u52 52) u116 116),Z1122,Z1122⟩,Z2021,(R Z3210 u128 128),Z5841⟩⟩,⟨⟨⟨Z309,(R (R Z7122 u52 52) u116 116),Z309,Z309⟩,Z1351,(R u48 Z2255 48),Z4785⟩,⟨⟨Z565,(R (R Z7353 u34 34) u98 98),Z565,Z565⟩,Z1503,(R u112 Z2429 112),Z5072⟩,⟨⟨(R u66 Z921 66),(R (R Z7555 u52 52) u116 116),(R u66 Z921 66),(R u66 Z921 66)⟩,(R (R Z1817 u67 67) u97 97),(R Z2994 u114 114),Z5361⟩,⟨⟨Z1160,(R (R Z7749 u34 34) u98 98),Z1160,Z1160⟩,(R u112 Z2064 112),Z3432,(R (R Z6787 u52 52) u116 116)⟩⟩,⟨⟨⟨Z360,(R (R Z7178 u34 34) u98 98),Z360,Z360⟩,Z1388,Z2307,Z4915⟩,⟨⟨Z628,Z7399,Z628,Z628⟩,(R u32 Z1532 32),(R u112 Z2481 112),Z5137⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R (R Z7592 u34 34) u98 98),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,(R (R Z1918 u97 97) u117 117),Z3081,Z5544⟩,⟨⟨Z1201,(R (R Z7782 u52 52) u116 116),Z1201,Z1201⟩,(R (R Z2131 u73 73) u97 97),Z3616,(R (R Z6857 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),(R (R Z6994 u34 34) u98 98),(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z2203,Z3876⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),(R (R Z7248 u34 34) u98 98),(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,(R u32 Z1418 32),Z2341,Z4972⟩,⟨⟨(R Z718 u80 80),(R (R Z7448 u34 34) u98 98),(R Z718 u80 80),(R Z718 u80 80)⟩,(R u96 Z1599 96),(R u55 Z2796 55),Z5233⟩,⟨⟨Z1070,Z7687,Z1070,Z1070⟩,Z1978,(R Z3179 u64 64),Z5707⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z7061,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,Z1317,Z2233,Z4743⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),(R (R Z7301 u52 52) u116 116),(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,Z1477,(R u112 Z2387 112),Z5035⟩,⟨⟨(R Z771 u80 80),Z7520,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u96 Z1652 96),(R u113 Z2930 113),Z5292⟩,⟨⟨Z1130,(R (R Z7734 u34 34) u98 98),Z1130,Z1130⟩,(R Z2027 u119 119),(R Z3234 u64 64),Z5862⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R (R Z7131 u34 34) u52 52) u98 98) u116 116),(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,Z1356,(R u112 Z2275 112),Z4860⟩,⟨⟨(R Z591 u16 16),(R (R Z7357 u34 34) u98 98),(R Z591 u16 16),(R Z591 u16 16)⟩,Z1507,(R u112 Z2433 112),Z5082⟩,⟨⟨Z936,(R (R Z7568 u34 34) u98 98),Z936,Z936⟩,(R (R Z1865 u98 98) u116 116),Z2999,Z5396⟩,⟨⟨Z1175,(R (R (R (R Z7754 u34 34) u52 52) u98 98) u116 116),Z1175,Z1175⟩,(R u112 Z2071 112),Z3455,(R (R Z6829 u34 34) u98 98)⟩⟩,⟨⟨⟨Z382,(R (R Z7182 u52 52) u116 116),Z382,Z382⟩,Z1395,Z2315,Z4927⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z7409,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,(R u96 Z1546 96),(R u50 (R u49 Z2527 49) 50),Z5153⟩,⟨⟨(R Z1011 u52 52),(R (R Z7622 u52 52) u116 116),(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R Z3103 u116 116) u128 128),Z5565⟩,⟨⟨(R u32 Z1219 32),(R (R Z7797 u52 52) u116 116),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2136,Z3708,(R (R Z6891 u34 34) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z6920,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R u96 Z1236 96),Z7815,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R Z2162 u34 34),Z3759⟩,⟨⟨(R Z400 u80 80),(R (R Z7196 u52 52) u116 116),(R Z400 u80 80),(R Z400 u80 80)⟩,Z1402,Z2330,Z4935⟩,⟨⟨(R Z668 u69 69),Z7421,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u96 Z1557 96),(R u113 Z2616 113),Z5177⟩,⟨⟨Z1023,(R (R Z7644 u34 34) u98 98),Z1023,Z1023⟩,Z1958,(R (R (R Z3131 u53 53) u57 57) u189 189),Z5576⟩⟩,⟨⟨⟨(R u66 Z179 66),(R (R Z7000 u34 34) u98 98),(R u66 Z179 66),(R u66 Z179 66)⟩,(R (R Z1301 u73 73) u81 81),Z2217,Z3881⟩,⟨⟨Z501,(R (R Z7259 u52 52) u116 116),Z501,Z501⟩,(R u96 Z1445 96),Z2346,Z4995⟩,⟨⟨Z724,(R (R Z7468 u52 52) u116 116),Z724,Z724⟩,(R u96 Z1604 96),(R (R u55 (R (R Z2813 u51 51) u53 53) 55) u183 183),Z5256⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R Z7692 u34 34) u98 98),(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,(R u55 Z1996 55),Z3193,Z5775⟩⟩,⟨⟨⟨(R u66 Z290 66),Z7083,(R u66 Z290 66),(R u66 Z290 66)⟩,Z1339,Z2239,Z4755⟩,⟨⟨Z548,(R (R Z7322 u34 34) u98 98),Z548,Z548⟩,Z1486,(R u48 Z2406 48),Z5053⟩,⟨⟨Z883,(R (R Z7528 u34 34) u98 98),Z883,Z883⟩,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R u113 Z2939 113),Z5308⟩,⟨⟨Z1140,(R (R Z7740 u34 34) u98 98),Z1140,Z1140⟩,(R u48 Z2038 48),(R (R Z3261 u119 119) u128 128),(R (R Z6742 u52 52) u116 116)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z7139 u52 52) u116 116),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,Z1362,(R u112 Z2286 112),Z4876⟩,⟨⟨Z601,(R (R Z7371 u52 52) u116 116),Z601,Z601⟩,Z1512,(R u48 Z2465 48),Z5107⟩,⟨⟨Z967,(R (R Z7578 u34 34) u98 98),Z967,Z967⟩,(R (R Z1870 u98 98) u116 116),Z3034,Z5414⟩,⟨⟨Z1188,(R (R Z7761 u34 34) u98 98),Z1188,Z1188⟩,Z2083,Z3467,(R (R Z6841 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R (R Z6940 u52 52) u116 116),(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨(R u96 Z1244 96),(R (R Z7822 u52 52) u116 116),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2169,Z3783⟩,⟨⟨Z459,(R (R Z7221 u52 52) u116 116),Z459,Z459⟩,Z1406,Z2334,Z4941⟩,⟨⟨Z676,(R (R Z7434 u34 34) u98 98),Z676,Z676⟩,(R u96 Z1561 96),(R u50 Z2746 50),Z5186⟩,⟨⟨(R Z1040 u116 116),(R (R Z7650 u34 34) u98 98),(R Z1040 u116 116),(R Z1040 u116 116)⟩,Z1970,(R Z3152 u117 117),Z5680⟩⟩,⟨⟨⟨(R u66 Z183 66),Z7044,(R u66 Z183 66),(R u66 Z183 66)⟩,Z1307,Z2224,Z3885⟩,⟨⟨(R u66 Z505 66),(R (R Z7272 u52 52) u116 116),(R u66 Z505 66),(R u66 Z505 66)⟩,(R u96 Z1452 96),(R u48 Z2364 48),Z5013⟩,⟨⟨Z761,Z7501,Z761,Z761⟩,(R u96 Z1608 96),(R (R (R Z2887 u116 116) u119 119) u128 128),Z5271⟩,⟨⟨Z1103,(R (R Z7699 u52 52) u116 116),Z1103,Z1103⟩,Z2014,(R Z3206 u128 128),Z5827⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z7101 u52 52) u116 116),(R Z297 u69 69),(R Z297 u69 69)⟩,Z1343,(R u48 Z2243 48),Z4767⟩,⟨⟨(R Z561 u73 73),(R (R Z7337 u52 52) u116 116),(R Z561 u73 73),(R Z561 u73 73)⟩,Z1500,(R u48 Z2410 48),Z5065⟩,⟨⟨(R u50 Z901 50),(R (R Z7540 u52 52) u116 116),(R u50 Z901 50),(R u50 Z901 50)⟩,(R (R Z1813 u67 67) u97 97),Z2988,Z5333⟩,⟨⟨Z1148,(R (R Z7746 u34 34) u98 98),Z1148,Z1148⟩,(R u48 Z2050 48),Z3339,Z6764⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R (R Z7161 u52 52) u116 116),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,Z1376,Z2300,Z4907⟩,⟨⟨(R Z616 u80 80),(R (R Z7383 u52 52) u116 116),(R Z616 u80 80),(R Z616 u80 80)⟩,Z1516,(R u112 Z2474 112),Z5114⟩,⟨⟨(R Z984 u81 81),(R (R Z7589 u34 34) u98 98),(R Z984 u81 81),(R Z984 u81 81)⟩,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z3049,Z5525⟩,⟨⟨(R Z1198 u119 119),(R (R Z7768 u34 34) u98 98),(R Z1198 u119 119),(R Z1198 u119 119)⟩,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z3575,(R (R Z6846 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨Z159,(R (R Z6982 u34 34) u98 98),Z159,Z159⟩,⟨Z1254,(R (R Z7840 u52 52) u116 116),Z1254,Z1254⟩,(R Z2187 u98 98),Z3873⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),(R (R Z7238 u34 34) u98 98),(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,Z1410,Z2338,Z4960⟩,⟨⟨Z703,(R (R Z7445 u34 34) u98 98),Z703,Z703⟩,(R u32 Z1580 32),(R (R Z2783 u114 114) u117 117),Z5206⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R Z7667 u52 52) u116 116),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,(R Z1975 u98 98),(R Z3157 u117 117),Z5691⟩⟩,⟨⟨⟨Z247,(R (R Z7058 u34 34) u98 98),Z247,Z247⟩,Z1313,Z2229,Z4737⟩,⟨⟨Z519,Z7295,Z519,Z519⟩,Z1463,(R u112 Z2378 112),Z5019⟩,⟨⟨Z765,Z7510,Z765,Z765⟩,(R u96 Z1645 96),(R u113 Z2924 113),Z5286⟩,⟨⟨Z1125,(R (R Z7721 u52 52) u116 116),Z1125,Z1125⟩,(R Z2024 u119 119),Z3211,Z5842⟩⟩,⟨⟨⟨Z310,(R (R Z7128 u34 34) u98 98),Z310,Z310⟩,Z1352,(R u112 Z2269 112),Z4788⟩,⟨⟨Z567,(R (R Z7354 u34 34) u98 98),Z567,Z567⟩,Z1504,(R u112 Z2430 112),Z5078⟩,⟨⟨(R u66 Z923 66),(R (R Z7556 u52 52) u116 116),(R u66 Z923 66),(R u66 Z923 66)⟩,Z1818,(R Z2996 u114 114),Z5363⟩,⟨⟨(R u55 Z1161 55),(R (R Z7751 u34 34) u98 98),(R u55 Z1161 55),(R u55 Z1161 55)⟩,(R u112 Z2065 112),Z3433,Z6817⟩⟩,⟨⟨⟨(R Z378 u16 16),Z7179,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1389,Z2312,Z4920⟩,⟨⟨Z634,Z7400,Z634,Z634⟩,(R u32 Z1533 32),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z5149⟩,⟨⟨Z989,(R (R Z7594 u34 34) u98 98),Z989,Z989⟩,(R (R Z1919 u69 69) u97 97),Z3082,Z5547⟩,⟨⟨(R u32 Z1210 32),(R (R Z7784 u52 52) u116 116),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R (R Z2133 u73 73) u97 97),Z3617,(R (R Z6863 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R (R Z6995 u34 34) u52 52) u98 98) u116 116),(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z2204,Z3877⟩,⟨⟨(R u66 Z496 66),(R (R Z7249 u34 34) u98 98),(R u66 Z496 66),(R u66 Z496 66)⟩,(R u32 Z1419 32),Z2342,Z4973⟩,⟨⟨(R Z719 u80 80),(R (R Z7450 u34 34) u98 98),(R Z719 u80 80),(R Z719 u80 80)⟩,(R u96 Z1600 96),(R u55 Z2797 55),Z5234⟩,⟨⟨(R (R Z1089 u69 69) u81 81),(R (R Z7688 u34 34) u98 98),(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,Z1984,(R Z3182 u64 64),Z5761⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),(R (R Z7072 u34 34) u98 98),(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,Z1335,Z2235,Z4745⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z7306,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,Z1481,(R u112 Z2388 112),Z5036⟩,⟨⟨(R Z772 u80 80),(R (R Z7522 u34 34) u98 98),(R Z772 u80 80),(R Z772 u80 80)⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R u113 Z2933 113),Z5294⟩,⟨⟨Z1131,(R (R (R (R Z7735 u34 34) u52 52) u98 98) u116 116),Z1131,Z1131⟩,(R Z2028 u119 119),Z3249,Z5871⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),(R (R Z7132 u34 34) u98 98),(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,Z1357,(R u112 Z2279 112),Z4861⟩,⟨⟨Z593,(R (R Z7359 u34 34) u98 98),Z593,Z593⟩,Z1508,(R u112 Z2434 112),Z5086⟩,⟨⟨Z941,Z7571,Z941,Z941⟩,(R Z1866 u98 98),Z3018,Z5397⟩,⟨⟨Z1177,(R (R (R (R Z7756 u34 34) u52 52) u98 98) u116 116),Z1177,Z1177⟩,(R u112 Z2073 112),Z3456,Z6831⟩⟩,⟨⟨⟨Z383,Z7186,Z383,Z383⟩,Z1397,Z2326,Z4929⟩,⟨⟨Z654,Z7411,Z654,Z654⟩,(R u96 Z1547 96),(R u50 (R u49 Z2529 49) 50),Z5155⟩,⟨⟨Z1016,(R (R Z7633 u34 34) u98 98),Z1016,Z1016⟩,Z1924,(R (R Z3104 u116 116) u128 128),Z5566⟩,⟨⟨(R u32 Z1221 32),(R (R Z7803 u52 52) u116 116),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2140,Z3710,Z6892⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R (R Z6922 u34 34) u98 98),(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨(R u96 Z1238 96),(R (R Z7818 u52 52) u116 116),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2165,Z3760⟩,⟨⟨(R Z403 u80 80),(R (R Z7205 u34 34) u98 98),(R Z403 u80 80),(R Z403 u80 80)⟩,Z1403,Z2331,Z4936⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z7422,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,(R u96 Z1558 96),(R u113 Z2617 113),Z5179⟩,⟨⟨(R Z1037 u116 116),(R (R Z7645 u34 34) u98 98),(R Z1037 u116 116),(R Z1037 u116 116)⟩,Z1959,Z3138,Z5583⟩⟩,⟨⟨⟨(R u66 Z180 66),Z7039,(R u66 Z180 66),(R u66 Z180 66)⟩,(R (R Z1304 u73 73) u81 81),Z2218,Z3882⟩,⟨⟨(R u66 Z502 66),Z7265,(R u66 Z502 66),(R u66 Z502 66)⟩,(R u96 Z1446 96),Z2347,Z4996⟩,⟨⟨Z735,(R (R Z7477 u52 52) u116 116),Z735,Z735⟩,(R u96 Z1605 96),Z2840,Z5257⟩,⟨⟨Z1095,(R (R Z7694 u34 34) u98 98),Z1095,Z1095⟩,Z2004,Z3201,Z5777⟩⟩,⟨⟨⟨(R u66 Z291 66),(R (R Z7089 u52 52) u116 116),(R u66 Z291 66),(R u66 Z291 66)⟩,Z1340,Z2240,Z4756⟩,⟨⟨Z557,Z7331,Z557,Z557⟩,Z1497,(R u48 Z2407 48),Z5056⟩,⟨⟨Z894,(R (R Z7529 u34 34) u98 98),Z894,Z894⟩,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z2946,Z5309⟩,⟨⟨Z1141,(R (R Z7741 u34 34) u98 98),Z1141,Z1141⟩,(R u48 Z2039 48),(R (R Z3262 u119 119) u128 128),Z6748⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z7146 u52 52) u116 116),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,Z1371,(R u112 Z2287 112),Z4888⟩,⟨⟨(R Z612 u80 80),Z7375,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1513,(R (R u48 (R Z2471 u16 16) 48) u64 64),Z5108⟩,⟨⟨Z971,(R (R Z7582 u52 52) u116 116),Z971,Z971⟩,Z1871,Z3043,Z5417⟩,⟨⟨Z1191,(R (R Z7762 u34 34) u98 98),Z1191,Z1191⟩,Z2084,Z3515,(R (R (R (R Z6842 u34 34) u52 52) u98 98) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R (R u66 Z87 66) u98 98),(R (R Z6949 u34 34) u98 98),(R (R u66 Z87 66) u98 98),(R (R u66 Z87 66) u98 98)⟩,⟨(R u96 Z1245 96),Z7830,(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2172,Z3829⟩,⟨⟨Z472,Z7226,Z472,Z472⟩,Z1407,Z2335,Z4946⟩,⟨⟨(R Z694 u16 16),(R (R Z7438 u52 52) u116 116),(R Z694 u16 16),(R Z694 u16 16)⟩,Z1572,Z2780,Z5192⟩,⟨⟨(R Z1041 u116 116),(R (R Z7651 u34 34) u98 98),(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R Z1972 u98 98),(R Z3153 u117 117),Z5685⟩⟩,⟨⟨⟨Z184,Z7053,Z184,Z184⟩,Z1309,Z2225,Z3886⟩,⟨⟨(R Z508 u73 73),Z7275,(R Z508 u73 73),(R Z508 u73 73)⟩,(R u96 Z1456 96),(R u112 Z2375 112),Z5014⟩,⟨⟨Z762,(R (R Z7502 u34 34) u98 98),Z762,Z762⟩,(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R (R Z2888 u116 116) u119 119) u128 128),Z5273⟩,⟨⟨Z1105,(R (R Z7706 u52 52) u116 116),Z1105,Z1105⟩,Z2016,(R Z3207 u128 128),Z5837⟩⟩,⟨⟨⟨Z300,(R (R Z7108 u34 34) u98 98),Z300,Z300⟩,Z1348,(R u48 Z2249 48),Z4774⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R (R Z7343 u34 34) u98 98),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,Z1501,(R u48 Z2411 48),Z5066⟩,⟨⟨(R (R (R Z904 u2 2) u17 17) u146 146),(R (R Z7546 u52 52) u116 116),(R (R (R Z904 u2 2) u17 17) u146 146),(R (R (R Z904 u2 2) u17 17) u146 146)⟩,(R (R Z1814 u67 67) u97 97),Z2991,Z5338⟩,⟨⟨Z1149,(R (R Z7747 u34 34) u98 98),Z1149,Z1149⟩,(R u112 Z2058 112),Z3394,(R (R Z6773 u52 52) u116 116)⟩⟩,⟨⟨⟨Z353,Z7174,Z353,Z353⟩,Z1380,Z2301,Z4909⟩,⟨⟨(R Z617 u80 80),(R (R Z7386 u52 52) u116 116),(R Z617 u80 80),(R Z617 u80 80)⟩,Z1517,(R u112 Z2477 112),Z5131⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R (R Z7590 u34 34) u98 98),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z3050,Z5530⟩,⟨⟨(R Z1199 u119 119),(R (R Z7770 u52 52) u116 116),(R Z1199 u119 119),(R Z1199 u119 119)⟩,Z2110,Z3579,(R (R Z6847 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨Z160,(R (R Z6992 u34 34) u98 98),Z160,Z160⟩,⟨Z1255,(R (R Z7842 u52 52) u116 116),Z1255,Z1255⟩,(R Z2188 u98 98),Z3874⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z7241,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,Z1411,Z2339,Z4967⟩,⟨⟨Z704,(R (R Z7446 u34 34) u98 98),Z704,Z704⟩,(R u32 Z1581 32),(R (R Z2785 u114 114) u117 117),Z5225⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R Z7673 u52 52) u116 116),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,(R Z1976 u98 98),Z3158,Z5692⟩⟩,⟨⟨⟨Z261,Z7059,Z261,Z261⟩,Z1315,Z2230,Z4739⟩,⟨⟨Z522,Z7296,Z522,Z522⟩,Z1466,(R u112 Z2385 112),Z5030⟩,⟨⟨Z767,(R (R Z7512 u34 34) u98 98),Z767,Z767⟩,(R u96 Z1648 96),(R u113 Z2927 113),Z5290⟩,⟨⟨Z1126,Z7732,Z1126,Z1126⟩,Z2025,(R u55 Z3222 55),Z5849⟩⟩,⟨⟨⟨Z320,(R (R Z7129 u34 34) u98 98),Z320,Z320⟩,Z1353,(R u112 Z2273 112),Z4816⟩,⟨⟨(R Z588 u16 16),(R (R Z7355 u34 34) u98 98),(R Z588 u16 16),(R Z588 u16 16)⟩,Z1505,(R u112 Z2431 112),Z5080⟩,⟨⟨(R u66 Z926 66),Z7566,(R u66 Z926 66),(R u66 Z926 66)⟩,Z1851,(R Z2997 u114 114),Z5390⟩,⟨⟨(R u55 Z1164 55),(R (R Z7752 u34 34) u98 98),(R u55 Z1164 55),(R u55 Z1164 55)⟩,(R u112 Z2067 112),Z3434,(R (R Z6819 u34 34) u98 98)⟩⟩,⟨⟨⟨(R Z379 u16 16),Z7180,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1390,Z2313,Z4921⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),(R (R Z7401 u34 34) u98 98),(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,(R u32 Z1534 32),(R u113 Z2512 113),Z5150⟩,⟨⟨Z992,(R (R Z7595 u34 34) u98 98),Z992,Z992⟩,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R Z3099 u116 116) u128 128),Z5559⟩,⟨⟨(R u32 Z1215 32),(R (R Z7785 u52 52) u116 116),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R (R Z2134 u73 73) u97 97),Z3619,(R (R Z6871 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),(R (R Z6996 u34 34) u98 98),(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,Z1281,Z2205,Z3878⟩,⟨⟨Z497,(R (R Z7250 u34 34) u98 98),Z497,Z497⟩,(R u32 Z1430 32),Z2343,Z4975⟩,⟨⟨(R Z720 u80 80),(R (R Z7451 u34 34) u98 98),(R Z720 u80 80),(R Z720 u80 80)⟩,(R u96 Z1601 96),(R u55 Z2807 55),Z5248⟩,⟨⟨(R (R Z1090 u81 81) u117 117),(R (R Z7689 u34 34) u98 98),(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,(R u55 Z1989 55),(R Z3184 u64 64),Z5764⟩⟩,⟨⟨⟨(R u66 Z284 66),Z7073,(R u66 Z284 66),(R u66 Z284 66)⟩,Z1336,Z2236,Z4749⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),(R (R Z7310 u34 34) u98 98),(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,Z1483,(R u112 Z2389 112),Z5041⟩,⟨⟨(R Z773 u80 80),(R (R Z7523 u34 34) u98 98),(R Z773 u80 80),(R Z773 u80 80)⟩,Z1765,(R u113 Z2934 113),Z5296⟩,⟨⟨Z1134,(R (R Z7736 u34 34) u98 98),Z1134,Z1134⟩,(R Z2029 u119 119),Z3250,Z6715⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),(R (R Z7134 u34 34) u98 98),(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,Z1358,(R u112 Z2280 112),Z4862⟩,⟨⟨Z595,(R (R Z7360 u34 34) u98 98),Z595,Z595⟩,Z1509,(R u112 Z2435 112),Z5087⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R Z7572 u52 52) u116 116),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,(R (R Z1867 u98 98) u116 116),(R (R (R Z3025 u51 51) u57 57) u187 187),Z5402⟩,⟨⟨Z1180,(R (R (R (R Z7757 u34 34) u52 52) u98 98) u116 116),Z1180,Z1180⟩,(R u112 Z2074 112),Z3460,(R (R Z6833 u52 52) u116 116)⟩⟩,⟨⟨⟨Z385,Z7188,Z385,Z385⟩,Z1398,Z2327,Z4930⟩,⟨⟨Z660,Z7412,Z660,Z660⟩,(R u96 Z1548 96),(R u50 (R u49 Z2531 49) 50),Z5166⟩,⟨⟨Z1017,(R (R Z7637 u52 52) u116 116),Z1017,Z1017⟩,Z1934,Z3105,Z5570⟩,⟨⟨(R u96 Z1229 96),(R (R Z7805 u52 52) u116 116),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2143,Z3716,Z6893⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R (R Z6926 u52 52) u116 116),(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨(R u96 Z1241 96),(R (R Z7820 u52 52) u116 116),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2166,Z3762⟩,⟨⟨(R Z404 u80 80),Z7208,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1404,Z2332,Z4938⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R (R Z7424 u34 34) u98 98),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,(R u96 Z1559 96),(R (R Z2626 u116 116) u119 119),Z5181⟩,⟨⟨(R Z1038 u116 116),(R (R (R (R Z7646 u34 34) u52 52) u98 98) u116 116),(R Z1038 u116 116),(R Z1038 u116 116)⟩,Z1960,Z3141,Z5586⟩⟩,⟨⟨⟨(R u66 Z181 66),Z7041,(R u66 Z181 66),(R u66 Z181 66)⟩,(R (R Z1305 u73 73) u81 81),Z2219,Z3883⟩,⟨⟨(R u66 Z503 66),(R (R Z7266 u52 52) u116 116),(R u66 Z503 66),(R u66 Z503 66)⟩,(R u96 Z1450 96),(R u48 Z2360 48),Z5000⟩,⟨⟨(R Z747 u16 16),(R (R Z7491 u34 34) u98 98),(R Z747 u16 16),(R Z747 u16 16)⟩,(R u96 Z1606 96),(R (R Z2866 u52 52) u64 64),Z5269⟩,⟨⟨Z1098,(R (R Z7695 u34 34) u98 98),Z1098,Z1098⟩,Z2007,Z3202,Z5817⟩⟩,⟨⟨⟨(R u66 Z292 66),(R (R Z7097 u34 34) u98 98),(R u66 Z292 66),(R u66 Z292 66)⟩,Z1341,Z2241,Z4758⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R (R Z7333 u34 34) u98 98),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,Z1498,(R u48 Z2408 48),Z5059⟩,⟨⟨(R u50 Z896 50),(R (R Z7530 u34 34) u98 98),(R u50 Z896 50),(R u50 Z896 50)⟩,Z1808,Z2979,Z5312⟩,⟨⟨Z1142,(R (R (R (R Z7742 u34 34) u52 52) u98 98) u116 116),Z1142,Z1142⟩,(R u48 Z2047 48),Z3335,(R (R Z6754 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z7152 u52 52) u116 116),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,Z1374,Z2292,Z4892⟩,⟨⟨(R Z613 u80 80),(R (R Z7377 u52 52) u116 116),(R Z613 u80 80),(R Z613 u80 80)⟩,Z1514,(R u112 Z2472 112),Z5109⟩,⟨⟨Z980,Z7586,Z980,Z980⟩,Z1873,Z3044,Z5488⟩,⟨⟨(R Z1196 u119 119),(R (R Z7766 u34 34) u98 98),(R Z1196 u119 119),(R Z1196 u119 119)⟩,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z3528,(R (R Z6843 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z6961 u34 34) u98 98),Z141,Z141⟩,⟨(R u96 Z1247 96),(R (R Z7834 u52 52) u116 116),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R Z2184 u98 98),Z3830⟩,⟨⟨Z475,(R (R Z7228 u34 34) u98 98),Z475,Z475⟩,Z1408,Z2336,Z4950⟩,⟨⟨(R Z697 u16 16),Z7442,(R Z697 u16 16),(R Z697 u16 16)⟩,(R u32 Z1578 32),(R (R Z2781 u114 114) u117 117),Z5196⟩,⟨⟨Z1042,(R (R Z7654 u52 52) u116 116),Z1042,Z1042⟩,(R Z1973 u98 98),(R Z3155 u117 117),Z5686⟩⟩,⟨⟨⟨Z185,Z7056,Z185,Z185⟩,Z1310,Z2226,Z4733⟩,⟨⟨Z512,(R (R Z7281 u52 52) u116 116),Z512,Z512⟩,(R u96 Z1457 96),(R u112 Z2376 112),Z5015⟩,⟨⟨Z763,Z7503,Z763,Z763⟩,(R u96 Z1643 96),(R (R (R Z2891 u116 116) u119 119) u128 128),Z5275⟩,⟨⟨Z1121,(R (R Z7712 u52 52) u116 116),Z1121,Z1121⟩,Z2018,(R Z3208 u128 128),Z5839⟩⟩,⟨⟨⟨Z308,(R (R Z7112 u52 52) u116 116),Z308,Z308⟩,Z1349,(R u48 Z2253 48),Z4777⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R (R Z7347 u52 52) u116 116),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,Z1502,(R u112 Z2428 112),Z5067⟩,⟨⟨Z920,(R (R Z7552 u52 52) u116 116),Z920,Z920⟩,(R (R Z1815 u67 67) u97 97),(R Z2993 u114 114),Z5357⟩,⟨⟨Z1159,(R (R (R (R Z7748 u34 34) u52 52) u98 98) u116 116),Z1159,Z1159⟩,(R u112 Z2061 112),Z3395,(R (R Z6783 u34 34) u98 98)⟩⟩,⟨⟨⟨Z354,Z7176,Z354,Z354⟩,Z1385,Z2306,Z4913⟩,⟨⟨Z618,(R (R Z7387 u52 52) u116 116),Z618,Z618⟩,Z1518,(R u112 Z2478 112),Z5132⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R (R (R (R Z7591 u34 34) u52 52) u98 98) u116 116),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,Z1899,Z3051,Z5543⟩,⟨⟨(R Z1200 u119 119),(R (R Z7776 u52 52) u116 116),(R Z1200 u119 119),(R Z1200 u119 119)⟩,(R Z2130 u97 97),Z3615,(R (R Z6850 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R Z6993 u34 34) u98 98),Z161,Z161⟩,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z2189,Z3875⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),(R (R Z7242 u52 52) u116 116),(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,Z1412,Z2340,Z4971⟩,⟨⟨Z707,(R (R (R (R Z7447 u34 34) u52 52) u98 98) u116 116),Z707,Z707⟩,(R u32 Z1582 32),(R Z2786 u114 114),Z5228⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R Z7676 u52 52) u116 116),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,Z1977,Z3163,Z5704⟩⟩,⟨⟨⟨Z267,Z7060,Z267,Z267⟩,Z1316,Z2231,Z4741⟩,⟨⟨Z531,(R (R Z7297 u34 34) u98 98),Z531,Z531⟩,Z1473,(R u112 Z2386 112),Z5032⟩,⟨⟨Z768,(R (R Z7516 u52 52) u116 116),Z768,Z768⟩,(R u96 Z1649 96),(R u113 Z2928 113),Z5291⟩,⟨⟨Z1128,(R (R Z7733 u34 34) u98 98),Z1128,Z1128⟩,(R Z2026 u119 119),(R u55 Z3226 55),Z5852⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),(R (R Z7130 u34 34) u98 98),(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,Z1354,(R u112 Z2274 112),Z4819⟩,⟨⟨(R Z590 u16 16),(R (R (R (R Z7356 u34 34) u52 52) u98 98) u116 116),(R Z590 u16 16),(R Z590 u16 16)⟩,Z1506,(R u112 Z2432 112),Z5081⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z7567,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,Z1853,(R Z2998 u114 114),Z5395⟩,⟨⟨(R u55 Z1167 55),(R (R Z7753 u34 34) u98 98),(R u55 Z1167 55),(R u55 Z1167 55)⟩,(R u112 Z2070 112),Z3452,(R (R Z6823 u52 52) u116 116)⟩⟩,⟨⟨⟨Z380,Z7181,Z380,Z380⟩,Z1394,Z2314,Z4923⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),(R (R Z7405 u52 52) u116 116),(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,(R u32 Z1535 32),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u117 117),Z5151⟩,⟨⟨Z997,(R (R Z7596 u34 34) u98 98),Z997,Z997⟩,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R Z3100 u116 116) u128 128),Z5564⟩,⟨⟨(R u32 Z1216 32),(R (R Z7786 u52 52) u116 116),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R (R Z2135 u73 73) u97 97),Z3620,(R (R Z6872 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),(R (R Z6998 u34 34) u98 98),(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,Z1284,Z2209,Z3879⟩,⟨⟨(R u66 Z499 66),(R (R (R (R Z7251 u34 34) u52 52) u98 98) u116 116),(R u66 Z499 66),(R u66 Z499 66)⟩,(R u96 Z1440 96),Z2344,Z4992⟩,⟨⟨(R Z721 u80 80),(R (R Z7452 u34 34) u98 98),(R Z721 u80 80),(R Z721 u80 80)⟩,(R u96 Z1602 96),(R (R u55 (R (R Z2809 u51 51) u53 53) 55) u183 183),Z5250⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R Z7690 u34 34) u98 98),(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,Z1990,Z3189,Z5768⟩⟩,⟨⟨⟨(R u66 Z286 66),Z7074,(R u66 Z286 66),(R u66 Z286 66)⟩,Z1337,Z2237,Z4751⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),(R (R Z7314 u52 52) u116 116),(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,Z1484,(R u112 Z2390 112),Z5045⟩,⟨⟨(R Z774 u80 80),(R (R Z7524 u34 34) u98 98),(R Z774 u80 80),(R Z774 u80 80)⟩,Z1770,(R u113 Z2936 113),Z5301⟩,⟨⟨Z1137,(R (R Z7738 u34 34) u98 98),Z1137,Z1137⟩,Z2030,(R (R Z3258 u119 119) u128 128),(R (R Z6721 u34 34) u98 98)⟩⟩,⟨⟨⟨Z336,(R (R Z7135 u34 34) u98 98),Z336,Z336⟩,Z1359,(R u112 Z2281 112),Z4864⟩,⟨⟨Z599,(R (R Z7361 u34 34) u98 98),Z599,Z599⟩,Z1510,(R u112 Z2436 112),Z5096⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z7576,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,(R (R Z1868 u98 98) u116 116),Z3030,Z5406⟩,⟨⟨Z1185,(R (R (R (R Z7758 u34 34) u52 52) u98 98) u116 116),Z1185,Z1185⟩,(R u112 Z2076 112),Z3463,(R (R Z6839 u34 34) u98 98)⟩⟩,⟨⟨⟨Z386,(R (R Z7192 u34 34) u98 98),Z386,Z386⟩,Z1400,Z2328,Z4931⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R (R Z7413 u34 34) u98 98),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,(R u96 Z1549 96),(R (R u50 (R Z2548 u34 34) 50) u52 52),Z5170⟩,⟨⟨Z1018,Z7641,Z1018,Z1018⟩,Z1953,Z3121,Z5571⟩,⟨⟨(R u96 Z1232 96),(R (R Z7806 u52 52) u116 116),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2146,Z3719,(R (R Z6895 u52 52) u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19974 ok19974)
